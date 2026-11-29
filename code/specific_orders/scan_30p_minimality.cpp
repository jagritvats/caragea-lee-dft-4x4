// scan_30p_minimality.cpp
//
// Purpose: Theorem 7.2 and Table 3 of paper.tex (N = 1590 is the least N = 30p,
//   p >= 7, for which first-order lifting from F_30 succeeds). For every prime 7 <= p <= 47 and every
//   prime ideal above p in Z[zeta_30], F_30(w) over the residue field has a singular
//   principal minor; for p = 53 it has none (this repeats the check of
//   prove_4prime_small.cpp for N = 1590).
//
// Method: for each p, the irreducible factors f of Phi_30(x) mod p listed in main()
//   are tested. When s(30, p) = 1 all factors are symmetry-equivalent (Lemma 2.5)
//   and one factor is tested; when s(30, p) = 2 all 4 or 8 factors are tested (stopping
//   at the first factor without a singular minor). For each factor: Rabin's test that f
//   is irreducible, a check that x has multiplicative order exactly 30, and a scan of
//   the canonical orbits of subsets S with 0 in S, 2 <= |S| <= 15, under translations
//   and the scalings u with u^2 in <p> mod 30, for w = x and (if -1 is not in <p>)
//   w^{-1}, by division-free elimination over F_{p^d}. The scan stops at the first
//   singular minor and prints it as a witness; if no singular minor exists, the
//   orbit-sum check sum |orbit| = 614,429,641 is applied.
//   Several threads run concurrently, so the printed witness may differ between runs;
//   the witnesses listed in Table 3 are re-checked independently in companion_audit.py.
//
// Build:   g++ -O2 -std=c++20 -fopenmp -Wall -Wextra -DNDEBUG scan_30p_minimality.cpp -o scan_30p_minimality
// Output:  FAIL (with a witness) for every factor for 7 <= p <= 47; PASS for p = 53 with
//          orbits = 2574541, orbit sum = 614429641.
// Runtime: about 4 min on 8 threads. Factors of degree 1 and 2 stop within a fraction
//          of a second; the quartic cases take up to about 1 min each, and p = 53
//          (the full scan) about 1 min.
// Exit status 0 iff every certificate check (CERT_CHECK, ../../cert_check.hpp) passes.

#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

#include "../../cert_check.hpp"

static const int M = 30;
static const int UNITS[8] = {1, 7, 11, 13, 17, 19, 23, 29};
static uint32_t scale_tbl[8][3][1024];

void init_scale_tbl() {
    for (int ui = 0; ui < 8; ++ui) {
        int u = UNITS[ui];
        for (int ch = 0; ch < 3; ++ch) {
            int base = ch * 10;
            for (int v = 0; v < 1024; ++v) {
                uint32_t out = 0;
                for (int b = 0; b < 10; ++b)
                    if ((v >> b) & 1) out |= (1u << (((base + b) * u) % M));
                scale_tbl[ui][ch][v] = out;
            }
        }
    }
}
inline uint32_t apply_scale(uint32_t mask, int ui) {
    return scale_tbl[ui][0][mask & 1023u]
         | scale_tbl[ui][1][(mask >> 10) & 1023u]
         | scale_tbl[ui][2][(mask >> 20) & 1023u];
}
inline uint32_t rotr30(uint32_t mask, int s) {
    return ((mask >> s) | (mask << (30 - s))) & ((1u << 30) - 1u);
}

// Generic polynomial field F_p[x]/(f(x)) for degree d in {1, 2, 4}
struct Fpd {
    int p, d;
    int m[5]; // monic of deg d
    struct E { int c[4]; };

    inline bool is_zero(const E& a) const {
        for (int i = 0; i < d; ++i) if (a.c[i]) return false;
        return true;
    }
    inline E zero() const { return {{0, 0, 0, 0}}; }
    inline E one() const { return {{1, 0, 0, 0}}; }
    inline E x_el() const {
        if (d == 1) return {{(p - m[0]) % p, 0, 0, 0}};
        return {{0, 1, 0, 0}};
    }
    inline E sub(const E& a, const E& b) const {
        E r = {{0, 0, 0, 0}};
        for (int i = 0; i < d; ++i) {
            int v = a.c[i] - b.c[i];
            r.c[i] = (v < 0 ? v + p : v);
        }
        return r;
    }
    inline E mul(const E& a, const E& b) const {
        int t[7] = {0, 0, 0, 0, 0, 0, 0};
        for (int i = 0; i < d; ++i) {
            int ai = a.c[i];
            if (ai) for (int j = 0; j < d; ++j) t[i + j] += ai * b.c[j];
        }
        for (int i = 0; i < 2 * d - 1; ++i) t[i] %= p;
        for (int i = 2 * d - 2; i >= d; --i) {
            int cf = t[i];
            if (cf) {
                for (int j = 0; j < d; ++j) {
                    t[i - d + j] = (t[i - d + j] - cf * m[j]) % p;
                    if (t[i - d + j] < 0) t[i - d + j] += p;
                }
            }
        }
        return {{t[0], t[1], t[2], t[3]}};
    }
    E pow_el(E base, long long e) const {
        E r = one();
        while (e > 0) {
            if (e & 1) r = mul(r, base);
            base = mul(base, base);
            e >>= 1;
        }
        return r;
    }
};

// Polynomial GCD over F_p for Rabin irreducibility test
vector<int> poly_mod(vector<int> a, const vector<int>& b, int p) {
    auto mod_inv = [&](int x) {
        int r = 1, e = p - 2;
        while (e > 0) { if (e & 1) r = (r * x) % p; x = (x * x) % p; e >>= 1; }
        return r;
    };
    while (!a.empty() && a.back() == 0) a.pop_back();
    int db = (int)b.size() - 1;
    int inv_lb = mod_inv(b[db]);
    while ((int)a.size() - 1 >= db && !a.empty()) {
        int da = (int)a.size() - 1;
        int coef = (a[da] * inv_lb) % p;
        int shift = da - db;
        for (int j = 0; j <= db; ++j) {
            a[shift + j] = (a[shift + j] - coef * b[j]) % p;
            if (a[shift + j] < 0) a[shift + j] += p;
        }
        while (!a.empty() && a.back() == 0) a.pop_back();
    }
    return a;
}
vector<int> poly_gcd(vector<int> a, vector<int> b, int p) {
    while (!a.empty() && a.back() == 0) a.pop_back();
    while (!b.empty() && b.back() == 0) b.pop_back();
    while (!b.empty()) {
        auto r = poly_mod(a, b, p);
        a = b; b = r;
    }
    return a;
}

bool is_irreducible_rabin(const vector<int>& f, int p) {
    int d = (int)f.size() - 1;
    CERT_CHECK(d >= 1 && f[d] == 1);
    if (d == 1) return true;
    Fpd F; F.p = p; F.d = d;
    for (int i = 0; i <= d; ++i) F.m[i] = f[i];
    // Compute x^{p^d} mod f == x
    Fpd::E xp = F.x_el();
    Fpd::E cur = xp;
    for (int step = 1; step <= d; ++step) {
        cur = F.pow_el(cur, p);
        if (step < d && d % step == 0) {
            // Check gcd(cur - x, f) == 1
            Fpd::E diff = F.sub(cur, xp);
            vector<int> g(d);
            for (int i = 0; i < d; ++i) g[i] = diff.c[i];
            auto gd = poly_gcd(f, g, p);
            if ((int)gd.size() > 1) return false;
        }
    }
    Fpd::E diff = F.sub(cur, xp);
    return F.is_zero(diff);
}

bool is_singular_Fpd(uint32_t mask, const Fpd& F, const Fpd::E pows[30]) {
    int idx[16], k = 0;
    uint32_t tmp = mask;
    while (tmp) { idx[k++] = __builtin_ctz(tmp); tmp &= tmp - 1; }
    Fpd::E A[16][16];
    for (int i = 0; i < k; ++i) {
        int ii = idx[i];
        for (int j = 0; j < k; ++j) A[i][j] = pows[(ii * idx[j]) % 30];
    }
    for (int i = 0; i < k; ++i) {
        int piv = -1;
        for (int r = i; r < k; ++r) if (!F.is_zero(A[r][i])) { piv = r; break; }
        if (piv == -1) return true;
        if (piv != i) for (int c = i; c < k; ++c) swap(A[i][c], A[piv][c]);
        Fpd::E pval = A[i][i];
        for (int r = i + 1; r < k; ++r) {
            if (!F.is_zero(A[r][i])) {
                Fpd::E ari = A[r][i];
                for (int c = i + 1; c < k; ++c)
                    A[r][c] = F.sub(F.mul(A[r][c], pval), F.mul(ari, A[i][c]));
            }
        }
    }
    return false;
}

// Orbit size of mask if it is canonical under translations and the scalings
// UNITS[ui], ui in valid_ui (those with UNITS[ui]^2 in <p> mod 30); 0 otherwise.
int canonical_orbit_size(uint32_t mask, const vector<int>& valid_ui) {
    int stab = 0;
    for (int ui : valid_ui) {
        uint32_t sm = (ui == 0 ? mask : apply_scale(mask, ui));
        uint32_t tmp = sm;
        while (tmp) {
            int b = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            uint32_t cand = (b == 0 ? sm : rotr30(sm, b));
            if (cand < mask) return 0;
            if (cand == mask) stab++;
        }
    }
    int Gsz = 30 * (int)valid_ui.size();
    CERT_CHECK(Gsz % stab == 0);
    return Gsz / stab;
}

bool test_factor(int p, const vector<int>& poly, const string& label) {
    CERT_CHECK(is_irreducible_rabin(poly, p));
    Fpd F; F.p = p; F.d = (int)poly.size() - 1;
    for (int i = 0; i <= F.d; ++i) F.m[i] = poly[i];
    // Check that x has multiplicative order exactly 30.
    auto w0 = F.x_el();
    auto cur = F.one();
    for (int e = 1; e <= 30; ++e) {
        cur = F.mul(cur, w0);
        bool is_one = (cur.c[0] == 1);
        for (int j = 1; j < F.d; ++j) if (cur.c[j] != 0) is_one = false;
        if (e < 30) CERT_CHECK(!is_one); else CERT_CHECK(is_one);
    }
    auto w1 = F.pow_el(w0, 29);
    Fpd::E p0[30], p1[30];
    p0[0] = p1[0] = F.one();
    for (int i = 1; i < 30; ++i) { p0[i] = F.mul(p0[i - 1], w0); p1[i] = F.mul(p1[i - 1], w1); }

    // Subgroup <p> mod 30
    set<int> ppows;
    int pp = 1;
    for (int i = 0; i < 8; ++i) { ppows.insert(pp); pp = (pp * p) % 30; }
    vector<int> valid_ui;
    for (int ui = 0; ui < 8; ++ui)
        if (ppows.count((UNITS[ui] * UNITS[ui]) % 30)) valid_ui.push_back(ui);
    bool neg_in_p = ppows.count(29) > 0;

    auto t0 = chrono::steady_clock::now();
    // Stop all threads at the first singular minor found.
    atomic<uint32_t> witness_mask(0);
    atomic<int> witness_which(0);
    atomic<bool> abort_flag(false);

    long long total_orbits = 0, total_covered = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:total_orbits, total_covered)
    for (int chunk = 0; chunk < 512; ++chunk) {
        if (abort_flag.load(memory_order_relaxed)) continue;
        uint32_t start = ((uint32_t)chunk) << 20;
        uint32_t end = start + (1u << 20);
        for (uint32_t x = start; x < end; ++x) {
            int k = __builtin_popcount(x) + 1;
            if (k < 2 || k > 15) continue;
            uint32_t mask = (x << 1) | 1u;
            int osz = canonical_orbit_size(mask, valid_ui);
            if (!osz) continue;
            total_orbits++;
            total_covered += osz;
            if (is_singular_Fpd(mask, F, p0)) {
                witness_mask.store(mask, memory_order_relaxed);
                witness_which.store(1, memory_order_relaxed);
                abort_flag.store(true, memory_order_relaxed);
                break;
            }
            if (!neg_in_p && is_singular_Fpd(mask, F, p1)) {
                witness_mask.store(mask, memory_order_relaxed);
                witness_which.store(-1, memory_order_relaxed);
                abort_flag.store(true, memory_order_relaxed);
                break;
            }
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "  [N=" << setw(4) << (30 * p) << " p=" << setw(2) << p << " " << label
         << " F_{" << p << "^" << F.d << "} |U|=" << valid_ui.size() << "] ";
    if (!abort_flag.load()) {
        CERT_CHECK(total_covered == 614429641LL);
        if (valid_ui.size() == 8) CERT_CHECK(total_orbits == 2574541LL);
        cout << "PASS: orbits=" << total_orbits << ", orbit sum=" << total_covered
             << " in " << fixed << setprecision(2) << sec << "s; N = " << (30 * p)
             << ": all principal minors nonzero" << endl;
        return true;
    } else {
        uint32_t wm = witness_mask.load();
        // Re-check that the recorded witness is singular for w or w^{-1}. (Mask and
        // direction are stored separately, so if two threads find witnesses at the same
        // time the printed direction may belong to the other witness.)
        CERT_CHECK(wm != 0 && (is_singular_Fpd(wm, F, p0) || is_singular_Fpd(wm, F, p1)));
        int k = __builtin_popcount(wm);
        cout << "FAIL (witness k=" << k << ", dir=" << witness_which.load() << ", S={";
        bool first = true;
        for (int b = 0; b < 30; ++b) if ((wm >> b) & 1) { if (!first) cout << ","; cout << b; first = false; }
        cout << "}) in " << fixed << setprecision(2) << sec << "s" << endl;
        return false;
    }
}

int main() {
    init_scale_tbl();
    cout << "Minimality scan for N = 30p, primes 7 <= p <= 53, all prime-ideal classes above p" << endl;
    cout << "Threads: " << omp_get_max_threads() << endl;

    // s(30, p) = 1 (p = 7, 13, 17, 23, 37, 43, 47, 53): one quartic factor, since all
    // factors are symmetry-equivalent. s(30, p) = 2 (p = 11, 19, 29, 41: four quadratic
    // factors; p = 31: eight linear factors): all factors.
    struct Case { int p; vector<vector<int>> polys; };
    vector<Case> cases = {
        {7,  {{4, 6, 2, 3, 1}}},
        {11, {{4, 2, 1}, {3, 6, 1}, {5, 7, 1}, {9, 8, 1}}},
        {13, {{9, 12, 3, 4, 1}}},
        {17, {{1, 12, 15, 6, 1}}},
        {19, {{7, 2, 1}, {11, 3, 1}, {7, 6, 1}, {11, 9, 1}}},
        {23, {{1, 17, 21, 7, 1}}},
        {29, {{1, 4, 1}, {1, 14, 1}, {1, 20, 1}, {1, 21, 1}}},
        {31, {{7, 1}, {9, 1}, {10, 1}, {14, 1}, {18, 1}, {19, 1}, {20, 1}, {28, 1}}},
        {37, {{26, 36, 10, 11, 1}}},
        {41, {{16, 4, 1}, {37, 23, 1}, {10, 25, 1}, {18, 31, 1}}},
        {43, {{36, 42, 6, 7, 1}}},
        {47, {{1, 38, 45, 10, 1}}},
        {53, {{1, 33, 51, 21, 1}}},
    };

    for (auto& c : cases) {
        bool proved = false;
        for (size_t fi = 0; fi < c.polys.size(); ++fi) {
            if (test_factor(c.p, c.polys[fi], "fac#" + to_string(fi))) {
                proved = true;
                break;
            }
        }
        if (!proved) {
            cout << "  p=" << c.p << " (N=" << 30*c.p << "): all " << c.polys.size()
                 << " tested factors have a singular minor; first-order lifting fails." << endl;
        }
        // Claimed result: lifting fails for 7 <= p <= 47 and succeeds for p = 53.
        if (c.p <= 47) CERT_CHECK(!proved);
        else CERT_CHECK(c.p == 53 && proved);
    }
    return 0;
}
