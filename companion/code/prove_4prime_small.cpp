// prove_4prime_small.cpp
//
// Purpose: certifies P(1590), 1590 = 2*3*5*53 (Theorem 6.1(1) and Table 2 of
//   companion/paper.tex). By the single-prime-ideal lifting criterion (Theorem 3.1(1))
//   with m = 30 and p = 53, it suffices that every principal minor of F_30(w) over
//   F_{53^4} = F_53[x]/(x^4 + 21x^3 + 51x^2 + 33x + 1) is nonzero, for w = x and w^{-1}.
//
// Method: for p = 43, 47, 53 we have ord_30(p) = 4 and p^2 = 19 mod 30, so every unit
//   u of Z/30 satisfies u^2 in {1, 19} = <p>; hence all 240 maps of AGL(1, 30) preserve
//   singularity (Theorem 3.1(2)). The program enumerates canonical AGL(1, 30)-orbits of
//   subsets S with 0 in S and 2 <= |S| <= 15, tests each for w and w^{-1} (Jacobi
//   complementarity covers |S| > 15) by division-free elimination over F_{p^4}, and
//   checks completeness by the orbit-sum identity sum |orbit| = 614,429,641.
//   The primes are tried in increasing order: p = 43 and p = 47 stop at the first
//   singular minor (consistent with Table 3), and p = 53 runs to completion.
//   Each modulus is checked irreducible by Rabin's test, and x is checked to have
//   multiplicative order exactly 30.
//
// Build:   g++ -O2 -std=c++20 -fopenmp -Wall -Wextra -DNDEBUG prove_4prime_small.cpp -o prove_4prime_small
// Output:  p = 43, 47: stopped at a singular minor; p = 53: orbits = 2574541,
//          orbit sum = 614429641, z0 = z1 = 0.
// Runtime: about 2 min on 8 threads (p = 43, 47, 53 take about 40 s each).
// Exit status 0 iff every certificate check (CERT_CHECK, ../../cert_check.hpp) passes.

#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

#include "../../cert_check.hpp"

static const int M = 30;
static const int UNITS[8] = {1, 7, 11, 13, 17, 19, 23, 29};
static uint32_t scale_tbl[8][3][1024];

// scale_tbl[ui][ch][v]: image under x -> UNITS[ui] * x of the 10-bit chunk v of a mask.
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

// Returns the orbit size under AGL(1, 30) (order 240) if mask is canonical, else 0.
// Valid for p with ord_30(p) = 4 and p^2 = 19 mod 30: then u^2 in {1, 19} = {p^0, p^2}
// for every unit u, so all 240 maps preserve singularity.
inline int canonical_orbit_size_240(uint32_t mask) {
    int stab = 0;
    for (int ui = 0; ui < 8; ++ui) {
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
    CERT_CHECK(240 % stab == 0);
    return 240 / stab;
}

// Arithmetic in F_p[x]/(m(x)), m monic of degree 4.
struct Fp4 {
    int p;
    int m[5]; // monic deg 4
    struct E { int c[4]; };
    inline bool is_zero(const E& a) const { return !(a.c[0] | a.c[1] | a.c[2] | a.c[3]); }
    inline E one() const { return {{1, 0, 0, 0}}; }
    inline E x_el() const { return {{0, 1, 0, 0}}; }
    inline E sub(const E& a, const E& b) const {
        E r;
        for (int i = 0; i < 4; ++i) { int v = a.c[i] - b.c[i]; r.c[i] = v < 0 ? v + p : v; }
        return r;
    }
    inline E mul(const E& a, const E& b) const {
        int t[7];
        t[0] = a.c[0]*b.c[0];
        t[1] = a.c[0]*b.c[1] + a.c[1]*b.c[0];
        t[2] = a.c[0]*b.c[2] + a.c[1]*b.c[1] + a.c[2]*b.c[0];
        t[3] = a.c[0]*b.c[3] + a.c[1]*b.c[2] + a.c[2]*b.c[1] + a.c[3]*b.c[0];
        t[4] = a.c[1]*b.c[3] + a.c[2]*b.c[2] + a.c[3]*b.c[1];
        t[5] = a.c[2]*b.c[3] + a.c[3]*b.c[2];
        t[6] = a.c[3]*b.c[3];
        for (int i = 0; i < 7; ++i) t[i] %= p;
        for (int i = 6; i >= 4; --i) {
            int cf = t[i];
            if (cf) {
                for (int j = 0; j < 4; ++j) {
                    t[i - 4 + j] = (t[i - 4 + j] - cf * m[j]) % p;
                    if (t[i - 4 + j] < 0) t[i - 4 + j] += p;
                }
            }
        }
        return {{t[0], t[1], t[2], t[3]}};
    }
    E pow_el(E base, long long e) const {
        E r = one();
        while (e > 0) { if (e & 1) r = mul(r, base); base = mul(base, base); e >>= 1; }
        return r;
    }
};

// Polynomial remainder and gcd over F_p (coefficient vectors, constant term first),
// used by Rabin's irreducibility test.
vector<int> poly_mod_p(vector<int> a, const vector<int>& b, int p) {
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
vector<int> poly_gcd_p(vector<int> a, vector<int> b, int p) {
    while (!a.empty() && a.back() == 0) a.pop_back();
    while (!b.empty() && b.back() == 0) b.pop_back();
    while (!b.empty()) { auto r = poly_mod_p(a, b, p); a = b; b = r; }
    return a;
}
// Rabin's test for a monic quartic f: x^{p^4} = x mod f and gcd(x^{p^2} - x, f) = 1.
bool is_irreducible_deg4(const array<int, 5>& poly, int p) {
    CERT_CHECK(poly[4] == 1);
    Fp4 F; F.p = p; for (int i = 0; i < 5; ++i) F.m[i] = poly[i];
    vector<int> f(poly.begin(), poly.end());
    Fp4::E xp = F.x_el(), cur = xp;
    for (int step = 1; step <= 4; ++step) {
        cur = F.pow_el(cur, p);
        if (step == 2) {
            Fp4::E diff = F.sub(cur, xp);
            vector<int> g = {diff.c[0], diff.c[1], diff.c[2], diff.c[3]};
            if ((int)poly_gcd_p(f, g, p).size() > 1) return false;
        }
    }
    return F.is_zero(F.sub(cur, xp));
}

// Exact singularity test of F_30(w)[S,S] over F_{p^4}, where pows[i] = w^i.
bool is_singular_Fp4(uint32_t mask, const Fp4& F, const Fp4::E pows[30]) {
    int idx[16], k = 0;
    uint32_t tmp = mask;
    while (tmp) { idx[k++] = __builtin_ctz(tmp); tmp &= tmp - 1; }
    Fp4::E A[16][16];
    for (int i = 0; i < k; ++i) {
        int ii = idx[i];
        for (int j = 0; j < k; ++j) A[i][j] = pows[(ii * idx[j]) % 30];
    }
    // Division-free elimination: row r <- A[i][i] * row r - A[r][i] * row i, which
    // preserves the rank because the pivot A[i][i] is nonzero.
    for (int i = 0; i < k; ++i) {
        int piv = -1;
        for (int r = i; r < k; ++r) if (!F.is_zero(A[r][i])) { piv = r; break; }
        if (piv == -1) return true;
        if (piv != i) for (int c = i; c < k; ++c) swap(A[i][c], A[piv][c]);
        Fp4::E pval = A[i][i];
        for (int r = i + 1; r < k; ++r) {
            if (!F.is_zero(A[r][i])) {
                Fp4::E ari = A[r][i];
                for (int c = i + 1; c < k; ++c) {
                    A[r][c] = F.sub(F.mul(A[r][c], pval), F.mul(ari, A[i][c]));
                }
            }
        }
    }
    return false;
}

// Returns true iff F_30(x) over F_p[x]/(poly) has no singular principal minor
// (for x and x^{-1}); stops at the first singular minor otherwise.
bool test_30p_Fp4(int p, array<int, 5> poly) {
    CERT_CHECK(is_irreducible_deg4(poly, p));
    Fp4 F;
    F.p = p;
    for (int i = 0; i < 5; ++i) F.m[i] = poly[i];
    // Check that w = x has multiplicative order exactly 30; set w0 = x, w1 = x^{29} = x^{-1}.
    auto w0 = F.x_el();
    auto cur = F.one();
    for (int e = 1; e <= 30; ++e) {
        cur = F.mul(cur, w0);
        bool is_one = (cur.c[0] == 1 && cur.c[1] == 0 && cur.c[2] == 0 && cur.c[3] == 0);
        if (e < 30) CERT_CHECK(!is_one); else CERT_CHECK(is_one);
    }
    auto w1 = F.pow_el(w0, 29);
    Fp4::E p0[30], p1[30];
    p0[0] = p1[0] = F.one();
    for (int i = 1; i < 30; ++i) { p0[i] = F.mul(p0[i - 1], w0); p1[i] = F.mul(p1[i - 1], w1); }

    cout << "\nN = " << (30 * p) << " = 2*3*5*" << p << ", F_30 over F_{" << p << "^4}" << endl;
    auto t0 = chrono::steady_clock::now();
    long long total_orbits = 0, total_subsets_covered = 0;
    atomic<long long> z0(0), z1(0);
    atomic<bool> abort_flag(false);

    #pragma omp parallel for schedule(dynamic, 1) reduction(+:total_orbits, total_subsets_covered)
    for (int chunk = 0; chunk < 512; ++chunk) {
        if (abort_flag.load(memory_order_relaxed)) continue;
        uint32_t start = ((uint32_t)chunk) << 20;
        uint32_t end = start + (1u << 20);
        for (uint32_t x = start; x < end; ++x) {
            int k = __builtin_popcount(x) + 1;
            if (k < 2 || k > 15) continue;
            uint32_t mask = (x << 1) | 1u;
            int osz = canonical_orbit_size_240(mask);
            if (!osz) continue;
            total_orbits++;
            total_subsets_covered += osz;
            if (is_singular_Fp4(mask, F, p0)) {
                z0++; abort_flag.store(true, memory_order_relaxed); break;
            }
            if (is_singular_Fp4(mask, F, p1)) {
                z1++; abort_flag.store(true, memory_order_relaxed); break;
            }
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    // sum_{k=2}^{15} C(30, k) = (2^30 + C(30, 15))/2 - 31 = 614,429,641.
    cout << "  elapsed=" << fixed << setprecision(2) << sec << "s, orbits=" << total_orbits
         << ", orbit sum=" << total_subsets_covered
         << ", z0=" << z0.load() << ", z1=" << z1.load();
    if (z0 == 0 && z1 == 0) {
        CERT_CHECK(total_subsets_covered == 614429641LL);
        CERT_CHECK(total_orbits == 2574541LL);
        cout << "\n  N = " << (30 * p) << " = 2*3*5*" << p
             << ": all principal minors nonzero (orbit-sum check: 614,429,641)";
        cout << endl;
        return true;
    }
    cout << " (stopped at the first singular minor)" << endl;
    return false;
}

int main() {
    init_scale_tbl();
    cout << "Running on " << omp_get_max_threads() << " OpenMP threads..." << endl;
    // Primes p with ord_30(p) = 4, tried in increasing order; for each, one irreducible
    // quartic factor of Phi_30(x) mod p (s(30, p) = 1, so one factor suffices).
    vector<pair<int, array<int, 5>>> cases = {
        {43,  {36, 42, 6, 7, 1}},
        {47,  {1, 38, 45, 10, 1}},
        {53,  {1, 33, 51, 21, 1}},
    };
    int proved_p = -1;
    for (auto& [p, poly] : cases) {
        if (test_30p_Fp4(p, poly)) {
            proved_p = p;
            break;
        }
    }
    // Claimed result: p = 43 and p = 47 fail, p = 53 succeeds (N = 1590).
    CERT_CHECK(proved_p == 53);
    return 0;
}
