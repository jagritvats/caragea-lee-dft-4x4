// prove_poly_orders.cpp
//
// Purpose: certifies P(N) for the 2- and 3-prime orders N in {253, 286, 323, 391, 437}
//   (Theorem 6.1(3) and Table 2 of companion/paper.tex; N = 253 is also the reverse lift
//   used for the family 11p in Theorem 4.1 and Table 1). For N = m*p the single-prime-
//   ideal lifting criterion (Theorem 3.1(1)) requires that every principal minor of
//   F_m(w) over F_p[x]/(f) is nonzero, where f is an irreducible factor of Phi_m mod p
//   and w = x (also w^{-1} when -1 is not in <p> mod m).
//
// Method: canonical orbits of subsets S of Z/m with 0 in S and 2 <= |S| <= m/2 under
//   translations and the scalings u with u^2 in <p> mod m (Theorem 3.1(2)); Jacobi
//   complementarity covers |S| > m/2. Each modulus is checked irreducible by Rabin's
//   test, x is checked to have multiplicative order exactly m, and completeness is
//   checked by the orbit-sum identity sum |orbit| = sum_{k=2}^{m/2} C(m, k).
//   Elimination uses exact inverses in F_p[x]/(f) (extended Euclid).
//   Two further pairs (m, p) = (21, 11) [N = 231] and (26, 7) [N = 182] are run as well;
//   for these this lift does not apply (singular orbits exist), and the program checks
//   the observed singular-orbit counts. They are not used in the paper.
//
// Build:   g++ -O2 -std=c++20 -fopenmp -Wall -Wextra -DNDEBUG prove_poly_orders.cpp -o prove_poly_orders
// Output:  one line per order with the orbit count and orbit sum; z0 = z1 = 0 for
//          N = 323, 391, 437, 286, 253 (orbits 259, 259, 803, 11316, 8383).
// Runtime: about 4 s on 8 threads (most of it for N = 182).
// Exit status 0 iff every certificate check (CERT_CHECK, ../../cert_check.hpp) passes.

#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

#include "../../cert_check.hpp"

// Exact arithmetic in F_p[x]/(f(x)) for degree d <= 24, prime p <= 100
struct PolyField {
    int p, d;
    int mod_poly[25]; // monic of deg d

    struct Elem {
        int c[24];
    };

    inline bool is_zero(const Elem& a) const {
        for (int i = 0; i < d; ++i) if (a.c[i]) return false;
        return true;
    }
    inline Elem zero() const {
        Elem e; std::fill_n(e.c, 24, 0); return e;
    }
    inline Elem one() const {
        Elem e = zero(); e.c[0] = 1; return e;
    }
    inline Elem x_el() const {
        Elem e = zero(); if (d > 1) e.c[1] = 1; else e.c[0] = (p - mod_poly[0]) % p; return e;
    }
    inline Elem sub(const Elem& a, const Elem& b) const {
        Elem r;
        for (int i = 0; i < d; ++i) {
            int v = a.c[i] - b.c[i];
            r.c[i] = (v < 0 ? v + p : v);
        }
        return r;
    }
    inline Elem mul(const Elem& a, const Elem& b) const {
        int t[48];
        std::fill_n(t, 48, 0);
        for (int i = 0; i < d; ++i) {
            int ai = a.c[i];
            if (ai) {
                for (int j = 0; j < d; ++j)
                    t[i + j] += ai * b.c[j];
            }
        }
        for (int i = 0; i < 2 * d - 1; ++i) t[i] %= p;
        for (int i = 2 * d - 2; i >= d; --i) {
            int coef = t[i];
            if (coef) {
                for (int j = 0; j <= d; ++j) {
                    t[i - d + j] -= coef * mod_poly[j];
                }
                for (int j = 0; j <= d; ++j) {
                    t[i - d + j] %= p;
                    if (t[i - d + j] < 0) t[i - d + j] += p;
                }
            }
        }
        Elem r;
        for (int i = 0; i < d; ++i) r.c[i] = t[i];
        return r;
    }
    int mod_inv_p(int a) const {
        int r = 1, e = p - 2;
        while (e > 0) { if (e & 1) r = (r * a) % p; a = (a * a) % p; e >>= 1; }
        return r;
    }
    Elem inv(const Elem& a) const {
        int r0[25], r1[25], t0[25], t1[25];
        int deg0 = d, deg1 = d - 1;
        for (int i = 0; i <= d; ++i) r0[i] = mod_poly[i];
        for (int i = 0; i < d; ++i) r1[i] = a.c[i];
        while (deg1 > 0 && r1[deg1] == 0) deg1--;
        memset(t0, 0, sizeof(t0)); memset(t1, 0, sizeof(t1));
        t1[0] = 1;
        int dt0 = 0, dt1 = 0;
        while (!(deg1 == 0 && r1[0] == 0)) {
            if (deg0 < deg1) {
                swap(deg0, deg1); swap(dt0, dt1);
                for (int i = 0; i <= d; ++i) { swap(r0[i], r1[i]); swap(t0[i], t1[i]); }
                continue;
            }
            int q[25] = {0};
            int dq = deg0 - deg1;
            int inv_lc = mod_inv_p(r1[deg1]);
            for (int k = dq; k >= 0; --k) {
                int coef = (r0[k + deg1] * inv_lc) % p;
                q[k] = coef;
                if (coef) {
                    for (int j = 0; j <= deg1; ++j) {
                        r0[k + j] = (r0[k + j] - coef * r1[j]) % p;
                        if (r0[k + j] < 0) r0[k + j] += p;
                    }
                }
            }
            while (deg0 > 0 && r0[deg0] == 0) deg0--;
            int nt[25] = {0};
            int dnt = max(dt0, dq + dt1);
            for (int i = 0; i <= dt0; ++i) nt[i] = t0[i];
            for (int i = 0; i <= dq; ++i) if (q[i])
                for (int j = 0; j <= dt1; ++j) {
                    nt[i + j] = (nt[i + j] - q[i] * t1[j]) % p;
                    if (nt[i + j] < 0) nt[i + j] += p;
                }
            while (dnt > 0 && nt[dnt] == 0) dnt--;
            // r0, r1 = r1, r0; t0, t1 = t1, nt
            swap(deg0, deg1);
            for (int i = 0; i <= d; ++i) swap(r0[i], r1[i]);
            for (int i = 0; i <= d; ++i) { t0[i] = t1[i]; t1[i] = nt[i]; }
            dt0 = dt1; dt1 = dnt;
        }
        int inv_r0 = mod_inv_p(r0[0]);
        Elem res = zero();
        for (int i = 0; i <= dt0 && i < d; ++i) res.c[i] = (t0[i] * inv_r0) % p;
        return res;
    }
    Elem pow_el(Elem base, long long e) const {
        Elem res = one();
        while (e > 0) {
            if (e & 1) res = mul(res, base);
            base = mul(base, base);
            e >>= 1;
        }
        return res;
    }
};

// Rabin's irreducibility test for monic polynomial over F_p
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
bool is_irreducible_rabin(const vector<int>& f, int p) {
    int d = (int)f.size() - 1;
    CERT_CHECK(d >= 1 && d <= 24 && f[d] == 1);
    if (d == 1) return true;
    PolyField F; F.p = p; F.d = d;
    for (int i = 0; i <= d; ++i) F.mod_poly[i] = f[i];
    auto xp = F.x_el(), cur = xp;
    for (int step = 1; step <= d; ++step) {
        cur = F.pow_el(cur, p);
        if (step < d && d % step == 0) {
            auto diff = F.sub(cur, xp);
            vector<int> g(d); for (int i = 0; i < d; ++i) g[i] = diff.c[i];
            if ((int)poly_gcd_p(f, g, p).size() > 1) return false;
        }
    }
    return F.is_zero(F.sub(cur, xp));
}

inline uint32_t rotr_m(uint32_t mask, int s, int m) {
    uint32_t all = (1u << m) - 1u;
    return ((mask >> s) | (mask << (m - s))) & all;
}

inline uint32_t scale_mask(uint32_t mask, int u, int m) {
    uint32_t out = 0;
    uint32_t tmp = mask;
    while (tmp) {
        int b = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        out |= (1u << ((b * u) % m));
    }
    return out;
}

int canonical_orbit_size_subgrp(uint32_t mask, int m, const vector<int>& valid_u) {
    int stab = 0;
    for (int u : valid_u) {
        uint32_t sm = (u == 1 ? mask : scale_mask(mask, u, m));
        uint32_t tmp = sm;
        while (tmp) {
            int b = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            uint32_t cand = (b == 0 ? sm : rotr_m(sm, b, m));
            if (cand < mask) return 0;
            if (cand == mask) stab++;
        }
    }
    int G_sz = m * (int)valid_u.size();
    CERT_CHECK(G_sz % stab == 0);
    return G_sz / stab;
}

bool is_singular_poly(uint32_t mask, int m, const PolyField& F, const vector<PolyField::Elem>& pows) {
    int idx[26];
    int k = 0;
    uint32_t tmp = mask;
    while (tmp) { idx[k++] = __builtin_ctz(tmp); tmp &= tmp - 1; }
    PolyField::Elem A[14][14]; // k <= m/2 <= 13
    for (int i = 0; i < k; ++i) {
        int ii = idx[i];
        for (int j = 0; j < k; ++j)
            A[i][j] = pows[(ii * idx[j]) % m];
    }
    for (int i = 0; i < k; ++i) {
        int piv = -1;
        for (int r = i; r < k; ++r) if (!F.is_zero(A[r][i])) { piv = r; break; }
        if (piv == -1) return true;
        if (piv != i) for (int c = i; c < k; ++c) swap(A[i][c], A[piv][c]);
        PolyField::Elem inv_p = F.inv(A[i][i]);
        for (int r = i + 1; r < k; ++r) {
            if (!F.is_zero(A[r][i])) {
                PolyField::Elem fac = F.mul(A[r][i], inv_p);
                for (int c = i + 1; c < k; ++c) {
                    if (!F.is_zero(A[i][c]))
                        A[r][c] = F.sub(A[r][c], F.mul(fac, A[i][c]));
                }
            }
        }
    }
    return false;
}

// Runs the exhaustive check for F_m over F_p[x]/(mod_poly) and returns the number of
// canonical orbits and the singular-orbit counts (z0 for w = x, z1 for w = x^{-1}).
struct Result { long long orbits, z0, z1; };
Result prove_order(int m, int p, vector<int> mod_poly) {
    CERT_CHECK(is_irreducible_rabin(mod_poly, p));
    PolyField F;
    F.p = p;
    F.d = (int)mod_poly.size() - 1;
    for (int i = 0; i <= F.d; ++i) F.mod_poly[i] = mod_poly[i];

    // Check that w = x has multiplicative order exactly m.
    auto w0 = F.x_el();
    auto cur = F.one();
    for (int e = 1; e <= m; ++e) {
        cur = F.mul(cur, w0);
        if (e < m) CERT_CHECK(!(cur.c[0] == 1 && all_of(cur.c + 1, cur.c + F.d, [](int v){return v == 0;})));
        else CERT_CHECK(cur.c[0] == 1 && all_of(cur.c + 1, cur.c + F.d, [](int v){return v == 0;}));
    }

    // Units u of Z/m with u^2 in <p> mod m; scaling by these preserves singularity.
    // If -1 is in <p>, w and w^{-1} are Frobenius conjugates and only w is tested.
    set<int> p_pows;
    int pp = 1 % m;
    for (int i = 0; i < m; ++i) { p_pows.insert(pp); pp = (pp * p) % m; }
    vector<int> valid_u;
    for (int u = 1; u < m; ++u) {
        if (__gcd(u, m) == 1 && p_pows.count((u * u) % m)) valid_u.push_back(u);
    }
    bool neg_in_p = p_pows.count(m - 1) > 0;

    vector<PolyField::Elem> pows0(m), pows1(m);
    auto w1 = F.inv(w0);
    pows0[0] = F.one(); pows1[0] = F.one();
    for (int i = 1; i < m; ++i) {
        pows0[i] = F.mul(pows0[i - 1], w0);
        pows1[i] = F.mul(pows1[i - 1], w1);
    }

    // Collect canonical orbits for 2 <= k <= m/2 and their orbit sizes.
    auto t0 = chrono::steady_clock::now();
    vector<uint32_t> orbits;
    uint32_t lim = 1u << (m - 1);
    int max_k = m / 2;
    long long covered = 0;
    #pragma omp parallel reduction(+:covered)
    {
        vector<uint32_t> local;
        #pragma omp for schedule(dynamic, 4096)
        for (uint32_t x = 1; x < lim; ++x) {
            int k = __builtin_popcount(x) + 1;
            if (k < 2 || k > max_k) continue;
            uint32_t mask = (x << 1) | 1u;
            int osz = canonical_orbit_size_subgrp(mask, m, valid_u);
            if (osz > 0) { local.push_back(mask); covered += osz; }
        }
        #pragma omp critical
        orbits.insert(orbits.end(), local.begin(), local.end());
    }
    // Orbit-sum completeness check: sum |orbit| = sum_{k=2}^{m/2} C(m, k).
    long long expected = 0;
    for (int k = 2; k <= max_k; ++k) {
        long long c = 1;
        for (int i = 1; i <= k; ++i) c = c * (m - i + 1) / i;
        expected += c;
    }
    CERT_CHECK(covered == expected);

    long long z0 = 0, z1 = 0;
    #pragma omp parallel for schedule(dynamic, 32) reduction(+:z0, z1)
    for (size_t i = 0; i < orbits.size(); ++i) {
        if (is_singular_poly(orbits[i], m, F, pows0)) z0++;
        if (!neg_in_p) {
            if (is_singular_poly(orbits[i], m, F, pows1)) z1++;
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[N=" << (m * p) << " = " << m << "*" << p << "] F_{" << p << "^" << F.d
         << "}, |valid_u|=" << valid_u.size() << ", -1 in <p>=" << neg_in_p
         << ", orbits=" << orbits.size() << ", orbit sum=" << covered
         << " (" << fixed << setprecision(2) << sec << "s)"
         << " -> z0=" << z0 << ", z1=" << z1;
    if (z0 == 0 && z1 == 0) cout << "  N = " << (m * p) << ": all principal minors nonzero";
    else cout << "  singular orbits found; this lift does not apply";
    cout << endl;
    return {(long long)orbits.size(), z0, z1};
}

// Checks a claimed proof: expected orbit count and no singular orbit.
void check_proved(const Result& r, long long expected_orbits) {
    CERT_CHECK(r.orbits == expected_orbits);
    CERT_CHECK(r.z0 == 0 && r.z1 == 0);
}

int main() {
    cout << "Running with " << omp_get_max_threads() << " OpenMP threads..." << endl;
    // N = 323 = 17 * 19: factor of Phi_17 over F_19, x^8+7x^7+9x^6+10x^5+15x^4+10x^3+9x^2+7x+1.
    check_proved(prove_order(17, 19, {1, 7, 9, 10, 15, 10, 9, 7, 1}), 259);
    // N = 391 = 17 * 23: Phi_17 is irreducible over F_23.
    check_proved(prove_order(17, 23, vector<int>(17, 1)), 259);
    // N = 437 = 19 * 23: factor of Phi_19 over F_23, x^9+11x^8+21x^7+14x^6+13x^5+8x^4+11x^3+2x^2+10x+22.
    check_proved(prove_order(19, 23, {22, 10, 2, 11, 8, 13, 14, 21, 11, 1}), 803);
    // N = 231 = 21 * 11: factor of Phi_21 over F_11, x^6+4x^5+10x^4+10x^2+6x+1.
    // Not used in the paper: singular orbits exist (z0 = 3, z1 = 1).
    {
        Result r = prove_order(21, 11, {1, 6, 10, 0, 10, 4, 1});
        CERT_CHECK(r.orbits == 4432 && r.z0 == 3 && r.z1 == 1);
    }
    // N = 286 = 22 * 13: Phi_22 is irreducible over F_13, x^10+12x^9+x^8+...+12x+1.
    check_proved(prove_order(22, 13, {1, 12, 1, 12, 1, 12, 1, 12, 1, 12, 1}), 11316);
    // N = 253 = 23 * 11: Phi_23 is irreducible over F_11. This resolves p = 23 in the family 11p.
    check_proved(prove_order(23, 11, vector<int>(23, 1)), 8383);
    // N = 182 = 26 * 7: Phi_26 is irreducible over F_7, x^12+6x^11+x^10+...+6x+1.
    // Not used in the paper: singular orbits exist (z0 = 1), so this lift does not resolve
    // p = 13 in the family 14p (13 remains in E_14).
    {
        Result r = prove_order(26, 7, {1, 6, 1, 6, 1, 6, 1, 6, 1, 6, 1, 6, 1});
        CERT_CHECK(r.orbits == 124850 && r.z0 == 1 && r.z1 == 0);
    }
    return 0;
}
