// prove_110_f22.cpp
//
// Purpose: Theorem 7.5(3) of paper.tex (failure of the reverse lift for
//   N = 110 = 22 * 5). For both irreducible quintic factors f of Phi_22(x) mod 5, the
//   matrix F_22(w) over F_5[x]/(f), w = x, has singular principal minors: 15 singular
//   orbits (for w and w^{-1} together) out of 11,316 canonical orbits, with orbit sum
//   2,449,845. Hence first-order lifting from m = 22 at p = 5 cannot prove P(110).
//   As a consistency check with Theorem 6.1(3) of paper.tex (first-order obstruction
//   at N = 105, m = 21, p = 5), it also runs F_21 over F_{5^6} for the two degree-6 factors of
//   Phi_21(x) mod 5; both have singular orbits.
//
// Method: canonical orbits of subsets S of Z/m with 0 in S and 2 <= |S| <= m/2 under
//   translations and the scalings u with u^2 in <p> mod m (Lemma 2.5 of paper.tex), tested by
//   division-free elimination over F_{p^d}; Rabin irreducibility test of each modulus,
//   check that x has multiplicative order exactly m, and orbit-sum completeness check
//   sum |orbit| = sum_{k=2}^{m/2} C(m, k).
//
// Build:   g++ -O2 -std=c++20 -fopenmp -Wall -Wextra -DNDEBUG prove_110_f22.cpp -o prove_110_f22
// Output:  N = 110: orbits = 11316, orbit sum = 2449845, (z0, z1) = (8, 7) and (7, 8);
//          N = 105: orbits = 4432, orbit sum = 1048554, (z0, z1) = (8, 0) and (10, 0).
//          The bad_k values are the sizes of one singular orbit found by some thread and
//          may differ between runs.
// Runtime: under 1 s.
// Exit status 0 iff every certificate check (CERT_CHECK, ../../cert_check.hpp) passes.

#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

#include "../../cert_check.hpp"

struct PolyField {
    int p, d;
    int mod_poly[25];
    struct Elem { int c[24]; };

    inline bool is_zero(const Elem& a) const {
        for (int i = 0; i < d; ++i) if (a.c[i]) return false;
        return true;
    }
    inline Elem zero() const { Elem e; std::fill_n(e.c, 24, 0); return e; }
    inline Elem one() const { Elem e = zero(); e.c[0] = 1; return e; }
    inline Elem x_el() const {
        Elem e = zero();
        if (d > 1) e.c[1] = 1; else e.c[0] = (p - mod_poly[0]) % p;
        return e;
    }
    inline Elem sub(const Elem& a, const Elem& b) const {
        Elem r = zero();
        for (int i = 0; i < d; ++i) {
            int v = a.c[i] - b.c[i];
            r.c[i] = (v < 0 ? v + p : v);
        }
        return r;
    }
    inline Elem mul(const Elem& a, const Elem& b) const {
        int t[48];
        std::fill_n(t, 2 * d, 0);
        for (int i = 0; i < d; ++i) {
            int ai = a.c[i];
            if (ai) for (int j = 0; j < d; ++j) t[i + j] += ai * b.c[j];
        }
        for (int i = 0; i < 2 * d - 1; ++i) t[i] %= p;
        for (int i = 2 * d - 2; i >= d; --i) {
            int coef = t[i];
            if (coef) {
                for (int j = 0; j <= d; ++j) {
                    t[i - d + j] = (t[i - d + j] - coef * mod_poly[j]) % p;
                    if (t[i - d + j] < 0) t[i - d + j] += p;
                }
            }
        }
        Elem r = zero();
        for (int i = 0; i < d; ++i) r.c[i] = t[i];
        return r;
    }
    Elem pow_el(Elem base, long long e) const {
        Elem res = one();
        while (e > 0) { if (e & 1) res = mul(res, base); base = mul(base, base); e >>= 1; }
        return res;
    }
};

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
    while (!b.empty()) { auto r = poly_mod(a, b, p); a = b; b = r; }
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
            if ((int)poly_gcd(f, g, p).size() > 1) return false;
        }
    }
    return F.is_zero(F.sub(cur, xp));
}

inline uint32_t rotr_m(uint32_t mask, int s, int m) {
    uint32_t all = (1u << m) - 1u;
    return ((mask >> s) | (mask << (m - s))) & all;
}
inline uint32_t scale_mask(uint32_t mask, int u, int m) {
    uint32_t out = 0, tmp = mask;
    while (tmp) { int b = __builtin_ctz(tmp); tmp &= tmp - 1; out |= (1u << ((b * u) % m)); }
    return out;
}
int canonical_orbit_size_subgrp(uint32_t mask, int m, const vector<int>& valid_u) {
    int stab = 0;
    for (int u : valid_u) {
        uint32_t sm = (u == 1 ? mask : scale_mask(mask, u, m));
        uint32_t tmp = sm;
        while (tmp) {
            int b = __builtin_ctz(tmp); tmp &= tmp - 1;
            uint32_t cand = (b == 0 ? sm : rotr_m(sm, b, m));
            if (cand < mask) return 0;
            if (cand == mask) stab++;
        }
    }
    int G_sz = m * (int)valid_u.size();
    CERT_CHECK(G_sz % stab == 0);
    return G_sz / stab;
}

bool is_singular_divfree(uint32_t mask, int m, const PolyField& F, const vector<PolyField::Elem>& pows) {
    int idx[26], k = 0;
    uint32_t tmp = mask;
    while (tmp) { idx[k++] = __builtin_ctz(tmp); tmp &= tmp - 1; }
    PolyField::Elem A[14][14];
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j)
            A[i][j] = pows[(idx[i] * idx[j]) % m];
    for (int i = 0; i < k; ++i) {
        int piv = -1;
        for (int r = i; r < k; ++r) if (!F.is_zero(A[r][i])) { piv = r; break; }
        if (piv == -1) return true;
        if (piv != i) for (int c = i; c < k; ++c) swap(A[i][c], A[piv][c]);
        PolyField::Elem pval = A[i][i];
        for (int r = i + 1; r < k; ++r) {
            if (!F.is_zero(A[r][i])) {
                PolyField::Elem ari = A[r][i];
                for (int c = i + 1; c < k; ++c)
                    A[r][c] = F.sub(F.mul(A[r][c], pval), F.mul(ari, A[i][c]));
            }
        }
    }
    return false;
}

// Runs the exhaustive check for F_m over F_p[x]/(mod_poly); returns the number of
// canonical orbits and the singular-orbit counts (z0 for w = x, z1 for w = x^{-1}).
struct Result { long long orbits, z0, z1; };
Result prove_order(int m, int p, vector<int> mod_poly) {
    CERT_CHECK(is_irreducible_rabin(mod_poly, p));
    PolyField F; F.p = p; F.d = (int)mod_poly.size() - 1;
    for (int i = 0; i <= F.d; ++i) F.mod_poly[i] = mod_poly[i];

    auto w0 = F.x_el();
    auto cur = F.one();
    for (int e = 1; e <= m; ++e) {
        cur = F.mul(cur, w0);
        bool is1 = (cur.c[0] == 1);
        for (int j = 1; j < F.d; ++j) if (cur.c[j] != 0) is1 = false;
        if (e < m) CERT_CHECK(!is1); else CERT_CHECK(is1);
    }

    set<int> p_pows;
    int pp = 1 % m;
    for (int i = 0; i < m; ++i) { p_pows.insert(pp); pp = (pp * p) % m; }
    vector<int> valid_u;
    for (int u = 1; u < m; ++u)
        if (__gcd(u, m) == 1 && p_pows.count((u * u) % m)) valid_u.push_back(u);
    bool neg_in_p = p_pows.count(m - 1) > 0;

    vector<PolyField::Elem> pows0(m), pows1(m);
    auto w1 = F.pow_el(w0, m - 1);
    pows0[0] = F.one(); pows1[0] = F.one();
    for (int i = 1; i < m; ++i) {
        pows0[i] = F.mul(pows0[i - 1], w0);
        pows1[i] = F.mul(pows1[i - 1], w1);
    }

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
    long long expected = 0;
    for (int k = 2; k <= max_k; ++k) {
        long long c = 1;
        for (int i = 1; i <= k; ++i) c = c * (m - i + 1) / i;
        expected += c;
    }
    CERT_CHECK(covered == expected);

    long long z0 = 0, z1 = 0;
    uint32_t bad_mask0 = 0, bad_mask1 = 0;
    #pragma omp parallel for schedule(dynamic, 32) reduction(+:z0, z1)
    for (size_t i = 0; i < orbits.size(); ++i) {
        if (is_singular_divfree(orbits[i], m, F, pows0)) { z0++; bad_mask0 = orbits[i]; }
        if (!neg_in_p) {
            if (is_singular_divfree(orbits[i], m, F, pows1)) { z1++; bad_mask1 = orbits[i]; }
        }
    }
    double sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[N=" << (m * p) << " = " << m << "*" << p << "] F_{" << p << "^" << F.d
         << "}, |valid_u|=" << valid_u.size() << ", -1 in <p>=" << neg_in_p
         << ", orbits=" << orbits.size() << ", orbit sum=" << covered
         << " (" << fixed << setprecision(2) << sec << "s)"
         << " -> z0=" << z0 << ", z1=" << z1;
    if (z0 == 0 && z1 == 0) cout << "  N = " << (m * p) << ": all principal minors nonzero";
    else cout << "  (bad_k0=" << __builtin_popcount(bad_mask0) << ", bad_k1=" << __builtin_popcount(bad_mask1) << ")";
    cout << endl;
    return {(long long)orbits.size(), z0, z1};
}

int main() {
    cout << "N = 110 = 22 * 5 via F_22 over F_{5^5}, and N = 105 = 21 * 5 via F_21 over F_{5^6}" << endl;
    // Phi_22 mod 5 = (x^5+x^4+4x^3+4x^2+3x+1)(x^5+3x^4+4x^3+4x^2+x+1).
    Result a = prove_order(22, 5, {1, 3, 4, 4, 1, 1});
    Result b = prove_order(22, 5, {1, 1, 4, 4, 3, 1});
    // Claimed result (Theorem 7.5(3)): 15 singular orbits out of 11,316 for each factor.
    CERT_CHECK(a.orbits == 11316 && a.z0 == 8 && a.z1 == 7 && a.z0 + a.z1 == 15);
    CERT_CHECK(b.orbits == 11316 && b.z0 == 7 && b.z1 == 8 && b.z0 + b.z1 == 15);
    // Phi_21 mod 5 factors x^6+2x^4+2x^3+2x^2+1 and x^6+4x^5+3x^4+x^3+3x^2+4x+1.
    Result c = prove_order(21, 5, {1, 0, 2, 2, 2, 0, 1});
    Result d = prove_order(21, 5, {1, 4, 3, 1, 3, 4, 1});
    CERT_CHECK(c.orbits == 4432 && c.z0 == 8 && c.z1 == 0);
    CERT_CHECK(d.orbits == 4432 && d.z0 == 10 && d.z1 == 0);
    return 0;
}
