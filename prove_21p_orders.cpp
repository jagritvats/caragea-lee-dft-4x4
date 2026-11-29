#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

#include "cert_check.hpp"

// Exhaustive check of all principal minors of F_21 (m = 21 = 3*7) over F_p[x]/(f) for every
// irreducible factor f of Phi_21 mod p of degree 1, 2 or 3, found by direct search, for
// p in {13, 29, 41} (degree 2), 43 (degree 1) and 37 (degree 3). (p = 17, 23 have degree-6
// factors and are handled in prove_21p_deg6.cpp.) Exits nonzero unless every singular-orbit
// count matches the expected values.

struct ModPoly {
    int p, d;
    vector<int> c; // monic degree d: c[0]..c[d], c[d] = 1
};

struct PolyElem {
    int c[6];
    bool is_zero(int d) const {
        for (int i = 0; i < d; ++i) if (c[i] != 0) return false;
        return true;
    }
};

inline PolyElem mul_poly(const PolyElem& a, const PolyElem& b, const ModPoly& mp) {
    int p = mp.p, d = mp.d;
    int tmp[11] = {0};
    for (int i = 0; i < d; ++i) {
        if (!a.c[i]) continue;
        for (int j = 0; j < d; ++j) tmp[i + j] += a.c[i] * b.c[j];
    }
    for (int i = 2 * d - 2; i >= d; --i) {
        int q = tmp[i] % p;
        if (q < 0) q += p;
        if (q) {
            for (int j = 0; j <= d; ++j) tmp[i - d + j] -= q * mp.c[j];
        }
    }
    PolyElem res = {{0,0,0,0,0,0}};
    for (int i = 0; i < d; ++i) {
        res.c[i] = tmp[i] % p;
        if (res.c[i] < 0) res.c[i] += p;
    }
    return res;
}

inline PolyElem sub_poly(const PolyElem& a, const PolyElem& b, int p, int d) {
    PolyElem res = {{0,0,0,0,0,0}};
    for (int i = 0; i < d; ++i) {
        int v = a.c[i] - b.c[i];
        if (v < 0) v += p;
        res.c[i] = v;
    }
    return res;
}

bool is_singular_m(int m, uint32_t mask, const vector<PolyElem>& pows, const ModPoly& mp) {
    int idx[14], k = 0;
    uint32_t tmp = mask;
    while (tmp) {
        idx[k++] = __builtin_ctz(tmp);
        tmp &= tmp - 1;
    }
    PolyElem A[14][14];
    for (int i = 0; i < k; ++i)
        for (int j = 0; j < k; ++j)
            A[i][j] = pows[(idx[i] * idx[j]) % m];

    int p = mp.p, d = mp.d;
    for (int i = 0; i < k; ++i) {
        int piv = -1;
        for (int r = i; r < k; ++r) {
            if (!A[r][i].is_zero(d)) { piv = r; break; }
        }
        if (piv == -1) return true;
        if (piv != i) {
            for (int c = i; c < k; ++c) swap(A[i][c], A[piv][c]);
        }
        PolyElem piv_val = A[i][i];
        for (int r = i + 1; r < k; ++r) {
            if (!A[r][i].is_zero(d)) {
                PolyElem ari = A[r][i];
                for (int c = i + 1; c < k; ++c) {
                    PolyElem t1 = mul_poly(A[r][c], piv_val, mp);
                    PolyElem t2 = mul_poly(ari, A[i][c], mp);
                    A[r][c] = sub_poly(t1, t2, p, d);
                }
            }
        }
    }
    return false;
}

int main() {
    // Canonical pure-translation orbits for m = 21 (no scaling symmetry is assumed).
    vector<uint32_t> trans_orbits;
    long long subset_sum = 0;
    for (uint32_t x = 1; x < (1u << 20); ++x) {
        int k = __builtin_popcount(x) + 1;
        if (k < 2 || k > 10) continue;
        uint32_t mask = (x << 1) | 1u;
        bool canon = true;
        int stab = 0;
        uint32_t tmp = mask;
        while (tmp) {
            int b = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            uint32_t rot = ((mask >> b) | (mask << (21 - b))) & ((1u << 21) - 1u);
            if (rot < mask) { canon = false; break; }
            if (rot == mask) stab++;
        }
        if (canon) {
            trans_orbits.push_back(mask);
            subset_sum += 21 / stab;
        }
    }
    CERT_CHECK(subset_sum == (1LL << 20) - 1 - 21);
    cout << "m = 21: " << trans_orbits.size() << " pure-translation orbits (exact sum = " << subset_sum << ")." << endl;

    // Factors of Phi_21(x) = x^12 - x^11 + x^9 - x^8 + x^6 - x^4 + x^3 - x + 1 mod p:
    // Phi_21 coefficients (constant term first).
    int phi21[13] = {1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1};
    auto divides_phi21 = [&](const ModPoly& mp) {
        PolyElem x = {{0,0,0,0,0,0}};
        if (mp.d > 1) x.c[1] = 1;
        else x.c[0] = (mp.p - mp.c[0]) % mp.p;
        PolyElem cur = {{1,0,0,0,0,0}};
        PolyElem sum = {{0,0,0,0,0,0}};
        for (int i = 0; i <= 12; ++i) {
            if (phi21[i] != 0) {
                int s = (phi21[i] % mp.p + mp.p) % mp.p;
                for (int j = 0; j < mp.d; ++j)
                    sum.c[j] = (sum.c[j] + s * cur.c[j]) % mp.p;
            }
            if (i < 21) cur = mul_poly(cur, x, mp);
        }
        return sum.is_zero(mp.d);
    };

    map<int, vector<pair<int, int>>> results;
    for (pair<int, int> pd : vector<pair<int,int>>{{13, 2}, {29, 2}, {41, 2}, {43, 1}, {37, 3}}) {
        int p = pd.first, d = pd.second;
        vector<ModPoly> factors;
        if (d == 1) {
            for (int c0 = 1; c0 < p; ++c0) {
                ModPoly mp = {p, 1, {c0, 1}};
                if (divides_phi21(mp)) factors.push_back(mp);
            }
        } else if (d == 2) {
            for (int c0 = 1; c0 < p; ++c0)
                for (int c1 = 0; c1 < p; ++c1) {
                    ModPoly mp = {p, 2, {c0, c1, 1}};
                    if (divides_phi21(mp)) factors.push_back(mp);
                }
        } else if (d == 3) {
            for (int c0 = 1; c0 < p; ++c0)
                for (int c1 = 0; c1 < p; ++c1)
                    for (int c2 = 0; c2 < p; ++c2) {
                        ModPoly mp = {p, 3, {c0, c1, c2, 1}};
                        if (divides_phi21(mp)) factors.push_back(mp);
                    }
        }
        CERT_CHECK((int)factors.size() == 12 / d);
        cout << "\nTesting N = " << 21 * p << " (F_21 mod " << p << ", deg=" << d << ", " << factors.size() << " factors):" << endl;
        for (int fi = 0; fi < (int)factors.size(); ++fi) {
            ModPoly mp = factors[fi];
            PolyElem x = {{0,0,0,0,0,0}};
            if (d > 1) x.c[1] = 1;
            else x.c[0] = (p - mp.c[0]) % p;
            vector<PolyElem> pows0(21), pows1(21);
            pows0[0] = {{1,0,0,0,0,0}};
            for (int i = 1; i < 21; ++i) pows0[i] = mul_poly(pows0[i - 1], x, mp);
            pows1[0] = pows0[0];
            for (int i = 1; i < 21; ++i) pows1[i] = pows0[21 - i];

            int z0 = 0, z1 = 0;
            #pragma omp parallel for reduction(+:z0, z1)
            for (int i = 0; i < (int)trans_orbits.size(); ++i) {
                uint32_t mask = trans_orbits[i];
                if (is_singular_m(21, mask, pows0, mp)) z0++;
                if (is_singular_m(21, mask, pows1, mp)) z1++;
            }
            cout << "  Factor " << fi << " (";
            for (int c : mp.c) cout << c << " ";
            cout << "): z0=" << z0 << ", z1=" << z1;
            if (z0 == 0 && z1 == 0) cout << "  (no singular minor: certifies P(" << 21 * p << "))";
            cout << endl;
            results[p].push_back({z0, z1});
        }
    }
    const map<int, vector<pair<int, int>>> expected = {
        {13, {{385, 405}, {385, 405}, {385, 405}, {405, 385}, {405, 385}, {405, 385}}},
        {29, {{82, 78}, {78, 82}, {82, 78}, {82, 78}, {78, 82}, {78, 82}}},
        {41, {{55, 55}, {55, 55}, {55, 55}, {55, 55}, {55, 55}, {55, 55}}},
        {43, {{1206, 1220}, {1206, 1220}, {1136, 1174}, {1174, 1136}, {1136, 1174}, {1206, 1220},
              {1220, 1206}, {1220, 1206}, {1220, 1206}, {1174, 1136}, {1136, 1174}, {1174, 1136}}},
        {37, {{0, 24}, {0, 0}, {0, 0}, {24, 0}}}};
    CERT_CHECK(results == expected);
    cout << "\nAll singular-orbit counts match; P(777) certified by the factors x^3+14x^2+21x+36"
         << " and x^3+16x^2+23x+36 of Phi_21 mod 37." << endl;
    return 0;
}
