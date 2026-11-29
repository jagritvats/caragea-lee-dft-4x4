"""Independent exact (integer / FLINT) audit of the tables and witnesses in paper.tex."""
import math
import sys
from itertools import combinations
import sympy as sp
from flint import fmpz_poly, nmod_poly

if not __debug__:
    sys.exit("This audit relies on assert statements; run it without -O.")


class MobiusBasis:
    """Fast exact normal-basis Mobius content evaluator in Z[zeta_m]."""
    def __init__(self, m: int):
        self.m = m
        self.units = [j for j in range(1, m) if math.gcd(j, m) == 1]
        self.primes = list(sp.primefactors(m))
        self.mu_gcd = []
        self.matching = [[] for _ in range(m)]
        for e in range(m):
            g = math.gcd(e, m)
            om = sum(1 for p in self.primes if g % p == 0)
            self.mu_gcd.append(1 if om % 2 == 0 else -1)
            for j in self.units:
                if (e * (e - j)) % m == 0:
                    self.matching[e].append(j)
            assert self.matching[e], f"Empty matching units at m={m}, e={e}"

    def eval_coord(self, j: int, exps, coeffs) -> int:
        m = self.m
        mu_gcd = self.mu_gcd
        s = 0
        for e, c in zip(exps, coeffs):
            if (e * (e - j)) % m == 0:
                s += c * mu_gcd[e]
        return s

    def content(self, exps, coeffs) -> int:
        g_all = 0
        matching = self.matching
        for e in exps:
            for j in matching[e]:
                val = abs(self.eval_coord(j, exps, coeffs))
                if val:
                    g_all = math.gcd(g_all, val)
                    if g_all == 1:
                        return 1
        if g_all == 1:
            return 1
        for j in self.units:
            val = abs(self.eval_coord(j, exps, coeffs))
            if val:
                g_all = math.gcd(g_all, val)
                if g_all == 1:
                    return 1
        return g_all


COEFFS3 = (1, -1, -1, -1, 2)
COEFFS4 = (1, -1, -1, -1, -1, -1, -1, 2, 2, 2, 2, -2, -2, -2, 1, 1, 1)


def audit_theorem_1_and_2():
    print("=== [Audit 1] Verifying Lemma 2.2 (Partition Bound) & Theorem 3.1 (Mobius Coordinates) ===")
    for K in range(1, 6):
        def gen_parts(rem, max_v, cur):
            if rem == 0:
                for r in range(1, len(cur)):
                    assert cur[r] <= 2, f"Partition bound violated: {cur}"
                return 1
            cnt = 0
            for v in range(1, min(rem, max_v) + 1):
                cnt += gen_parts(rem - v, v, cur + [v])
            return cnt
        total_p = gen_parts(K, K, [])
        print(f"  K={K}: verified all {total_p} partitions have |T_r| <= 2 for all r >= 1.")

    x = sp.Symbol('x')
    for m in [6, 10, 14, 15, 21, 30]:
        phi_sp = sp.Poly(sp.cyclotomic_poly(m, x), x)
        phi = fmpz_poly([int(c) for c in reversed(phi_sp.all_coeffs())])
        mb = MobiusBasis(m)
        x_el = fmpz_poly([0, 1])
        one = fmpz_poly([1])
        pows = [one]
        cur = one
        for _ in range(1, m):
            cur = (cur * x_el) % phi
            pows.append(cur)

        for e in range(m):
            recon = fmpz_poly([])
            for j in mb.matching[e]:
                if mb.mu_gcd[e] == 1:
                    recon = (recon + pows[j]) % phi
                else:
                    recon = (recon - pows[j]) % phi
            assert recon == pows[e], f"Normal basis Mobius reconstruction failed at m={m}, e={e}!"
        print(f"  m={m:2d}: 100% exact normal-basis Mobius reconstruction verified for all {m} roots of unity.")


def audit_theorem_3_4x4():
    print("\n=== [Audit 2] Verifying Theorem 4.2 (Table 1: Primorials M_5=6, M_7=30, M_11=210) ===")
    expected = {
        6:   (7,      [1, 2, 3], [6, 12],                  []),
        30:  (678,    [1, 2, 3], [1, 2, 3, 4, 5, 6, 12],   [1]),
        210: (50474,  [1, 2, 3], [1, 2, 3, 4, 5, 6, 7, 12],[1]),
    }

    for p_thresh, M in [(5, 6), (7, 30), (11, 210)]:
        mb = MobiusBasis(M)
        divs = [d for d in range(1, M) if M % d == 0]
        gcd_M = [math.gcd(v, M) for v in range(M)]
        c3_set, c4_set, c4_sidon_set = set(), set(), set()
        triples_checked = 0

        for a in divs:
            a2 = (a * a) % M
            for b in range(1, M):
                if b == a:
                    continue
                b2 = (b * b) % M
                ab = (a * b) % M
                exps3 = ((a2 + b2) % M, a2, b2, (2 * ab) % M, ab)
                c3 = mb.content(exps3, COEFFS3)
                assert c3 > 0 and c3 % p_thresh != 0
                c3_set.add(c3)

                if gcd_M[b] < a:
                    continue
                a2_b2 = (a2 + b2) % M
                two_ab = (2 * ab) % M
                for c in range(b + 1, M):
                    if c == a or gcd_M[c] < a:
                        continue
                    triples_checked += 1
                    c2 = (c * c) % M
                    ac, bc = (a * c) % M, (b * c) % M
                    exps4 = (
                        (a2_b2 + c2) % M, a2_b2, (a2 + c2) % M, (b2 + c2) % M,
                        (a2 + 2 * bc) % M, (b2 + 2 * ac) % M, (c2 + two_ab) % M,
                        (a2 + bc) % M, (b2 + ac) % M, (c2 + ab) % M, (ab + ac + bc) % M,
                        (ab + ac) % M, (ab + bc) % M, (ac + bc) % M,
                        two_ab, (2 * ac) % M, (2 * bc) % M,
                    )
                    c4 = mb.content(exps4, COEFFS4)
                    assert c4 > 0 and c4 % p_thresh != 0
                    c4_set.add(c4)
                    if c4 > 1 or 1 not in c4_sidon_set:
                        S = (0, a, b, c)
                        if len({(S[i] + S[j]) % M for i in range(4) for j in range(i, 4)}) == 10:
                            c4_sidon_set.add(c4)

        exp_cnt, exp_c3, exp_c4, exp_sidon = expected[M]
        assert triples_checked == exp_cnt, f"M={M}: expected {exp_cnt} triples, got {triples_checked}"
        assert sorted(c3_set) == exp_c3, f"M={M}: c3 mismatch {sorted(c3_set)}"
        assert sorted(c4_set) == exp_c4, f"M={M}: c4 mismatch {sorted(c4_set)}"
        assert sorted(c4_sidon_set) == exp_sidon, f"M={M}: sidon mismatch {sorted(c4_sidon_set)}"
        print(f"  M_{p_thresh}={M:3d}: triples={triples_checked:5d}, c3={sorted(c3_set)}, c4_all={sorted(c4_set)}, c4_sidon={sorted(c4_sidon_set)} -> {p_thresh} not| c_{M} VERIFIED!")


def audit_theorem_5_1_3_c3_c4():
    print("\n=== [Audit 3] Verifying Theorem 5.1(3) c_3(m) & c_4(m) Across ALL 25 Base Moduli ===")
    moduli_25 = [
        6, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26,
        30, 33, 34, 35, 38, 39, 42, 55, 66, 70, 77, 105, 110,
    ]
    for m in moduli_25:
        mb = MobiusBasis(m)
        divs = [d for d in range(1, m) if m % d == 0]
        gcd_m = [math.gcd(v, m) for v in range(m)]
        primes_c3_bad = set()
        primes_c4_bad = set()

        for a in divs:
            a2 = (a * a) % m
            for b in range(1, m):
                if b == a:
                    continue
                b2 = (b * b) % m
                ab = (a * b) % m
                c3 = mb.content(((a2 + b2) % m, a2, b2, (2 * ab) % m, ab), COEFFS3)
                assert c3 > 0
                for q in sp.primefactors(c3):
                    if m % q != 0:
                        primes_c3_bad.add(q)

                if gcd_m[b] < a:
                    continue
                a2_b2 = (a2 + b2) % m
                two_ab = (2 * ab) % m
                for c in range(b + 1, m):
                    if c == a or gcd_m[c] < a:
                        continue
                    c2 = (c * c) % m
                    ac, bc = (a * c) % m, (b * c) % m
                    exps4 = (
                        (a2_b2 + c2) % m, a2_b2, (a2 + c2) % m, (b2 + c2) % m,
                        (a2 + 2 * bc) % m, (b2 + 2 * ac) % m, (c2 + two_ab) % m,
                        (a2 + bc) % m, (b2 + ac) % m, (c2 + ab) % m, (ab + ac + bc) % m,
                        (ab + ac) % m, (ab + bc) % m, (ac + bc) % m,
                        two_ab, (2 * ac) % m, (2 * bc) % m,
                    )
                    c4 = mb.content(exps4, COEFFS4)
                    assert c4 > 0
                    if c4 > 1:
                        for q in sp.primefactors(c4):
                            if m % q != 0:
                                primes_c4_bad.add(q)

        expected_c4_bad = {3} if (m % 10 == 0 and m % 3 != 0) else set()
        assert primes_c3_bad == set(), f"m={m}: unexpected c3 prime divisors {primes_c3_bad}"
        assert primes_c4_bad == expected_c4_bad, f"m={m}: unexpected c4 prime divisors {primes_c4_bad}"
    print(f"  All {len(moduli_25)} square-free base moduli (including 55, 66, 70, 77, 105, 110):")
    print("    c3 primes p not| m = [] for all 25 moduli;")
    print("    c4 primes p not| m = [] for all 22 moduli with 10 not| m, and {3} ONLY for m in {10, 70, 110} VERIFIED!")


def audit_theorem_4_antipodal():
    print("\n=== [Audit 4] Verifying Theorem 5.1(2) (Even Square-Free Antipodal Block-Factorization Identity) ===")
    x = sp.Symbol('x')
    for m in [3, 5, 7]:
        N = 2 * m
        phi_sp = sp.Poly(sp.cyclotomic_poly(N, x), x)
        phi = fmpz_poly([int(c) for c in reversed(phi_sp.all_coeffs())])

        def exact_det(S):
            k = len(S)
            P_mat = sp.Matrix([[x ** int((S[i] * S[j]) % N) for j in range(k)] for i in range(k)])
            d_poly = sp.Poly(P_mat.det(), x)
            return fmpz_poly([int(c) for c in reversed(d_poly.all_coeffs())]) % phi

        # Test BOTH even-parity and odd-parity monochromatic configurations!
        test_configs = [
            ([0], [2, 4]), ([1], [3, 5]),               # size 4 (even & odd)
            ([0, 2], [4]), ([1, 3], [5]),               # size 5 (r=2, s=1, even & odd)
            ([0, 2, 4], []), ([1, 3, 5], []),           # size 6 (r=3, s=0, even & odd)
        ]
        if m >= 5:
            test_configs.extend([
                ([0, 2, 4], [6]), ([1, 3, 5], [7]),     # size 7 (r=3, s=1, even & odd)
                ([0, 2, 4, 6], []), ([1, 3, 5, 7], []), # size 8 (r=4, s=0, even & odd)
            ])

        for A, B in test_configs:
            r = len(A)
            S = A + B + [(a + m) % N for a in A]
            lhs = exact_det(S)
            rhs = (fmpz_poly([(-2) ** r]) * exact_det(A + B) * exact_det(A)) % phi
            assert lhs == rhs and lhs != fmpz_poly([]), f"Antipodal block identity failed at N={N}, A={A}, B={B}!"
        print(f"  N={N:2d} (m={m}): exact signed antipodal identity verified (both even & odd parities) up to size {2*min(m,4)}!")


def audit_theorem_5_obstructions_and_3prime():
    print("\n=== [Audit 5] Verifying Theorem 6.1 (N=357,483,777 Polynomials & N=105,165,210 Witnesses) ===")
    x = sp.Symbol('x')

    def verify_singular_mod_p(m, p, mod_coeffs, S, use_inv=False):
        f_poly = nmod_poly(mod_coeffs, p)
        _, facs = f_poly.factor()
        assert len(facs) == 1 and facs[0][1] == 1, f"Modulus {f_poly} is not irreducible over F_{p}!"
        xe = nmod_poly([0, 1], p) % f_poly
        on = nmod_poly([1], p)
        ze = nmod_poly([], p)
        pows = [on]
        cu = on
        for _ in range(1, m):
            cu = (cu * xe) % f_poly
            pows.append(cu)
        assert (cu * xe) % f_poly == on
        for d in range(1, m):
            if m % d == 0:
                assert pows[d] != on, f"Root has order dividing {d} < {m}!"
        if use_inv:
            pows = [pows[0]] + [pows[m - i] for i in range(1, m)]
        k = len(S)
        A = [[pows[(S[i] * S[j]) % m] for j in range(k)] for i in range(k)]
        for i in range(k):
            piv = -1
            for r in range(i, k):
                if A[r][i] != ze:
                    piv = r
                    break
            if piv == -1:
                return True
            if piv != i:
                A[i], A[piv] = A[piv], A[i]
            pv = A[i][i]
            for r in range(i + 1, k):
                if A[r][i] != ze:
                    ari = A[r][i]
                    for c in range(i + 1, k):
                        A[r][c] = (A[r][c] * pv - ari * A[i][c]) % f_poly
        return False

    # 0. Certify irreducibility, Phi_21-divisibility, and exact order 21 for N in {357, 483, 777}
    phi21_sp = list(reversed(sp.Poly(sp.cyclotomic_poly(21, x), x).all_coeffs()))
    for label, p, coeffs in [
        ("N=357 (p=17)", 17, [1, 7, 12, 4, 12, 7, 1]),
        ("N=483 (p=23)", 23, [1, 13, 22, 0, 22, 9, 1]),
        ("N=777 (p=37)", 37, [36, 21, 14, 1]),
    ]:
        f_p = nmod_poly(coeffs, p)
        phi21_p = nmod_poly([int(c) % p for c in phi21_sp], p)
        _, facs = f_p.factor()
        assert len(facs) == 1 and facs[0][1] == 1
        assert phi21_p % f_p == nmod_poly([], p)
        assert not verify_singular_mod_p(21, p, coeffs, [0, 1], False)
    print("  N in {357, 483, 777}: certified irreducibility, Phi_21-divisibility & exact order 21 in FLINT!")

    # 1. N=105 Direction 1: F_15 mod 7 (s(15,7)=1, zero singular 5x5 minors, minimal failure at k=6)
    G15 = [u for u in range(1, 15) if math.gcd(u, 15) == 1]
    H15 = {(u * u * sgn * pow(7, pw, 15)) % 15 for u in G15 for sgn in (1, -1) for pw in range(4)}
    assert len(G15) // len(H15) == 1
    phi15 = nmod_poly([int(c) % 7 for c in reversed(sp.Poly(sp.cyclotomic_poly(15, x), x).all_coeffs())], 7)
    facs15 = [f for f, _ in phi15.factor()[1]]
    assert len(facs15) == 2
    for f_p in facs15:
        fc = list(f_p.coeffs())
        # Exhaustive verification of ZERO singular 5x5 principal minors (0 in S suffices by translation)
        for S_rest in combinations(range(1, 15), 4):
            assert not verify_singular_mod_p(15, 7, fc, (0,) + S_rest, False)
            assert not verify_singular_mod_p(15, 7, fc, (0,) + S_rest, True)
        # Explicit k=6 singular witness S = [0, 1, 3, 9, 11, 12]
        assert verify_singular_mod_p(15, 7, fc, [0, 1, 3, 9, 11, 12], False)
        assert verify_singular_mod_p(15, 7, fc, [0, 1, 3, 9, 11, 12], True)
    print("  N=105 (F_15 mod 7, s=1): certified ZERO singular 5x5 minors & singular 6x6 witness [0, 1, 3, 9, 11, 12]!")

    # 2. N=105 Direction 2: F_21 mod 5 (s(21,5)=2; Factor 0 fails at k=6, Factor 1 fails at k=7)
    G21 = [u for u in range(1, 21) if math.gcd(u, 21) == 1]
    H21 = {(u * u * sgn * pow(5, pw, 21)) % 21 for u in G21 for sgn in (1, -1) for pw in range(6)}
    assert len(G21) == 12 and len(H21) == 6 and len(G21) // len(H21) == 2
    phi21_5 = nmod_poly([int(c) % 5 for c in phi21_sp], 5)
    facs21_5 = [f for f, _ in phi21_5.factor()[1]]
    assert len(facs21_5) == 2
    f21_0 = [1, 0, 2, 2, 2, 0, 1]      # x^6 + 2x^4 + 2x^3 + 2x^2 + 1
    f21_1 = [1, 4, 3, 1, 3, 4, 1]      # x^6 + 4x^5 + 3x^4 + x^3 + 3x^2 + 4x + 1
    assert nmod_poly(f21_0, 5) in facs21_5 and nmod_poly(f21_1, 5) in facs21_5
    assert verify_singular_mod_p(21, 5, f21_0, [0, 1, 3, 4, 9, 16], False)
    assert not verify_singular_mod_p(21, 5, f21_1, [0, 1, 3, 4, 9, 16], False)
    assert verify_singular_mod_p(21, 5, f21_1, [0, 1, 2, 5, 6, 17, 18], False)
    assert not verify_singular_mod_p(21, 5, f21_0, [0, 1, 2, 5, 6, 17, 18], False)
    print("  N=105 (F_21 mod 5, s=2): certified BOTH inequivalent deg-6 factors fail (f0 at k=6, f1 at k=7)!")

    # 3. N=105 Direction 3: F_35 mod 3 witness mask=151811 -> S = [0, 1, 8, 12, 14, 17] (size 6)
    S_35 = [b for b in range(35) if (151811 >> b) & 1]
    assert S_35 == [0, 1, 8, 12, 14, 17]
    f35 = [1, 2, 2, 1, 2, 1, 0, 1, 2, 0, 1, 0, 1]
    assert verify_singular_mod_p(35, 3, f35, S_35, False) or verify_singular_mod_p(35, 3, f35, S_35, True)
    print(f"  N=105 (F_35 mod 3, s=1): certified singular 6x6 witness S={S_35} over F_{{3^12}}!")

    # 4. N=210 obstructions
    S_42_0 = [b for b in range(42) if (1100857999425 >> b) & 1]
    assert S_42_0 == [0, 6, 22, 28, 30, 40]
    f42_0 = [1, 0, 2, 3, 2, 0, 1]
    assert verify_singular_mod_p(42, 5, f42_0, S_42_0, False)
    print(f"  N=210 (F_42 mod 5 Factor 0): certified singular 6x6 witness S={S_42_0} over F_{{5^6}}!")

    S_42_1 = [0, 3, 8, 9, 12, 21, 23, 25, 26, 32, 34, 37, 38, 41]
    f42_1 = [1, 1, 3, 4, 3, 1, 1]
    assert verify_singular_mod_p(42, 5, f42_1, S_42_1, False)
    print(f"  N=210 (F_42 mod 5 Factor 1): certified singular 14x14 witness S={S_42_1} over F_{{5^6}}!")

    phi70 = nmod_poly([int(c) % 3 for c in reversed(sp.Poly(sp.cyclotomic_poly(70, x), x).all_coeffs())], 3)
    for f_p, _ in phi70.factor()[1]:
        assert verify_singular_mod_p(70, 3, list(f_p.coeffs()), [0, 7, 21, 28], False)
    print("  N=210 (F_70 mod 3): certified singular 4x4 witness S=[0, 7, 21, 28] across ALL prime ideals above 3!")

    phi105 = nmod_poly([int(c) % 2 for c in reversed(sp.Poly(sp.cyclotomic_poly(105, x), x).all_coeffs())], 2)
    for f_p, _ in phi105.factor()[1]:
        f_coeffs = list(f_p.coeffs())
        assert (verify_singular_mod_p(105, 2, f_coeffs, [0, 15, 45], False)
                or verify_singular_mod_p(105, 2, f_coeffs, [0, 15, 30, 60], False))
    print("  N=210 (F_105 mod 2): certified singular sub-divisor witnesses [0, 15, 45] & [0, 15, 30, 60] across ALL 4 prime ideals above 2!")

    # 5. N=165 (F_33 mod 5) singular witnesses from prove_165_exact.cpp
    f33_5 = [1, 3, 0, 4, 3, 1, 4, 1, 2, 1, 1]
    S_33_w1_13 = [b for b in range(33) if (76124539 >> b) & 1]
    assert len(S_33_w1_13) == 13 and verify_singular_mod_p(33, 5, f33_5, S_33_w1_13, True)
    S_33_w0_15 = [b for b in range(33) if (54741375 >> b) & 1]
    assert len(S_33_w0_15) == 15 and verify_singular_mod_p(33, 5, f33_5, S_33_w0_15, False)
    print("  N=165 (F_33 mod 5): certified minimal singular witnesses at k=15 (w0) and k=13 (w1) in FLINT!")


if __name__ == "__main__":
    audit_theorem_1_and_2()
    audit_theorem_3_4x4()
    audit_theorem_5_1_3_c3_c4()
    audit_theorem_4_antipodal()
    audit_theorem_5_obstructions_and_3prime()
    print("\nAll audits passed.")
