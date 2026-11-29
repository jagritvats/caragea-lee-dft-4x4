import math
import random
import sympy as sp
from flint import fmpz_poly
import sys

if not __debug__:
    sys.exit("This check relies on assert statements; run it without -O.")

def poly_content(p: fmpz_poly) -> int:
    coeffs = [abs(int(c)) for c in p.coeffs() if int(c) != 0]
    if not coeffs:
        return 0
    g = coeffs[0]
    for c in coeffs[1:]:
        g = math.gcd(g, c)
    return g

def mobius_content(m: int, exps, coeffs) -> int:
    units = [j for j in range(1, m) if math.gcd(j, m) == 1]
    primes = list(sp.primefactors(m))
    mu_gcd = []
    for e in range(m):
        g = math.gcd(e, m)
        om = sum(1 for p in primes if g % p == 0)
        mu_gcd.append(1 if om % 2 == 0 else -1)

    g_all = 0
    for j in units:
        coord = 0
        for e, c in zip(exps, coeffs):
            if (e * (e - j)) % m == 0:
                coord += c * mu_gcd[e]
        g_all = math.gcd(g_all, abs(coord))
        if g_all == 1:
            return 1
    return g_all

def verify_equivalence():
    x = sp.Symbol('x')
    coeffs4 = [1, -1, -1, -1, -1, -1, -1, 2, 2, 2, 2, -2, -2, -2, 1, 1, 1]
    rng = random.Random(2026)

    for m in [6, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]:
        phi_sp = sp.Poly(sp.cyclotomic_poly(m, x), x)
        phi_coeffs = [int(c) for c in reversed(phi_sp.all_coeffs())]
        phi = fmpz_poly(phi_coeffs)
        x_el = fmpz_poly([0, 1])
        one = fmpz_poly([1])
        pows = [one]
        cur = one
        for _ in range(1, m):
            cur = (cur * x_el) % phi
            pows.append(cur)

        trials = 500 if m >= 30 else 2000
        checked = 0
        for _ in range(trials):
            a, b, c = sorted(rng.sample(range(1, m), 3))
            u11, u22, u33 = pows[(a*a)%m]-one, pows[(b*b)%m]-one, pows[(c*c)%m]-one
            u12, u13, u23 = pows[(a*b)%m]-one, pows[(a*c)%m]-one, pows[(b*c)%m]-one
            t1 = u11 * (u22 * u33 - u23 * u23)
            t2 = u12 * (u12 * u33 - u23 * u13)
            t3 = u13 * (u12 * u23 - u22 * u13)
            det4 = (t1 - t2 + t3) % phi
            c_flint = poly_content(det4)

            a2, b2, c2 = (a*a)%m, (b*b)%m, (c*c)%m
            ab, ac, bc = (a*b)%m, (a*c)%m, (b*c)%m
            exps4 = [
                (a2 + b2 + c2) % m,
                (a2 + b2) % m,
                (a2 + c2) % m,
                (b2 + c2) % m,
                (a2 + 2 * bc) % m,
                (b2 + 2 * ac) % m,
                (c2 + 2 * ab) % m,
                (a2 + bc) % m,
                (b2 + ac) % m,
                (c2 + ab) % m,
                (ab + ac + bc) % m,
                (ab + ac) % m,
                (ab + bc) % m,
                (ac + bc) % m,
                (2 * ab) % m,
                (2 * ac) % m,
                (2 * bc) % m,
            ]
            c_mob = mobius_content(m, exps4, coeffs4)
            assert c_flint == c_mob, f"Mismatch at m={m}, (a,b,c)=({a},{b},{c}): flint={c_flint}, mob={c_mob}"
            checked += 1
        print(f"m={m:3d}: 100% EXACT MATCH across {checked} 4x4 minors between FLINT mod Phi_m and Mobius normal-basis formula!")

if __name__ == "__main__":
    verify_equivalence()
