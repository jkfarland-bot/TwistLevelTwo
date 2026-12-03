"""Determinant certificates: at p = 3 mod 4 neither coordinate of tw(p) is an affine combination of 1, p and the
seventeen class numbers h_d(p) = h(Q(sqrt(-dp))), d in D, with coefficients depending only on p mod 120; nor is Im tw
affine in those and Re tw.

For each class r in {7, 43} mod 120, take the first 21 primes p = r mod 120 with every dp squarefree. Rows
(1, p, (h_d(p))_d, X) on the first 20 primes give a 20 x 20 matrix for X = Re tw and X = Im tw; rows
(1, p, (h_d(p))_d, Re tw, Im tw) on all 21 give a 21 x 21 matrix. A nonzero determinant excludes the identity on that
class, since the coefficients would be a nonzero null vector. Class numbers come from ./hcl (reduced forms);
tw(p) is computed directly. Exact rational arithmetic throughout.
"""
import subprocess
from fractions import Fraction
from math import isqrt

DS = [1, 2, 3, 5, 6, 7, 10, 11, 13, 14, 15, 17, 19, 21, 22, 23, 26]

def isprime(n): return n > 1 and all(n % q for q in range(2, isqrt(n) + 1))
def sqfree(n): return all(n % (q * q) for q in range(2, isqrt(n) + 1))
def fund(m): return -m if (-m) % 4 == 1 else -4 * m
def leg(n, p):
    n %= p
    return 0 if n == 0 else (1 if pow(n, (p - 1) // 2, p) == 1 else -1)

def tw(p):
    re = im = 0
    for n in range(1, p):
        l = leg(n, p); k = (n * n // p) % 4
        if k == 0: re += l
        elif k == 1: im += l
        elif k == 2: re -= l
        else: im -= l
    return re, im

def det(M):
    M = [[Fraction(x) for x in r] for r in M]; n = len(M); d = Fraction(1)
    for i in range(n):
        pv = next((r for r in range(i, n) if M[r][i] != 0), None)
        if pv is None: return 0
        if pv != i: M[i], M[pv] = M[pv], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            if f: M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return d

for r in (7, 43):
    ps = [p for p in range(r, 10 ** 5, 120) if isprime(p) and all(sqfree(d * p) for d in DS)][:21]
    H = list(map(int, subprocess.run(["./hcl"] + [str(fund(d * p)) for p in ps for d in DS],
                                     capture_output=True, text=True, check=True).stdout.split()))
    rows = [H[17 * i:17 * i + 17] for i in range(21)]
    T = [tw(p) for p in ps]
    print(f"class {r} mod 120: primes {ps[0]} .. {ps[19]} (20), .. {ps[20]} (21)")
    for name, j in (("Re tw", 0), ("Im tw", 1)):
        M = [[1, p] + h + [t[j]] for p, h, t in zip(ps[:20], rows[:20], T[:20])]
        print(f"  X = {name}: det = {det(M)}")
    M = [[1, p] + h + [t[0], t[1]] for p, h, t in zip(ps, rows, T)]
    print(f"  (Re tw, Im tw): det = {det(M)}")
