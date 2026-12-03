"""Exact checks of the TwistLevelTwo statements (Gaussian-integer and Q(i) arithmetic, no floating point).

For each prime p in the stated ranges this script computes the twist tw(p) = sum_{n<p} (n/p) i^{floor(n^2/p)}
directly and compares it with every formula of the development:
  * p = 1 mod 8:  tw = 2(q(psi) + q(psi^-1)) = 4 Re q(psi) = -2 Re B_{1,psi chi_-4}, and B_{1,psi chi_-4} = -2 q(psi),
  * p = 5 mod 8:  tw = -2i Re[(conj psi(2) - 2) beta] = 2i(2k - t) with psi(2) = i, beta = B_{1,psi} = k + it,
  * every odd quartic psi: S_psi(1/2) = (conj psi(2) - 2) B_{1,psi}; every quartic psi: psi(-1) = (-1)^((p-1)/4),
  * p = 3 mod 4:  tw = (1+i) sum_{s in QR} (-1)^s i^{<s^2>}, 6 sum_{n in QR} b(n) = (p-1)(p-2) - 3(p-1)h(-p),
    Re tw = (2 - (2/p)) h(-p) and Im tw = -1 modulo 4.
Complex numbers are pairs of Fractions; quartic characters are built from a primitive root.
"""
from fractions import Fraction as Fr
import sys

def primes(n):
    s = bytearray([1]) * n; s[0:2] = b'\0\0'
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n) if s[i]]

def mul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def add(a, b): return (a[0]+b[0], a[1]+b[1])
def sc(c, a): return (c*a[0], c*a[1])
IP = [(1, 0), (0, 1), (-1, 0), (0, -1)]          # i^k

def leg(n, p):
    n %= p
    if n == 0: return 0
    return 1 if pow(n, (p-1)//2, p) == 1 else -1

def primroot(p):
    fs = [q for q in primes(p) if (p-1) % q == 0]
    for g in range(2, p):
        if all(pow(g, (p-1)//q, p) != 1 for q in fs): return g

def quartic(p, e):
    """psi(g^k) = i^(e k), e = 1 or 3."""
    g = primroot(p); psi = [(0, 0)] * p; x = 1
    for k in range(p-1):
        psi[x] = IP[(e*k) % 4]; x = x * g % p
    return psi

def chi4(n): return [0, 1, 0, -1][n % 4]

def hneg(p):  # h(-p) for p = 3 mod 4, p > 3, by Dirichlet
    return -sum(a*leg(a, p) for a in range(1, p)) // p

def tw(p):
    s = (0, 0)
    for n in range(1, p):
        s = add(s, sc(leg(n, p), IP[(n*n//p) % 4]))
    return s

def check(N1, N3):
    bad = 0; c1 = c5 = c3 = 0
    for p in primes(N1):
        if p % 4 != 1: continue
        T = tw(p)
        for e in (1, 3):
            psi = quartic(p, e); inv = quartic(p, 4 - e)
            q = lambda ch: (sum(ch[n][0] for n in range(1, (p-1)//4 + 1)), sum(ch[n][1] for n in range(1, (p-1)//4 + 1)))
            h = lambda ch: (sum(ch[n][0] for n in range(1, (p-1)//2 + 1)), sum(ch[n][1] for n in range(1, (p-1)//2 + 1)))
            # psi^2 = Legendre, psi(-1) = (-1)^((p-1)/4)
            if any(mul(psi[a], psi[a]) != (leg(a, p), 0) for a in range(1, p)): bad += 1
            if psi[p-1] != ((-1) ** ((p-1)//4), 0): bad += 1
            beta = (Fr(sum(a*psi[a][0] for a in range(1, p)), p), Fr(sum(a*psi[a][1] for a in range(1, p)), p))
            w = (psi[2][0], -psi[2][1])
            if p % 8 == 5:
                # half-sum identity
                if h(psi) != mul((w[0]-2, w[1]), beta): bad += 1
                X = mul((w[0]-2, w[1]), beta)[0]
                if T != (0, -2*X): bad += 1
                if psi[2] == (0, 1) and T != (0, 2*(2*beta[0] - beta[1])): bad += 1
                c5 += 1
            else:
                qq = q(psi); qi = q(inv)
                if T != sc(2, add(qq, qi)) or T != (4*qq[0], 0): bad += 1
                B4 = [0, 0]
                for n in range(1, 4*p + 1):
                    v = sc(n*chi4(n), psi[n % p]); B4[0] += v[0]; B4[1] += v[1]
                B4 = (Fr(B4[0], 4*p), Fr(B4[1], 4*p))
                if B4 != sc(-2, qq) or T[0] != -2*B4[0]: bad += 1
                c1 += 1
    for p in primes(N3):
        if p % 4 != 3 or p == 3: continue
        T = tw(p); hh = hneg(p)
        QR = [s for s in range(1, p) if leg(s, p) == 1]
        F = (0, 0)
        for s in QR: F = add(F, sc((-1) ** s, IP[(s*s % p) % 4]))
        if T != mul((1, 1), F): bad += 1
        if 6*sum(n*n//p for n in QR) != (p-1)*(p-2) - 3*(p-1)*hh: bad += 1
        if (T[0] - (2 - leg(2, p))*hh) % 4 != 0 or (T[1] + 1) % 4 != 0: bad += 1
        c3 += 1
    return bad, c1, c5, c3

if __name__ == '__main__':
    N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
    N3 = int(sys.argv[2]) if len(sys.argv) > 2 else 6000
    bad, c1, c5, c3 = check(N1, N3)
    print(f"p = 1 mod 8, both quartic characters: {c1} cases (primes below {N1})")
    print(f"p = 5 mod 8, both quartic characters: {c5} cases (primes below {N1})")
    print(f"p = 3 mod 4, 7 <= p < {N3}: {c3} primes")
    print("failures:", bad)
