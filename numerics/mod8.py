"""Observation (no refinement modulo 8). Input: the output of `./tt 300000` (p, Re tw, Im tw, h(-p) per line).

Checks, for the primes p = 3 mod 4, 7 <= p < 3e5:
  * the congruences Re tw = (2 - (2/p)) h(-p) and Im tw = -1 (mod 4) (Theorem 5.3, proved);
  * whether Re tw mod 8 or Im tw mod 8 is a function of (p mod 64, h(-p) mod 32), alone or with the other coordinate
    mod 8 added: a key that occurs with two different values is a witness that it is not;
  * the counts of the second bits (Re tw - (2 - (2/p)) h)/4 and (Im tw + 1)/4 modulo 2 in each class p mod 8.
"""
import sys
from collections import defaultdict

rows = [tuple(map(int, l.split())) for l in open(sys.argv[1] if len(sys.argv) > 1 else "tt_300000.txt")]
def leg2(p): return 1 if p % 8 in (1, 7) else -1
bad = sum(1 for p, r, i, h in rows if (r - (2 - leg2(p)) * h) % 4 or (i + 1) % 4)
print(f"{len(rows)} primes p = 3 mod 4, {rows[0][0]} <= p <= {rows[-1][0]}; mod 4 failures: {bad}")

def function_test(key, val, label):
    seen = {}; wit = None
    for row in rows:
        k, v = key(row), val(row)
        if k in seen and seen[k][0] != v:
            wit = (seen[k][1], row[0]); break
        seen.setdefault(k, (v, row[0]))
    print(f"  {label}: " + ("not a function; witness primes %d and %d" % wit if wit else "consistent with a function"))

for name, j, o in (("Re tw", 1, 2), ("Im tw", 2, 1)):
    print(name, "mod 8")
    function_test(lambda r: (r[0] % 64, r[3] % 32), lambda r: r[j] % 8, "key (p mod 64, h mod 32)")
    function_test(lambda r: (r[0] % 64, r[3] % 32, r[o] % 8), lambda r: r[j] % 8,
                  "key (p mod 64, h mod 32, other coordinate mod 8)")

print("second bits by p mod 8: (count of 0, count of 1)")
for c in (3, 7):
    sel = [r for r in rows if r[0] % 8 == c]
    a = [((r[1] - (2 - leg2(r[0])) * r[3]) // 4) % 2 for r in sel]
    b = [((r[2] + 1) // 4) % 2 for r in sel]
    print(f"  p = {c} mod 8 ({len(sel)} primes): Re bit {a.count(0)}, {a.count(1)};  Im bit {b.count(0)}, {b.count(1)}")
