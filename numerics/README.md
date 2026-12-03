# Numerical checks

These scripts check the statements of the note over finite ranges and reproduce its computations. They are not part
of the formal verification.

| Script | What it does | Output |
|---|---|---|
| `tw_check.py [N1 N3]` | Exact check (Gaussian rationals) of Theorems 4.3 and 4.4, Propositions 2.5 and 3.3 for both quartic characters at primes `p ≡ 1 (mod 4)` below `N1` (default 3000), and of Propositions 5.1, 5.2 and Theorem 5.3 at primes `p ≡ 3 (mod 4)` in `[7, N3)` (default 6000). | `tw_check_out.txt` |
| `certT.py` | Theorem 5.5: the six determinant certificates on the classes 7 and 43 mod 120. Needs `./hcl`. | `certT_out.txt` |
| `hcl.c` | Class number of a negative discriminant by counting reduced forms. `gcc -O2 -o hcl hcl.c` | |
| `tt.c` | `p`, `Re T(p)`, `Im T(p)`, `h(-p)` for the primes `p ≡ 3 (mod 4)`, `7 ≤ p < N`. `gcc -O2 -o tt tt.c && ./tt 300000 > tt_300000.txt` (about 15 seconds) | `tt_300000.txt` (not committed) |
| `mod8.py` | Observation 5.6 and the congruence of Theorem 5.3 on the output of `tt`. | `mod8_out.txt` |
