# TwistLevelTwo

Lean 4 / Mathlib formalization accompanying J. S. Farland, *The Legendre twist of the level-two band sum: an L-value
exactly when a quartic character exists* (preprint, Zenodo, 2026,
[doi:10.5281/zenodo.24804413](https://doi.org/10.5281/zenodo.24804413)).

Software DOI (all versions): [10.5281/zenodo.24802733](https://doi.org/10.5281/zenodo.24802733); v1.0.0:
[10.5281/zenodo.24802734](https://doi.org/10.5281/zenodo.24802734).

For an odd prime `p` let `b(n) = ⌊n²/p⌋` (the band index) and `T(p) = ∑_{n=1}^{p-1} (n/p) i^{b(n)}`, the Legendre twist
of the level-two band sum of [BandIndex](https://github.com/jkfarland-bot/BandIndex) (software
[doi:10.5281/zenodo.24795834](https://doi.org/10.5281/zenodo.24795834), preprint
[doi:10.5281/zenodo.24802000](https://doi.org/10.5281/zenodo.24802000)). For a character `ψ` of `ZMod p`,
`S_ψ(1/4)` and `S_ψ(1/2)` are its sums over `[1, ⌊(p-1)/4⌋]` and `[1, (p-1)/2]`, and `B_{1,ψ} = (1/p) ∑_{a<p} a ψ(a)`.
A *quartic character* is a `ψ : MulChar (ZMod p) ℂ` with `ψ(a)² = (a/p)` for all `a`. `hB(p) = -(1/p) ∑_{a<p} a (a/p)` is
the Bernoulli form of the class number from [AlternatingQuadratic](https://github.com/jkfarland-bot/AlternatingQuadratic).

## What is formalized

- `half_sum_odd`, `hsum_eq_bern`: for an odd character, `p ψ(2) S_ψ(1/2) = (1 - 2ψ(2)) ∑_{a<p} a ψ(a)`, and for
  complex values `S_ψ(1/2) = (conj ψ(2) - 2) B_{1,ψ}`. Also `alt_half`, `inv_apply_eq_conj`, and the fibre count over
  `ℂ`, `fibre_sum_C`.
- `exists_quartic`, `exists_quartic_two`, `chi_mul_quartic`, `quartic_neg_one`: a quartic character exists for
  `p ≡ 1 (mod 4)`, can be taken with `ψ(2) = i` for `p ≡ 5 (mod 8)`, satisfies `(a/p) ψ(a) = ψ⁻¹(a)`, and has
  `ψ(-1) = 1` or `-1` according as `p ≡ 1` or `5 (mod 8)`.
- `two_tw_one`, `tw_one_QR`: for `p ≡ 1 (mod 4)` and every quartic character `ψ`,
  `T(p) = (1 + i) ∑_{r ∈ QR} ψ(r) i^{-r}`, with `QR` the quadratic residues in `[1, p-1]`.
- `tw_one_eight`, `bern4_one_eight`: for `p ≡ 1 (mod 8)` and every quartic character `ψ`,
  `T(p) = 4 Re S_ψ(1/4) = -2 Re B_{1,ψχ₋₄}`, with `B_{1,ψχ₋₄} = (1/4p) ∑_{n≤4p} n ψ(n) χ₋₄(n) = -2 S_ψ(1/4)`.
- `tw_five_eight`, `tw_five_eight_closed`: for `p ≡ 5 (mod 8)` and every quartic character `ψ`,
  `T(p) = -2i Re[(conj ψ(2) - 2) B_{1,ψ}]`; and `T(p) = 2i(2k - t)` when moreover `ψ(2) = i` and `B_{1,ψ} = k + it`.
- `tw_three_first`: for `p ≡ 3 (mod 4)`, `T(p) = (1 + i) ∑_{s ∈ QR} (-1)^s i^{⟨s²⟩}`, with `⟨s²⟩` the least
  nonnegative residue of `s²` modulo `p`.
- `six_sum_QR_b`, `hB_odd`: for `p ≡ 3 (mod 4)`, `p > 3`, `6 ∑_{n ∈ QR} b(n) = (p-1)(p-2) - 3(p-1) hB(p)`, and `hB(p)`
  is odd.
- `tw_eq_re_im`, `tw_three_congr`: `T(p) = twRe + i twIm` with the integers `twRe = ∑ (n/p) c(b(n))` and
  `twIm = ∑ (n/p) s(b(n))`, where `c`, `s` are the real and imaginary parts of `i^k`; and for `p ≡ 3 (mod 4)`, `p > 3`,
  `twRe ≡ (2 - (2/p)) hB(p)` and `twIm ≡ -1 (mod 4)`: the conjugate of the untwisted sum modulo 4.

`TwistLevelTwo/Challenge.lean` restates the definitions and the statements; `TwistLevelTwo/Solution.lean` imports the proofs in `TwistLevelTwo/`.
Lean's comparator checks the statements against the proofs, which are replayed in the Lean, nanoda and con-ron kernels
(`scripts/verify-comparator.sh`). No `sorry`, no `native_decide`; standard axioms only.

Not formalized: Dirichlet's class number formula (`hB(p) = h(-p)` for `p ≡ 3 (mod 4)`, `p > 3`), which is quoted; the
identification of `B_{1,ψ}` and `B_{1,ψχ₋₄}` with `L`-values; the Hasse-Davenport explanation of why `p ≡ 3 (mod 4)`
has no `L`-value (a sketch in the note); the determinant certificates against class number formulas; and the
observation modulo 8. The last two are reproduced by the scripts in [`numerics/`](numerics/).

## Build

```
lake exe cache get
lake build
./scripts/verify-comparator.sh   # needs bubblewrap
```

Toolchain `leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`. Depends on BandIndex at commit `b6e202c`, which pins
AlternatingQuadratic at `b982337` (the Lean sources of its v1.0.1).

## AI assistance

The Lean code and the numerical scripts were drafted and repaired by Claude (Anthropic), an AI model, and compiled with
lake; every proof is checked by the Lean kernel and the statements by Lean's comparator. The author, Joseph S. Farland,
chose the questions, directed the work, and is responsible for the contents.

## License

Apache-2.0.
