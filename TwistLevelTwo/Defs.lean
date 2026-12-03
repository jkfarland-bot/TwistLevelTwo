module

public import Mathlib
public import BandIndex.Defs

@[expose] public section

/-!
# Definitions

For an odd prime `p` and `n ≥ 1` let `b(n) = ⌊n²/p⌋` be the band index of `n`.

* `tw p = ∑_{n=1}^{p-1} (n/p) i^{b(n)}`, the Legendre twist of the level-two band sum.
* `bern p ψ = (1/p) ∑_{a=1}^{p-1} a ψ(a)`, the first Bernoulli number `B_{1,ψ}` of a character `ψ` of `ZMod p`.
* `bern4 p ψ = (1/4p) ∑_{n=1}^{4p} n ψ(n) χ₋₄(n)`, the first Bernoulli number of the product of `ψ` with the
  character `χ₋₄` modulo `4` (`ZMod.χ₄` in Mathlib), computed over the period `4p`.
* `QR p` is the set of quadratic residues in `[1, p - 1]`.
* `cs k` and `sn k` are the real and imaginary parts of `i^k`; `twRe p` and `twIm p` are the integer coordinates
  of `tw p`.
-/

open Finset Complex

namespace TwistLevelTwo

/-- The Legendre twist of the level-two band sum: `∑_{n=1}^{p-1} (n/p) i^{⌊n²/p⌋}`. -/
noncomputable def tw (p : ℕ) [Fact p.Prime] : ℂ :=
  ∑ n ∈ Icc 1 (p - 1), (BandIndex.leg p n : ℂ) * I ^ (n ^ 2 / p)

/-- `B_{1,ψ} = (1/p) ∑_{a=1}^{p-1} a ψ(a)`. -/
noncomputable def bern (p : ℕ) (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  (1 / (p : ℂ)) * ∑ a ∈ Icc 1 (p - 1), (a : ℂ) * ψ a

/-- `B_{1,ψχ₋₄} = (1/4p) ∑_{n=1}^{4p} n ψ(n) χ₋₄(n)`. -/
noncomputable def bern4 (p : ℕ) (ψ : MulChar (ZMod p) ℂ) : ℂ :=
  (1 / (4 * p : ℂ)) * ∑ n ∈ Icc 1 (4 * p), (n : ℂ) * ψ n * (ZMod.χ₄ (n : ZMod 4) : ℂ)

/-- The quadratic residues in `[1, p - 1]`. -/
def QR (p : ℕ) [Fact p.Prime] : Finset ℕ := (Icc 1 (p - 1)).filter fun a => BandIndex.leg p a = 1

/-- The real part of `i^k`. -/
def cs (k : ℕ) : ℤ := if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0

/-- The imaginary part of `i^k`. -/
def sn (k : ℕ) : ℤ := if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0

/-- The real coordinate `∑_{n=1}^{p-1} (n/p) Re i^{b(n)}` of the twist. -/
def twRe (p : ℕ) [Fact p.Prime] : ℤ := ∑ n ∈ Icc 1 (p - 1), BandIndex.leg p n * cs (n ^ 2 / p)

/-- The imaginary coordinate `∑_{n=1}^{p-1} (n/p) Im i^{b(n)}` of the twist. -/
def twIm (p : ℕ) [Fact p.Prime] : ℤ := ∑ n ∈ Icc 1 (p - 1), BandIndex.leg p n * sn (n ^ 2 / p)

end TwistLevelTwo
