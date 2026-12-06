module

public import Mathlib

@[expose] public section

/-!
# The Legendre twist of the level-two band sum (statements)

This file is the statement surface for Lean's comparator. It restates the definitions of `TwistLevelTwo/Defs.lean` and
states each result with `sorry`; `TwistLevelTwo/Solution.lean` proves every statement with the same name and type, using the
development in `TwistLevelTwo/`. `BandIndex` supplies the Legendre symbol `leg p n`, the quarter and half sums
`qsum p ψ` and `hsum p ψ` of a character; `AlternatingQuadratic` supplies `hB p = -(1/p) ∑_{a<p} a (a/p)`, the
Bernoulli form of the class number `h(-p)`. These definitions are restated below. A *quartic character* is a `ψ : MulChar (ZMod p) ℂ` with `ψ(a)² = (a/p)`
for all `a`.
-/

open Finset

/-!
## Definitions of the dependencies BandIndex and AlternatingQuadratic

Restated verbatim from `BandIndex/Defs.lean` (commit b6e202c) and `AlternatingQuadratic/Defs.lean` (commit b982337), so
that this file imports only Mathlib; Comparator compares them with the dependencies' own definitions through the
theorems listed in comparator.json whose statements use them. AlternatingQuadratic's definitions come after
TwistLevelTwo's own, just before the statements: `BandIndex/Defs.lean` and `TwistLevelTwo/Defs.lean` do not see its
instance `neZero_of_fact_prime`, and the files that prove the statements do.
-/

namespace BandIndex

section prime

variable (p : ℕ) [Fact p.Prime]

/-- The Legendre symbol `(n/p)` as an integer. -/
def leg (n : ℕ) : ℤ := quadraticChar (ZMod p) (n : ZMod p)

/-- The quarter sum of a character: `∑_{n=1}^{⌊(p-1)/4⌋} ψ(n)`. -/
def qsum {R : Type*} [CommRing R] (ψ : MulChar (ZMod p) R) : R := ∑ n ∈ Icc 1 ((p - 1) / 4), ψ n

/-- The half sum of a character: `∑_{n=1}^{(p-1)/2} ψ(n)`. -/
def hsum {R : Type*} [CommRing R] (ψ : MulChar (ZMod p) R) : R := ∑ n ∈ Icc 1 ((p - 1) / 2), ψ n

end prime

end BandIndex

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

namespace AlternatingQuadratic

/-- `NeZero p` from `Fact p.Prime`, named so that every definition summing over `ZMod p` uses this one constant
(see the Palomar template notes, rule 4). -/
instance neZero_of_fact_prime (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩

/-- `S(p) = ∑_{z ∈ ZMod p} χ(z) z`, i.e. `∑_{0 ≤ a < p} a (a/p)`. -/
noncomputable def S (p : ℕ) [Fact p.Prime] : ℤ := ∑ z : ZMod p, quadraticChar (ZMod p) z * (z.val : ℤ)

/-- The Bernoulli form of the class number: `hB(p) = -(1/p) ∑_{a<p} a (a/p)`. -/
noncomputable def hB (p : ℕ) [Fact p.Prime] : ℤ := -(S p / p)

end AlternatingQuadratic

namespace TwistLevelTwo

variable {p : ℕ} [hp : Fact p.Prime]

/-! ## Characters -/

section char

variable {R : Type*} [CommRing R] (ψ : MulChar (ZMod p) R)

/-- `∑_{t=1}^{(p-1)/2} (-1)^t ψ(t) = 2 ψ(2) S_ψ(1/4) - S_ψ(1/2)`. -/
theorem alt_half : ∑ t ∈ Icc 1 ((p - 1) / 2), (-1) ^ t * ψ t = 2 * (ψ 2 * BandIndex.qsum p ψ) - BandIndex.hsum p ψ := by
  sorry

/-- **The half sum of an odd character**, with `p` cleared: `p ψ(2) S_ψ(1/2) = (1 - 2ψ(2)) ∑_{a=1}^{p-1} a ψ(a)`. -/
theorem half_sum_odd (hp2 : p ≠ 2) (hodd : ψ (-1) = -1) :
    (p : R) * (ψ 2 * BandIndex.hsum p ψ) = (1 - 2 * ψ 2) * ∑ a ∈ Icc 1 (p - 1), (a : R) * ψ a := by
  sorry

end char

/-- For a character with values in `ℂ`, `ψ⁻¹(a) = conj ψ(a)`. -/
theorem inv_apply_eq_conj (ψ : MulChar (ZMod p) ℂ) (a : ZMod p) : ψ⁻¹ a = (starRingEnd ℂ) (ψ a) := by
  sorry

/-- For an odd character with values in `ℂ`: `S_ψ(1/2) = (conj ψ(2) - 2) B_{1,ψ}`. -/
theorem hsum_eq_bern (hp2 : p ≠ 2) (ψ : MulChar (ZMod p) ℂ) (hodd : ψ (-1) = -1) :
    BandIndex.hsum p ψ = ((starRingEnd ℂ) (ψ 2) - 2) * bern p ψ := by
  sorry

/-- The fibre count over `ℂ`: `∑_{n=1}^{p-1} F(n² mod p) = ∑_{a=1}^{p-1} ((a/p) + 1) F(a)`. -/
theorem fibre_sum_C (hp2 : p ≠ 2) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 (p - 1), F (n ^ 2 % p) = ∑ a ∈ Icc 1 (p - 1), ((BandIndex.leg p a : ℂ) + 1) * F a := by
  sorry

/-! ## Quartic characters -/

/-- Existence of a quartic character for `p ≡ 1 (mod 4)`. -/
theorem exists_quartic (h1 : p % 4 = 1) :
    ∃ ψ : MulChar (ZMod p) ℂ, ∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ) := by
  sorry

/-- For `p ≡ 5 (mod 8)` the quartic character can be taken with `ψ(2) = i`. -/
theorem exists_quartic_two (h5 : p % 8 = 5) :
    ∃ ψ : MulChar (ZMod p) ℂ, (∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) ∧ ψ 2 = I := by
  sorry

/-- A quartic character satisfies `(a/p) ψ(a) = ψ⁻¹(a)`. -/
theorem chi_mul_quartic {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ))
    (a : ZMod p) : ((quadraticChar (ZMod p) a : ℤ) : ℂ) * ψ a = ψ⁻¹ a := by
  sorry

/-- `ψ(-1) = 1` if `p ≡ 1 (mod 8)` and `ψ(-1) = -1` if `p ≡ 5 (mod 8)`. -/
theorem quartic_neg_one (h1 : p % 4 = 1) {ψ : MulChar (ZMod p) ℂ}
    (hψ : ∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    ψ (-1) = if p % 8 = 1 then 1 else -1 := by
  sorry

/-! ## `p ≡ 1 (mod 4)` -/

/-- The quartic form: `2 tw(p) = (1 + i) ∑_{a=1}^{p-1} ((a/p) + 1) ψ(a) i^{3a}`. -/
theorem two_tw_one (h1 : p % 4 = 1) {ψ : MulChar (ZMod p) ℂ}
    (hψ : ∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    2 * tw p = (1 + I) * ∑ a ∈ Icc 1 (p - 1), ((BandIndex.leg p a : ℂ) + 1) * (ψ a * I ^ (3 * a)) := by
  sorry

/-- The quartic form over the residues: `tw(p) = (1 + i) ∑_{r ∈ QR} ψ(r) i^{3r}`. -/
theorem tw_one_QR (h1 : p % 4 = 1) {ψ : MulChar (ZMod p) ℂ}
    (hψ : ∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    tw p = (1 + I) * ∑ r ∈ QR p, ψ r * I ^ (3 * r) := by
  sorry

/-- `p ≡ 1 (mod 8)`: `tw(p) = 2 (S_ψ(1/4) + S_{ψ⁻¹}(1/4)) = 4 Re S_ψ(1/4)`. -/
theorem tw_one_eight (h8 : p % 8 = 1) {ψ : MulChar (ZMod p) ℂ}
    (hψ : ∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    tw p = 2 * (BandIndex.qsum p ψ + BandIndex.qsum p ψ⁻¹) ∧ tw p = 4 * ((BandIndex.qsum p ψ).re : ℂ) := by
  sorry

/-- `p ≡ 1 (mod 8)`: `B_{1,ψχ₋₄} = -2 S_ψ(1/4)` and `tw(p) = -2 Re B_{1,ψχ₋₄}`. -/
theorem bern4_one_eight (h8 : p % 8 = 1) {ψ : MulChar (ZMod p) ℂ}
    (hψ : ∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    bern4 p ψ = -2 * BandIndex.qsum p ψ ∧ tw p = -2 * ((bern4 p ψ).re : ℂ) := by
  sorry

/-- `p ≡ 5 (mod 8)`: `tw(p) = -i (S_ψ(1/2) + S_{ψ⁻¹}(1/2)) = -2i Re[(conj ψ(2) - 2) B_{1,ψ}]`. -/
theorem tw_five_eight (h5 : p % 8 = 5) {ψ : MulChar (ZMod p) ℂ}
    (hψ : ∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ)) :
    tw p = -I * (BandIndex.hsum p ψ + BandIndex.hsum p ψ⁻¹) ∧
    tw p = -2 * I * ((((starRingEnd ℂ) (ψ 2) - 2) * bern p ψ).re : ℂ) := by
  sorry

/-- `p ≡ 5 (mod 8)`, `ψ(2) = i`, `B_{1,ψ} = k + it`: `tw(p) = 2i(2k - t)`. -/
theorem tw_five_eight_closed (h5 : p % 8 = 5) {ψ : MulChar (ZMod p) ℂ}
    (hψ : ∀ a, ψ a ^ 2 = ((quadraticChar (ZMod p) a : ℤ) : ℂ))
    (h2 : ψ 2 = I) : tw p = 2 * I * (2 * ((bern p ψ).re : ℂ) - (bern p ψ).im) := by
  sorry

/-! ## `p ≡ 3 (mod 4)` -/

/-- The first form: `tw(p) = (1 + i) ∑_{s ∈ QR} (-1)^s i^{⟨s²⟩}`. -/
theorem tw_three_first (h3 : p % 4 = 3) :
    tw p = (1 + I) * ∑ s ∈ QR p, (-1) ^ s * I ^ (s ^ 2 % p) := by
  sorry

/-- `6 ∑_{n ∈ QR} ⌊n²/p⌋ = (p - 1)(p - 2) - 3 (p - 1) hB(p)`. -/
theorem six_sum_QR_b (hp3 : 3 < p) (h3 : p % 4 = 3) :
    6 * ∑ n ∈ QR p, ((n ^ 2 / p : ℕ) : ℤ) = (p - 1) * (p - 2) - 3 * (p - 1) * AlternatingQuadratic.hB p := by
  sorry

/-- `hB(p)` is odd for `p ≡ 3 (mod 4)`, `p > 3`. -/
theorem hB_odd (hp3 : 3 < p) (h3 : p % 4 = 3) : Odd (AlternatingQuadratic.hB p) := by
  sorry

/-- `tw(p) = twRe(p) + i twIm(p)`. -/
theorem tw_eq_re_im : tw p = (twRe p : ℂ) + I * (twIm p : ℂ) := by
  sorry

/-- The congruence: `Re tw(p) ≡ (2 - (2/p)) hB(p)` and `Im tw(p) ≡ -1 (mod 4)`. -/
theorem tw_three_congr (hp3 : 3 < p) (h3 : p % 4 = 3) :
    twRe p ≡ (2 - quadraticChar (ZMod p) 2) * AlternatingQuadratic.hB p [ZMOD 4] ∧ twIm p ≡ -1 [ZMOD 4] := by
  sorry

end TwistLevelTwo
