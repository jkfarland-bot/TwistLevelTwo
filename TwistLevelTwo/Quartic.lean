module

public import TwistLevelTwo.Basic

public section

/-! # Quartic characters

For `p ≡ 1 (mod 4)` a *quartic character* is a `ψ : MulChar (ZMod p) ℂ` with `ψ(a)² = (a/p)` for all `a`. We
show that one exists, that for `p ≡ 5 (mod 8)` it can be taken with `ψ(2) = i`, and that `ψ(-1) = 1` or `-1`
according as `p ≡ 1` or `5 (mod 8)`.
-/

open Finset Complex

namespace TwistLevelTwo

variable {p : ℕ} [hp : Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

lemma card_zmod_div_two_ne : ringChar (ZMod p) ≠ 2 ↔ p ≠ 2 := by rw [ZMod.ringChar_zmod_n]

/-- A generator of `(ZMod p)ˣ` is a nonresidue. -/
lemma chi_generator (hp2 : p ≠ 2) {g : (ZMod p)ˣ} (hg : ∀ x, x ∈ Subgroup.zpowers g) : χ (g : ZMod p) = -1 := by
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hp.out]
  have h2 := hp.out.two_le
  have hpo := BandIndex.prime_odd hp2
  have hne : g ^ (p / 2) ≠ 1 := pow_ne_one_of_lt_orderOf (by omega) (by omega)
  have he := quadraticChar_eq_pow_of_char_ne_two' (BandIndex.ringChar_ne hp2) (g : ZMod p)
  rw [ZMod.card] at he
  rcases quadraticChar_dichotomy (Units.ne_zero g) with h | h
  · exfalso; apply hne
    rw [h, Int.cast_one] at he
    exact Units.val_eq_one.1 (by rw [Units.val_pow_eq_pow_val, ← he])
  · exact h

/-- **Existence of a quartic character** for `p ≡ 1 (mod 4)`. -/
theorem exists_quartic (h1 : p % 4 = 1) : ∃ ψ : MulChar (ZMod p) ℂ, ∀ a, ψ a ^ 2 = (χ a : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  have hdvd : 4 ∣ Fintype.card (ZMod p) - 1 := by rw [ZMod.card]; omega
  obtain ⟨ψ, hψ⟩ := MulChar.exists_mulChar_orderOf (ZMod p) hdvd Complex.isPrimitiveRoot_I
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  set χC : MulChar (ZMod p) ℂ := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have h4 : ψ ^ 4 = 1 := by rw [← hψ]; exact pow_orderOf_eq_one ψ
  have h2ne : ψ ^ 2 ≠ 1 := by
    intro h
    have := orderOf_dvd_of_pow_eq_one h
    rw [hψ] at this; norm_num at this
  have hz : ψ (g : ZMod p) ^ 2 = -1 := by
    set z := ψ (g : ZMod p) ^ 2
    have hz2 : z * z = 1 := by
      have := congrArg (fun φ : MulChar (ZMod p) ℂ => φ (g : ZMod p)) h4
      simp only [MulChar.pow_apply' _ (by norm_num : (4 : ℕ) ≠ 0), MulChar.one_apply (Units.isUnit g)] at this
      rw [← this]; ring
    have hz1 : z ≠ 1 := by
      intro h; apply h2ne
      rw [MulChar.eq_iff hg, MulChar.pow_apply' _ (by norm_num), MulChar.one_apply (Units.isUnit g)]; exact h
    have : (z - 1) * (z + 1) = 0 := by linear_combination hz2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (by linear_combination h) hz1
    · linear_combination h
  have heq : ψ ^ 2 = χC := by
    rw [MulChar.eq_iff hg, MulChar.pow_apply' _ (by norm_num), hz]
    simp only [χC, MulChar.ringHomComp_apply, chi_generator hp2 hg]; norm_num
  refine ⟨ψ, fun a => ?_⟩
  have := congrArg (fun φ : MulChar (ZMod p) ℂ => φ a) heq
  simpa [χC, MulChar.pow_apply' _ (by norm_num : (2 : ℕ) ≠ 0)] using this

/-- A quartic character satisfies `(a/p) ψ(a) = ψ⁻¹(a)`. -/
theorem chi_mul_quartic {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) (a : ZMod p) :
    (χ a : ℂ) * ψ a = ψ⁻¹ a := by
  by_cases ha : a = 0
  · rw [ha, MulChar.inv_apply', inv_zero]; simp only [MulChar.map_zero, mul_zero]
  have h4 : ψ a ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hψ, ← Int.cast_pow, quadraticChar_sq_one ha, Int.cast_one]
  have hinv : ψ⁻¹ a * ψ a = 1 := by
    rw [MulChar.inv_apply', ← map_mul, inv_mul_cancel₀ ha, MulChar.map_one]
  rw [← hψ]
  linear_combination (ψ⁻¹ a) * h4 - ψ a ^ 3 * hinv

/-- A quartic character and its inverse are nontrivial. -/
lemma quartic_ne_one (hp2 : p ≠ 2) {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) :
    ψ ≠ 1 ∧ ψ⁻¹ ≠ 1 := by
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (BandIndex.ringChar_ne hp2)
  have ha0 : a ≠ 0 := by intro h; rw [h, MulChar.map_zero] at ha; norm_num at ha
  have hu : IsUnit a := isUnit_iff_ne_zero.2 ha0
  have key : ψ a ≠ 1 := by
    intro h; have := hψ a; rw [h, ha] at this; norm_num at this
  refine ⟨fun h => key (by rw [h, MulChar.one_apply hu]), fun h => key ?_⟩
  have h' : ψ⁻¹ a = 1 := by rw [h, MulChar.one_apply hu]
  rw [inv_apply_eq_conj] at h'
  rw [← (starRingEnd ℂ).injective.eq_iff, h', map_one]

/-- **`ψ(-1)`.** For a quartic character, `ψ(-1) = 1` if `p ≡ 1 (mod 8)` and `ψ(-1) = -1` if `p ≡ 5 (mod 8)`. -/
theorem quartic_neg_one (h1 : p % 4 = 1) {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) :
    ψ (-1) = if p % 8 = 1 then 1 else -1 := by
  have hp2 : p ≠ 2 := by omega
  have : Fact (2 < p) := ⟨by have := hp.out.two_le; omega⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr; exact one_ne_zero (neg_eq_zero.1 hr)
  have hval : ψ (-1) = (χ r : ℂ) := by rw [hr, map_mul, ← sq, hψ]
  have he := quadraticChar_eq_pow_of_char_ne_two' (BandIndex.ringChar_ne hp2) r
  rw [ZMod.card, show p / 2 = 2 * (p / 4) by omega, pow_mul, sq, ← hr] at he
  rw [hval]
  have hne : (1 : ZMod p) ≠ -1 := (ZMod.neg_one_ne_one).symm
  split_ifs with h8
  · rw [show p / 4 = 2 * (p / 8) by omega, pow_mul, neg_one_sq, one_pow] at he
    rcases quadraticChar_dichotomy hr0 with h | h
    · rw [h]; norm_num
    · rw [h] at he; push_cast at he; exact absurd he.symm hne
  · rw [show p / 4 = 2 * (p / 8) + 1 by omega, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at he
    rcases quadraticChar_dichotomy hr0 with h | h
    · rw [h] at he; push_cast at he; exact absurd he hne
    · rw [h]; norm_num

/-- `ψ(4) = (2/p)`. -/
lemma quartic_four {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) : ψ 2 * ψ 2 = (χ 2 : ℂ) := by
  rw [← sq, hψ]

/-- **The normalized quartic character** for `p ≡ 5 (mod 8)`: one with `ψ(2) = i`. -/
theorem exists_quartic_two (h5 : p % 8 = 5) :
    ∃ ψ : MulChar (ZMod p) ℂ, (∀ a, ψ a ^ 2 = (χ a : ℂ)) ∧ ψ 2 = I := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨ψ, hψ⟩ := exists_quartic (p := p) (by omega)
  have h2 : ψ 2 ^ 2 = -1 := by
    rw [hψ]
    have := BandIndex.chi_two_val (p := p) hp2
    rw [this, ite_eq_right (by omega)]; norm_num
  have : (ψ 2 - I) * (ψ 2 + I) = 0 := by linear_combination h2 - I_sq
  rcases mul_eq_zero.1 this with h | h
  · exact ⟨ψ, hψ, by linear_combination h⟩
  · refine ⟨ψ⁻¹, fun a => ?_, ?_⟩
    · rw [inv_apply_eq_conj, ← map_pow, hψ, map_intCast]
    · rw [inv_apply_eq_conj, show ψ 2 = -I by linear_combination h, map_neg, conj_I, neg_neg]

end TwistLevelTwo
