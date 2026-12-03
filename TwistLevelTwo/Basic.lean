module

public import TwistLevelTwo.Defs
public import BandIndex

public section

/-! # Powers of `i`, the fibre count over `ℂ`, and the half sum of a character -/

open Finset Complex

namespace TwistLevelTwo

/-! ## Powers of `i` -/

lemma I_pow_four : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num

lemma I_pow_mod (k : ℕ) : I ^ k = I ^ (k % 4) := by
  conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]

lemma I_pow_congr {a c : ℕ} (h : (a : ZMod 4) = (c : ZMod 4)) : I ^ a = I ^ c := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rw [I_pow_mod a, I_pow_mod c, h]

lemma I_pow_six_mul (t : ℕ) : I ^ (6 * t) = (-1) ^ t := by
  rw [pow_mul, show I ^ 6 = -1 by
    rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, I_pow_four, I_sq]; ring]

/-- `i^{3a} i^a = 1`. -/
lemma I_pow_three_mul (a : ℕ) : I ^ (3 * a) * I ^ a = 1 := by
  rw [← pow_add, show 3 * a + a = 4 * a by ring, pow_mul, I_pow_four, one_pow]

/-! ## The band index modulo four, as a power of `i` -/

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- For `p ≡ 1 (mod 4)`: `i^{b(n)} = i^{n mod 2} i^{3 ⟨n²⟩}`. -/
lemma I_pow_b_one (h1 : p % 4 = 1) (n : ℕ) : I ^ (n ^ 2 / p) = I ^ (n % 2) * I ^ (3 * (n ^ 2 % p)) := by
  have hc := BandIndex.collapse (show p % 2 = 1 by omega) n
  have hp4 : (p : ZMod 4) = 1 := by rw [← ZMod.natCast_mod, h1]; rfl
  have key : ((n ^ 2 / p + n ^ 2 % p : ℕ) : ZMod 4) = ((n % 2 : ℕ) : ZMod 4) := by
    push_cast; rw [hc, hp4, ← BandIndex.sq_zmod_four]; ring
  have e := I_pow_congr key
  rw [pow_add] at e
  have h3 := I_pow_three_mul (n ^ 2 % p)
  calc I ^ (n ^ 2 / p) = I ^ (n ^ 2 / p) * (I ^ (3 * (n ^ 2 % p)) * I ^ (n ^ 2 % p)) := by rw [h3, mul_one]
    _ = (I ^ (n ^ 2 / p) * I ^ (n ^ 2 % p)) * I ^ (3 * (n ^ 2 % p)) := by ring
    _ = _ := by rw [e]

omit hp in
/-- For `p ≡ 3 (mod 4)`: `i^{b(n)} i^{n mod 2} = i^{⟨n²⟩}`. -/
lemma I_pow_b_three (h3 : p % 4 = 3) (n : ℕ) : I ^ (n ^ 2 / p) * I ^ (n % 2) = I ^ (n ^ 2 % p) := by
  have hc := BandIndex.collapse (show p % 2 = 1 by omega) n
  have hp4 : (p : ZMod 4) = -1 := by rw [← ZMod.natCast_mod, h3]; rfl
  have key : ((n ^ 2 / p + n % 2 : ℕ) : ZMod 4) = ((n ^ 2 % p : ℕ) : ZMod 4) := by
    push_cast; rw [hc, hp4, ← BandIndex.sq_zmod_four]; ring
  rw [← pow_add]; exact I_pow_congr key

/-! ## The fibre count over `ℂ` -/

lemma mem_range_sq {n : ℕ} (hn : n ∈ Icc 1 (p - 1)) : n ^ 2 % p ∈ Icc 1 (p - 1) := by
  simp only [mem_Icc] at hn ⊢
  have hlt := Nat.mod_lt (n ^ 2) hp.out.pos
  refine ⟨Nat.pos_of_ne_zero fun h0 => ?_, by omega⟩
  have : p ∣ n ^ 2 := Nat.dvd_of_mod_eq_zero h0
  have := Nat.le_of_dvd (by omega) (hp.out.dvd_of_dvd_pow this)
  omega

/-- The number of `n ∈ [1, p-1]` with `n² ≡ a` is `(a/p) + 1`. -/
lemma card_sq_eq (hp2 : p ≠ 2) {a : ℕ} (ha : a ∈ Icc 1 (p - 1)) :
    ∑ n ∈ Icc 1 (p - 1), (if n ^ 2 % p = a then (1 : ℤ) else 0) = BandIndex.leg p a + 1 := by
  have h := BandIndex.fibre_sum hp2 (fun r => if r = a then 1 else 0)
  rw [h]
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' (Icc 1 (p - 1)) a, ite_eq_left ha]

/-- **The fibre count over `ℂ`.** `∑_{n=1}^{p-1} F(n² mod p) = ∑_{a=1}^{p-1} ((a/p) + 1) F(a)`. -/
theorem fibre_sum_C (hp2 : p ≠ 2) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 (p - 1), F (n ^ 2 % p) = ∑ a ∈ Icc 1 (p - 1), ((BandIndex.leg p a : ℂ) + 1) * F a := by
  have h1 : ∀ n ∈ Icc 1 (p - 1), F (n ^ 2 % p) =
      ∑ a ∈ Icc 1 (p - 1), (if n ^ 2 % p = a then F a else 0) := by
    intro n hn; rw [sum_ite_eq (Icc 1 (p - 1)) (n ^ 2 % p), ite_eq_left (mem_range_sq hn)]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun a ha => ?_
  have hc := card_sq_eq hp2 ha
  have hc' : ((BandIndex.leg p a + 1 : ℤ) : ℂ) =
      ∑ n ∈ Icc 1 (p - 1), (if n ^ 2 % p = a then (1 : ℂ) else 0) := by
    rw [← hc]; push_cast; rfl
  push_cast at hc'
  rw [hc', sum_mul]
  exact sum_congr rfl fun n _ => by split_ifs <;> simp

/-! ## The alternating half sum and the half sum of an odd character -/

section char

variable {R : Type*} [CommRing R] (ψ : MulChar (ZMod p) R)

/-- `∑_{t=1}^{(p-1)/2} (-1)^t ψ(t) = 2 ψ(2) S_ψ(1/4) - S_ψ(1/2)`. -/
theorem alt_half : ∑ t ∈ Icc 1 ((p - 1) / 2), (-1) ^ t * ψ t = 2 * (ψ 2 * BandIndex.qsum p ψ) - BandIndex.hsum p ψ := by
  have hterm : ∀ t ∈ Icc 1 ((p - 1) / 2), (-1 : R) ^ t * ψ t = 2 * (if t % 2 = 0 then ψ t else 0) - ψ t := by
    intro t _
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [ite_eq_left h, (Nat.even_iff.2 h).neg_one_pow]; ring
    · rw [ite_eq_right (by omega), (Nat.odd_iff.2 h).neg_one_pow]; ring
  have he : ∑ s ∈ Icc 1 ((p - 1) / 4), ψ ((2 * s : ℕ) : ZMod p) = ψ 2 * BandIndex.qsum p ψ := by
    unfold BandIndex.qsum; rw [mul_sum]
    exact sum_congr rfl fun s _ => BandIndex.char_two_mul ψ s
  rw [sum_congr rfl hterm, sum_sub_distrib, ← mul_sum,
    BandIndex.sum_even_part ((p - 1) / 2) (fun t => ψ (t : ZMod p)), BandIndex.half_div_two, he]
  rfl

/-- **The half sum of an odd character.** `ψ(2) S_ψ(1/2) = (1 - 2ψ(2)) ∑_{a=1}^{p-1} a ψ(a) / p`, stated
with `p` cleared: `p ψ(2) S_ψ(1/2) = (1 - 2ψ(2)) ∑_{a=1}^{p-1} a ψ(a)`. -/
theorem half_sum_odd (hp2 : p ≠ 2) (hodd : ψ (-1) = -1) :
    (p : R) * (ψ 2 * BandIndex.hsum p ψ) = (1 - 2 * ψ 2) * ∑ a ∈ Icc 1 (p - 1), (a : R) * ψ a := by
  have hpo := BandIndex.prime_odd hp2
  set K := (p - 1) / 2
  set Tt : R := ∑ t ∈ Icc 1 K, (t : R) * ψ t
  set S : R := ∑ a ∈ Icc 1 (p - 1), (a : R) * ψ a
  have hA : S = 2 * Tt - p * BandIndex.hsum p ψ := by
    simp only [S]
    rw [BandIndex.split_refl hpo]
    have : ∀ t ∈ Icc 1 K, ((t : ℕ) : R) * ψ t + ((p - t : ℕ) : R) * ψ ((p - t : ℕ) : ZMod p) =
        2 * ((t : R) * ψ t) - p * ψ t := by
      intro t ht; simp only [mem_Icc] at ht
      rw [BandIndex.char_sub ψ t (by omega), hodd, Nat.cast_sub (by omega)]; ring
    rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, ← mul_sum]; rfl
  have hB : S = ψ 2 * (4 * Tt - p * BandIndex.hsum p ψ) := by
    simp only [S]
    rw [BandIndex.split_parity hpo]
    have : ∀ t ∈ Icc 1 K, ((2 * t : ℕ) : R) * ψ ((2 * t : ℕ) : ZMod p) +
        ((p - 2 * t : ℕ) : R) * ψ ((p - 2 * t : ℕ) : ZMod p) = ψ 2 * (4 * ((t : R) * ψ t) - p * ψ t) := by
      intro t ht; simp only [mem_Icc] at ht
      rw [BandIndex.char_two_mul, BandIndex.char_sub_two_mul ψ t (by omega), hodd, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [sum_congr rfl this, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum]; rfl
  linear_combination (-1 : R) * hB + 2 * ψ 2 * hA

end char

/-! ## Characters with values in `ℂ` -/

/-- For a character of finite order with values in `ℂ`, `ψ⁻¹(a) = conj ψ(a)`. -/
theorem inv_apply_eq_conj (ψ : MulChar (ZMod p) ℂ) (a : ZMod p) : ψ⁻¹ a = (starRingEnd ℂ) (ψ a) := by
  by_cases ha : a = 0
  · rw [ha, MulChar.inv_apply', inv_zero, MulChar.map_zero, map_zero]
  · have hpow : ψ a ^ (p - 1) = 1 := by
      rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, MulChar.map_one]
    have hn : ‖ψ a‖ = 1 := by
      have h := congrArg norm hpow
      rw [norm_pow, norm_one] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := hp.out.two_le; omega)).1 h
    have hne : ψ a ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
    have hinv : ψ a⁻¹ = (ψ a)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, inv_mul_cancel₀ ha, MulChar.map_one]
    rw [MulChar.inv_apply', hinv, inv_def, normSq_eq_norm_sq, hn]; simp
  
/-- For an odd character with values in `ℂ`: `S_ψ(1/2) = (conj ψ(2) - 2) B_{1,ψ}`. -/
theorem hsum_eq_bern (hp2 : p ≠ 2) (ψ : MulChar (ZMod p) ℂ) (hodd : ψ (-1) = -1) :
    BandIndex.hsum p ψ = ((starRingEnd ℂ) (ψ 2) - 2) * bern p ψ := by
  have h := half_sum_odd ψ hp2 hodd
  have hc : (starRingEnd ℂ) (ψ 2) * ψ 2 = 1 := by
    rw [← inv_apply_eq_conj, MulChar.inv_apply', ← map_mul, inv_mul_cancel₀ (by
      intro h2
      have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
      rw [ZMod.natCast_eq_zero_iff] at this
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)), MulChar.map_one]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  unfold bern
  field_simp
  linear_combination (starRingEnd ℂ) (ψ 2) * h - (p : ℂ) * BandIndex.hsum p ψ * hc
    - 2 * (∑ a ∈ Icc 1 (p - 1), (a : ℂ) * ψ a) * hc

end TwistLevelTwo
