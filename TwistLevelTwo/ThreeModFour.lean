module

public import TwistLevelTwo.OneModFour

public section

/-! # The twist at `p ≡ 3 (mod 4)` -/

open Finset Complex

namespace TwistLevelTwo

variable {p : ℕ} [hp : Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

lemma leg_sub_three (h3 : p % 4 = 3) {t : ℕ} (ht : t ≤ p) : BandIndex.leg p (p - t) = -BandIndex.leg p t := by
  unfold BandIndex.leg; rw [BandIndex.char_sub χ t ht, BandIndex.chi_neg_one_of_three h3]; ring

omit hp in
/-- For `p ≡ 3 (mod 4)`: `i^{b(n)} = i^{⟨n²⟩} i^{3(n mod 2)}`. -/
lemma I_pow_b_three' (h3 : p % 4 = 3) (n : ℕ) : I ^ (n ^ 2 / p) = I ^ (n ^ 2 % p) * I ^ (3 * (n % 2)) := by
  rw [← I_pow_b_three h3 n, mul_assoc, mul_comm (I ^ (n % 2)), I_pow_three_mul, mul_one]

/-! ## The first form -/

/-- **The first form at `p ≡ 3 (mod 4)`.** `tw(p) = (1 + i) ∑_{s ∈ QR} (-1)^s i^{⟨s²⟩}`. -/
theorem tw_three_first (h3 : p % 4 = 3) :
    tw p = (1 + I) * ∑ s ∈ QR p, (-1) ^ s * I ^ (s ^ 2 % p) := by
  have hp2 : p ≠ 2 := by omega
  have hpo := BandIndex.prime_odd hp2
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  unfold tw QR
  rw [sum_filter, BandIndex.split_refl hpo, BandIndex.split_refl hpo, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_Icc] at ht
  rw [leg_sub_three h3 (by omega), I_pow_b_three' h3, I_pow_b_three' h3, BandIndex.sq_mod_reflect t (by omega)]
  have hneg : ((-1 : ℂ)) ^ (p - t) = -(-1) ^ t := by
    have : ((-1 : ℂ)) ^ (p - t) * (-1) ^ t = -1 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega), (Nat.odd_iff.2 hpo).neg_one_pow]
    have hs : ((-1 : ℂ) ^ t) * (-1) ^ t = 1 := by rw [← mul_pow]; norm_num
    linear_combination this * (-1) ^ t - (-1 : ℂ) ^ (p - t) * hs
  rw [hneg]
  rcases leg_cases (show t ∈ Icc 1 (p - 1) by simp only [mem_Icc]; omega) with hl | hl
  · rw [hl, ite_eq_left rfl, ite_eq_right (by norm_num)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [h, show (p - t) % 2 = 1 by omega, (Nat.even_iff.2 h).neg_one_pow, hI3]; push_cast; ring
    · rw [h, show (p - t) % 2 = 0 by omega, (Nat.odd_iff.2 h).neg_one_pow, hI3]; push_cast; ring
  · rw [hl, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [h, show (p - t) % 2 = 1 by omega, (Nat.even_iff.2 h).neg_one_pow, hI3]; push_cast; ring
    · rw [h, show (p - t) % 2 = 0 by omega, (Nat.odd_iff.2 h).neg_one_pow, hI3]; push_cast; ring

/-! ## The sum of the band index over the residues -/

/-- `∑_{a=1}^{p-1} a = p(p-1)/2`, doubled. -/
lemma two_sum_id : 2 * ∑ a ∈ Icc 1 (p - 1), (a : ℤ) = p * (p - 1) := by
  have hr : range p = insert 0 (Icc 1 (p - 1)) := by
    have := hp.out.pos
    ext a; simp only [mem_range, mem_insert, mem_Icc]; omega
  have h := Finset.sum_range_id_mul_two p
  rw [hr, sum_insert (by simp), zero_add] at h
  have h' : ((∑ a ∈ Icc 1 (p - 1), a : ℕ) : ℤ) * 2 = (p : ℤ) * ((p - 1 : ℕ) : ℤ) := by exact_mod_cast h
  rw [Nat.cast_sub hp.out.one_le] at h'
  push_cast at h'; linarith

/-- `6 ∑_{a=1}^{p-1} a² = (p-1) p (2p-1)`. -/
lemma six_sum_sq : 6 * ∑ a ∈ Icc 1 (p - 1), (a : ℤ) ^ 2 = (p - 1) * p * (2 * p - 1) := by
  have h := AlternatingQuadratic.six_sum_sq (p - 1)
  have h' : (6 : ℤ) * ((∑ n ∈ Icc 1 (p - 1), n ^ 2 : ℕ) : ℤ) =
      ((p - 1 : ℕ) : ℤ) * ((p - 1 + 1 : ℕ) : ℤ) * (2 * ((p - 1 : ℕ) : ℤ) + 1) := by exact_mod_cast h
  rw [Nat.sub_add_cancel hp.out.one_le, Nat.cast_sub hp.out.one_le] at h'
  push_cast at h'; linear_combination h'

/-- `∑ (a/p) a² = p ∑ (a/p) a` for `p ≡ 3 (mod 4)`. -/
lemma sum_leg_sq (h3 : p % 4 = 3) :
    ∑ a ∈ Icc 1 (p - 1), BandIndex.leg p a * (a : ℤ) ^ 2 = p * ∑ a ∈ Icc 1 (p - 1), BandIndex.leg p a * (a : ℤ) := by
  have hp2 : p ≠ 2 := by omega
  have hr := BandIndex.sum_reflect p (fun a => BandIndex.leg p a * (a : ℤ) ^ 2)
  have hc : ∀ a ∈ Icc 1 (p - 1), BandIndex.leg p (p - a) * ((p - a : ℕ) : ℤ) ^ 2 =
      -(BandIndex.leg p a * (a : ℤ) ^ 2) + 2 * p * (BandIndex.leg p a * a) - p ^ 2 * BandIndex.leg p a := by
    intro a ha; simp only [mem_Icc] at ha
    rw [leg_sub_three h3 (by omega), Nat.cast_sub (by omega)]; ring
  rw [sum_congr rfl hc, sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, ← mul_sum,
    BandIndex.sum_leg hp2] at hr
  linarith

/-- `∑ (n/p) ⟨n²⟩ = 0` for `p ≡ 3 (mod 4)`. -/
lemma sum_leg_res (h3 : p % 4 = 3) : ∑ n ∈ Icc 1 (p - 1), BandIndex.leg p n * ((n ^ 2 % p : ℕ) : ℤ) = 0 := by
  have hr := BandIndex.sum_reflect p (fun n => BandIndex.leg p n * ((n ^ 2 % p : ℕ) : ℤ))
  have hc : ∀ n ∈ Icc 1 (p - 1), BandIndex.leg p (p - n) * (((p - n) ^ 2 % p : ℕ) : ℤ) =
      -(BandIndex.leg p n * ((n ^ 2 % p : ℕ) : ℤ)) := by
    intro n hn; simp only [mem_Icc] at hn
    rw [leg_sub_three h3 (by omega), BandIndex.sq_mod_reflect n (by omega)]; ring
  rw [sum_congr rfl hc, sum_neg_distrib] at hr
  linarith

/-- `∑ ⟨n²⟩ = ∑ (a/p) a + ∑ a`. -/
lemma sum_res (hp2 : p ≠ 2) : ∑ n ∈ Icc 1 (p - 1), ((n ^ 2 % p : ℕ) : ℤ) =
    ∑ a ∈ Icc 1 (p - 1), BandIndex.leg p a * (a : ℤ) + ∑ a ∈ Icc 1 (p - 1), (a : ℤ) := by
  rw [BandIndex.fibre_sum hp2 (fun r => (r : ℤ)), ← sum_add_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- The weighted band sum `W(p) = ∑_{n=1}^{p-1} (1 + (n/p)) b(n)`, twice the sum of `b` over the residues. -/
def W (p : ℕ) [Fact p.Prime] : ℤ := ∑ n ∈ Icc 1 (p - 1), (1 + BandIndex.leg p n) * ((n ^ 2 / p : ℕ) : ℤ)

lemma two_sum_QR_b : 2 * ∑ n ∈ QR p, ((n ^ 2 / p : ℕ) : ℤ) = W p := by
  unfold QR W; rw [sum_filter, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rcases leg_cases ha with h | h
  · rw [ite_eq_left h, h]; ring
  · rw [ite_eq_right (by rw [h]; norm_num), h]; ring

/-- `3 W(p) = (p - 1)(p - 2) - 3 (p - 1) hB(p)` for `p ≡ 3 (mod 4)`, `p > 3`. -/
lemma three_W (hp3 : 3 < p) (h3 : p % 4 = 3) :
    3 * W p = (p - 1) * (p - 2) - 3 * (p - 1) * AlternatingQuadratic.hB p := by
  have hp2 : p ≠ 2 := by omega
  set S1 := ∑ a ∈ Icc 1 (p - 1), BandIndex.leg p a * (a : ℤ)
  have hS : S1 = -(p * AlternatingQuadratic.hB p) := by
    rw [← AlternatingQuadratic.S_eq hp3, BandIndex.S_eq_sum]
    exact sum_congr rfl fun a _ => mul_comm _ _
  have hdiv : ∀ n : ℕ, (p : ℤ) * ((n ^ 2 / p : ℕ) : ℤ) = (n : ℤ) ^ 2 - ((n ^ 2 % p : ℕ) : ℤ) := by
    intro n
    have e := Nat.div_add_mod (n ^ 2) p
    have e' : (p : ℤ) * ((n ^ 2 / p : ℕ) : ℤ) + ((n ^ 2 % p : ℕ) : ℤ) = (n : ℤ) ^ 2 := by exact_mod_cast e
    linarith
  have hpW : (p : ℤ) * W p = ∑ n ∈ Icc 1 (p - 1), (n : ℤ) ^ 2 + ∑ n ∈ Icc 1 (p - 1), BandIndex.leg p n * (n : ℤ) ^ 2
      - ∑ n ∈ Icc 1 (p - 1), ((n ^ 2 % p : ℕ) : ℤ)
      - ∑ n ∈ Icc 1 (p - 1), BandIndex.leg p n * ((n ^ 2 % p : ℕ) : ℤ) := by
    unfold W; rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [show (p : ℤ) * ((1 + BandIndex.leg p n) * ((n ^ 2 / p : ℕ) : ℤ)) =
      (1 + BandIndex.leg p n) * ((p : ℤ) * ((n ^ 2 / p : ℕ) : ℤ)) by ring, hdiv]; ring
  rw [sum_leg_sq h3, sum_res hp2, sum_leg_res h3] at hpW
  have h6 := six_sum_sq (p := p)
  have h2 := two_sum_id (p := p)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h2p : (2 * p : ℤ) ≠ 0 := mul_ne_zero two_ne_zero hp0
  refine mul_left_cancel₀ h2p ?_
  linear_combination 6 * hpW + h6 - 3 * h2 + 6 * ((p : ℤ) - 1) * hS

/-- **The band index over the residues.** For `p ≡ 3 (mod 4)`, `p > 3`:
`6 ∑_{n ∈ QR} ⌊n²/p⌋ = (p - 1)(p - 2) - 3 (p - 1) hB(p)`. -/
theorem six_sum_QR_b (hp3 : 3 < p) (h3 : p % 4 = 3) :
    6 * ∑ n ∈ QR p, ((n ^ 2 / p : ℕ) : ℤ) = (p - 1) * (p - 2) - 3 * (p - 1) * AlternatingQuadratic.hB p := by
  rw [show (6 : ℤ) = 3 * 2 by norm_num, mul_assoc, two_sum_QR_b, three_W hp3 h3]

/-! ## Coordinates and the congruence -/

omit hp in
/-- `i^k = Re i^k + i Im i^k`. -/
lemma I_pow_eq (k : ℕ) : I ^ k = (cs k : ℂ) + I * (sn k : ℂ) := by
  rw [I_pow_mod]; unfold cs sn
  have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  interval_cases h : k % 4 <;> simp [hI3]

/-- `tw(p) = twRe(p) + i twIm(p)`. -/
theorem tw_eq_re_im : tw p = (twRe p : ℂ) + I * (twIm p : ℂ) := by
  unfold tw twRe twIm
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun n _ => by rw [I_pow_eq]; ring

omit hp in
lemma sum_cs : ∑ n ∈ Icc 1 (p - 1), cs (n ^ 2 / p) = (BandIndex.m p 0 : ℤ) - BandIndex.m p 2 := by
  unfold BandIndex.m cs
  rw [card_filter, card_filter]; push_cast; rw [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> omega

omit hp in
lemma sum_sn : ∑ n ∈ Icc 1 (p - 1), sn (n ^ 2 / p) = (BandIndex.m p 1 : ℤ) - BandIndex.m p 3 := by
  unfold BandIndex.m sn
  rw [card_filter, card_filter]; push_cast; rw [← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> omega

lemma cs_congr (k : ℕ) {l : ℤ} (hl : l = 1 ∨ l = -1) : (4 : ℤ) ∣ (l - 1) * cs k - (l - 1) * ((k : ℤ) + 1) := by
  rcases hl with rfl | rfl
  · simp
  · unfold cs
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;> simp [h] <;> omega

lemma sn_congr (k : ℕ) {l : ℤ} (hl : l = 1 ∨ l = -1) : (4 : ℤ) ∣ (l + 1) * sn k - (l + 1) * (k : ℤ) := by
  rcases hl with rfl | rfl
  · unfold sn
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;> simp [h] <;> omega
  · simp

/-- `hB(p)` is odd for `p ≡ 3 (mod 4)`, `p > 3`. -/
theorem hB_odd (hp3 : 3 < p) (h3 : p % 4 = 3) : Odd (AlternatingQuadratic.hB p) := by
  set S1 := ∑ a ∈ Icc 1 (p - 1), BandIndex.leg p a * (a : ℤ)
  have hS : S1 = -(p * AlternatingQuadratic.hB p) := by
    rw [← AlternatingQuadratic.S_eq hp3, BandIndex.S_eq_sum]
    exact sum_congr rfl fun a _ => mul_comm _ _
  set A := ∑ a ∈ Icc 1 (p - 1), (a : ℤ)
  have hA := two_sum_id (p := p)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  have hAv : A = (4 * k + 3) * (2 * k + 1) := by
    have : (2 : ℤ) * A = 2 * ((4 * k + 3) * (2 * k + 1)) := by rw [hA, hk]; push_cast; ring
    exact mul_left_cancel₀ two_ne_zero this
  have hd : (2 : ℤ) ∣ S1 - A := by
    rw [← sum_sub_distrib]
    refine dvd_sum fun a ha => ?_
    rcases leg_cases ha with h | h <;> rw [h]
    · exact ⟨0, by ring⟩
    · exact ⟨-(a : ℤ), by ring⟩
  obtain ⟨c, hc⟩ := hd
  have hS1 : Odd S1 := ⟨4 * k ^ 2 + 5 * k + 1 + c, by linear_combination hc + hAv⟩
  rw [hS, odd_neg] at hS1
  exact (Int.odd_mul.1 hS1).2

/-- `4 ∣ W(p)` for `p ≡ 3 (mod 4)`, `p > 3`. -/
lemma four_dvd_W (hp3 : 3 < p) (h3 : p % 4 = 3) : (4 : ℤ) ∣ W p := by
  have h := three_W hp3 h3
  obtain ⟨j, hj⟩ := hB_odd hp3 h3
  obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 4 * k + 3 := ⟨p / 4, by omega⟩
  have hpk : (p : ℤ) = 4 * k + 3 := by rw [hk]; push_cast; ring
  rw [hj, hpk] at h
  exact ⟨W p - (2 * k + 1) * (2 * k - 3 * j - 1), by linear_combination -h⟩

/-- `∑ ((n/p) - 1)(b(n) + 1) + W(p) ≡ 0 (mod 4)`, by the reflection `n ↦ p - n`. -/
lemma reflect_congr (h3 : p % 4 = 3) :
    (4 : ℤ) ∣ ∑ n ∈ Icc 1 (p - 1), (BandIndex.leg p n - 1) * (((n ^ 2 / p : ℕ) : ℤ) + 1) + W p := by
  have hr := BandIndex.sum_reflect p (fun n => (BandIndex.leg p n - 1) * (((n ^ 2 / p : ℕ) : ℤ) + 1))
  rw [← hr]; unfold W; rw [← sum_add_distrib]
  refine dvd_sum fun n hn => ?_
  simp only [mem_Icc] at hn
  have hb := BandIndex.reflection (m := p) (n := n) hp.out.pos (by omega)
  have hb' : (((p - n) ^ 2 / p : ℕ) : ℤ) = p + ((n ^ 2 / p : ℕ) : ℤ) - 2 * n := by
    generalize (p - n) ^ 2 / p = B1 at hb ⊢
    generalize n ^ 2 / p = B0 at hb ⊢
    omega
  rw [leg_sub_three h3 (by omega), hb']
  rcases leg_cases (show n ∈ Icc 1 (p - 1) by simp only [mem_Icc]; omega) with h | h <;> rw [h]
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 4 * k + 3 := ⟨p / 4, by omega⟩
    rw [hk]; push_cast
    exact ⟨n - 2 * k - 2, by ring⟩
  · ring_nf; simp

/-- **The congruence at `p ≡ 3 (mod 4)`.** For `p > 3`, `Re tw(p) ≡ (2 - (2/p)) hB(p)` and `Im tw(p) ≡ -1`
modulo `4`; that is, `tw(p) ≡ (2 - (2/p)) h(-p) - i (mod 4)`, the conjugate of the untwisted sum. -/
theorem tw_three_congr (hp3 : 3 < p) (h3 : p % 4 = 3) :
    twRe p ≡ (2 - χ 2) * AlternatingQuadratic.hB p [ZMOD 4] ∧ twIm p ≡ -1 [ZMOD 4] := by
  obtain ⟨h02, h13⟩ := BandIndex.level_two_three (p := p) hp3 h3
  have hW := four_dvd_W hp3 h3
  have hR := reflect_congr h3
  constructor
  · have hA : (4 : ℤ) ∣ twRe p - ∑ n ∈ Icc 1 (p - 1), cs (n ^ 2 / p) -
        ∑ n ∈ Icc 1 (p - 1), (BandIndex.leg p n - 1) * (((n ^ 2 / p : ℕ) : ℤ) + 1) := by
      unfold twRe; rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine dvd_sum fun n hn => ?_
      have := cs_congr (n ^ 2 / p) (leg_cases hn)
      push_cast at this ⊢
      convert this using 1; ring
    rw [sum_cs, h02] at hA
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have := dvd_sub (dvd_add hA hR) hW
    convert this using 1; ring
  · have hB : (4 : ℤ) ∣ twIm p + ∑ n ∈ Icc 1 (p - 1), sn (n ^ 2 / p) - W p := by
      unfold twIm W; rw [← sum_add_distrib, ← sum_sub_distrib]
      refine dvd_sum fun n hn => ?_
      have := sn_congr (n ^ 2 / p) (leg_cases hn)
      push_cast at this ⊢
      convert this using 1; ring
    rw [sum_sn, h13] at hB
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have := dvd_add hB hW
    convert this using 1; ring

end TwistLevelTwo
