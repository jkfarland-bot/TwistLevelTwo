module

public import TwistLevelTwo.Quartic

public section

/-! # The twist at `p ≡ 1 (mod 4)` -/

open Finset Complex

namespace TwistLevelTwo

variable {p : ℕ} [hp : Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

lemma leg_eq (a : ℕ) : (BandIndex.leg p a : ℂ) = (χ (a : ZMod p) : ℂ) := rfl

lemma leg_cases {a : ℕ} (ha : a ∈ Icc 1 (p - 1)) : BandIndex.leg p a = 1 ∨ BandIndex.leg p a = -1 := by
  simp only [mem_Icc] at ha
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  exact quadraticChar_dichotomy ha0

/-- A sum over the residues as a sum weighted by `((a/p) + 1)/2`. -/
lemma sum_QR (F : ℕ → ℂ) :
    2 * ∑ a ∈ QR p, F a = ∑ a ∈ Icc 1 (p - 1), ((BandIndex.leg p a : ℂ) + 1) * F a := by
  unfold QR; rw [sum_filter, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rcases leg_cases ha with h | h
  · rw [ite_eq_left h, h]; push_cast; ring
  · rw [ite_eq_right (by rw [h]; norm_num), h]; push_cast; ring

/-! ## The quartic form -/

/-- **The quartic form.** For `p ≡ 1 (mod 4)` and a quartic character `ψ`,
`2 · tw(p) = (1 + i) ∑_{a=1}^{p-1} ((a/p) + 1) ψ(a) i^{3a}`. -/
theorem two_tw_one (h1 : p % 4 = 1) {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) :
    2 * tw p = (1 + I) * ∑ a ∈ Icc 1 (p - 1), ((BandIndex.leg p a : ℂ) + 1) * (ψ a * I ^ (3 * a)) := by
  have hp2 : p ≠ 2 := by omega
  have hpo := BandIndex.prime_odd hp2
  set F : ℕ → ℂ := fun r => ψ (r : ZMod p) * I ^ (3 * r)
  have hterm : ∀ n ∈ Icc 1 (p - 1), (BandIndex.leg p n : ℂ) * I ^ (n ^ 2 / p) = I ^ (n % 2) * F (n ^ 2 % p) := by
    intro n _
    rw [leg_eq, ← hψ, ← map_pow, I_pow_b_one h1]
    simp only [F]; rw [ZMod.natCast_mod]; push_cast; ring
  have hpair : ∀ t ∈ Icc 1 ((p - 1) / 2), I ^ (t % 2) * F (t ^ 2 % p) + I ^ ((p - t) % 2) * F ((p - t) ^ 2 % p)
      = (1 + I) * F (t ^ 2 % p) := by
    intro t ht; simp only [mem_Icc] at ht
    rw [BandIndex.sq_mod_reflect t (by omega)]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [h, show (p - t) % 2 = 1 by omega]; ring
    · rw [h, show (p - t) % 2 = 0 by omega]; ring
  have hdouble : ∀ t ∈ Icc 1 ((p - 1) / 2), F (t ^ 2 % p) + F ((p - t) ^ 2 % p) = 2 * F (t ^ 2 % p) := by
    intro t ht; simp only [mem_Icc] at ht
    rw [BandIndex.sq_mod_reflect t (by omega)]; ring
  have htw : tw p = (1 + I) * ∑ t ∈ Icc 1 ((p - 1) / 2), F (t ^ 2 % p) := by
    unfold tw
    rw [sum_congr rfl hterm, BandIndex.split_refl hpo, sum_congr rfl hpair, mul_sum]
  have hfull : ∑ n ∈ Icc 1 (p - 1), F (n ^ 2 % p) = 2 * ∑ t ∈ Icc 1 ((p - 1) / 2), F (t ^ 2 % p) := by
    rw [BandIndex.split_refl hpo (fun n => F (n ^ 2 % p)), sum_congr rfl hdouble, mul_sum]
  rw [fibre_sum_C hp2] at hfull
  rw [htw, hfull]; simp only [F]; ring

/-- **The quartic form over the residues** (`p ≡ 1 (mod 4)`): `tw(p) = (1 + i) ∑_{r ∈ QR} ψ(r) i^{-r}`, with
`i^{-r}` written `i^{3r}`. -/
theorem tw_one_QR (h1 : p % 4 = 1) {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) :
    tw p = (1 + I) * ∑ r ∈ QR p, ψ r * I ^ (3 * r) := by
  have h := two_tw_one h1 hψ
  rw [← sum_QR] at h
  linear_combination h / 2

/-! ## The sum `Z_φ = ∑ φ(a) i^{3a}` -/

omit hp in
/-- `I^{3(p - 2t)} = I^{3p} (-1)^t`. -/
lemma I_pow_sub (t : ℕ) (ht : 2 * t ≤ p) : I ^ (3 * (p - 2 * t)) = I ^ (3 * p) * (-1) ^ t := by
  have e : I ^ (3 * (p - 2 * t)) * I ^ (6 * t) = I ^ (3 * p) := by
    rw [← pow_add]; congr 1; omega
  rw [I_pow_six_mul] at e
  have hs : ((-1 : ℂ) ^ t) * (-1) ^ t = 1 := by rw [← mul_pow]; norm_num
  calc I ^ (3 * (p - 2 * t)) = I ^ (3 * (p - 2 * t)) * ((-1) ^ t * (-1) ^ t) := by rw [hs, mul_one]
    _ = (I ^ (3 * (p - 2 * t)) * (-1) ^ t) * (-1) ^ t := by ring
    _ = _ := by rw [e]

/-- `∑_{a=1}^{p-1} φ(a) i^{3a} = φ(2) (1 + φ(-1) i^{3p}) (2 φ(2) S_φ(1/4) - S_φ(1/2))`. -/
lemma Z_eq (hp2 : p ≠ 2) (φ : MulChar (ZMod p) ℂ) :
    ∑ a ∈ Icc 1 (p - 1), φ a * I ^ (3 * a) =
      φ 2 * (1 + φ (-1) * I ^ (3 * p)) * (2 * (φ 2 * BandIndex.qsum p φ) - BandIndex.hsum p φ) := by
  have hpo := BandIndex.prime_odd hp2
  rw [BandIndex.split_parity hpo, ← alt_half, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_Icc] at ht
  rw [BandIndex.char_two_mul, BandIndex.char_sub_two_mul φ t (by omega), I_pow_sub t (by omega),
    show 3 * (2 * t) = 6 * t by ring, I_pow_six_mul]
  ring

/-- The two characters `ψ` and `ψ⁻¹` in the quartic form. -/
lemma weight_split {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) :
    ∑ a ∈ Icc 1 (p - 1), ((BandIndex.leg p a : ℂ) + 1) * (ψ a * I ^ (3 * a)) =
      ∑ a ∈ Icc 1 (p - 1), ψ⁻¹ a * I ^ (3 * a) + ∑ a ∈ Icc 1 (p - 1), ψ a * I ^ (3 * a) := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [leg_eq, ← chi_mul_quartic hψ]; ring

omit hp in
lemma I_pow_three_mul_p (h1 : p % 4 = 1) : I ^ (3 * p) = -I := by
  rw [I_pow_mod, show 3 * p % 4 = 3 by omega, pow_succ, I_sq]; ring

/-- The sum of a nontrivial even character over `[1, (p-1)/2]` vanishes. -/
lemma hsum_even_zero (hp2 : p ≠ 2) {φ : MulChar (ZMod p) ℂ} (hne : φ ≠ 1) (heven : φ (-1) = 1) :
    BandIndex.hsum p φ = 0 := by
  have hpo := BandIndex.prime_odd hp2
  have h := MulChar.sum_eq_zero_of_ne_one hne
  rw [AlternatingQuadratic.sum_zmod] at h
  have hr : range p = insert 0 (Icc 1 (p - 1)) := by
    have := hp.out.pos
    ext a; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, sum_insert (by simp), BandIndex.split_refl hpo] at h
  have hterm : ∀ t ∈ Icc 1 ((p - 1) / 2), φ ((t : ℕ) : ZMod p) + φ ((p - t : ℕ) : ZMod p) = 2 * φ t := by
    intro t ht; simp only [mem_Icc] at ht
    rw [BandIndex.char_sub φ t (by omega), heven]; ring
  simp only [Nat.cast_zero, MulChar.map_zero, zero_add] at h
  rw [sum_congr rfl hterm, ← mul_sum] at h
  unfold BandIndex.hsum
  exact (mul_eq_zero.1 h).resolve_left two_ne_zero

lemma qsum_inv (ψ : MulChar (ZMod p) ℂ) : BandIndex.qsum p ψ⁻¹ = (starRingEnd ℂ) (BandIndex.qsum p ψ) := by
  unfold BandIndex.qsum; rw [map_sum]; exact sum_congr rfl fun a _ => inv_apply_eq_conj ψ a

lemma hsum_inv (ψ : MulChar (ZMod p) ℂ) : BandIndex.hsum p ψ⁻¹ = (starRingEnd ℂ) (BandIndex.hsum p ψ) := by
  unfold BandIndex.hsum; rw [map_sum]; exact sum_congr rfl fun a _ => inv_apply_eq_conj ψ a

/-! ## `p ≡ 1 (mod 8)` -/

/-- **The twist at `p ≡ 1 (mod 8)`.** For a quartic character `ψ`,
`tw(p) = 2 (S_ψ(1/4) + S_{ψ⁻¹}(1/4)) = 4 Re S_ψ(1/4)`. -/
theorem tw_one_eight (h8 : p % 8 = 1) {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) :
    tw p = 2 * (BandIndex.qsum p ψ + BandIndex.qsum p ψ⁻¹) ∧ tw p = 4 * ((BandIndex.qsum p ψ).re : ℂ) := by
  have h1 : p % 4 = 1 := by omega
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hne, hne'⟩ := quartic_ne_one hp2 hψ
  have hm1 : ψ (-1) = 1 := by rw [quartic_neg_one h1 hψ, ite_eq_left h8]
  have hm1' : ψ⁻¹ (-1) = 1 := by rw [inv_apply_eq_conj, hm1, map_one]
  have h22 : ψ 2 * ψ 2 = 1 := by
    rw [quartic_four hψ, BandIndex.chi_two_val hp2, ite_eq_left (Or.inl h8)]; norm_num
  have h22' : ψ⁻¹ 2 * ψ⁻¹ 2 = 1 := by rw [inv_apply_eq_conj, ← map_mul, h22, map_one]
  have key : ∀ φ : MulChar (ZMod p) ℂ, φ ≠ 1 → φ (-1) = 1 → φ 2 * φ 2 = 1 →
      ∑ a ∈ Icc 1 (p - 1), φ a * I ^ (3 * a) = 2 * (1 - I) * BandIndex.qsum p φ := by
    intro φ hn he h2
    rw [Z_eq hp2, he, hsum_even_zero hp2 hn he, I_pow_three_mul_p h1]
    linear_combination (2 * (1 - I) * BandIndex.qsum p φ) * h2
  have h := two_tw_one h1 hψ
  rw [weight_split hψ, key ψ⁻¹ hne' hm1' h22', key ψ hne hm1 h22] at h
  have hI : (1 + I) * (1 - I) = 2 := by ring_nf; rw [I_sq]; ring
  have e1 : tw p = 2 * (BandIndex.qsum p ψ + BandIndex.qsum p ψ⁻¹) := by
    linear_combination h / 2 + (BandIndex.qsum p ψ⁻¹ + BandIndex.qsum p ψ) * hI
  refine ⟨e1, ?_⟩
  rw [e1, qsum_inv, add_conj]; push_cast; ring

/-! ## The Bernoulli number of `ψ χ₋₄` -/

lemma sum_Icc_range {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    ∑ n ∈ Icc 1 N, f n = ∑ x ∈ range N, f (x + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

lemma chi4_add_two : ∀ x : ZMod 4, ZMod.χ₄ (x + 2) = -ZMod.χ₄ x := by decide

lemma chi4_two_sub : ∀ x : ZMod 4, ZMod.χ₄ (2 - x) = ZMod.χ₄ x := by decide

omit hp in
lemma two_p_zmod4 (hpo : p % 2 = 1) : (2 * (p : ZMod 4)) = 2 := by
  rw [← ZMod.natCast_mod p 4]
  have : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases this with h | h <;> rw [h] <;> decide

/-- `∑_{n=1}^{4p} n ψ(n) χ₋₄(n) = -2p ∑_{n=1}^{2p} ψ(n) χ₋₄(n)`, for any `ψ` and odd `p`. -/
lemma sum_four_p (hp2 : p ≠ 2) (ψ : MulChar (ZMod p) ℂ) :
    ∑ n ∈ Icc 1 (4 * p), (n : ℂ) * ψ n * (ZMod.χ₄ (n : ZMod 4) : ℂ) =
      -2 * p * ∑ n ∈ Icc 1 (2 * p), ψ n * (ZMod.χ₄ (n : ZMod 4) : ℂ) := by
  have hpo := BandIndex.prime_odd hp2
  rw [sum_Icc_range, sum_Icc_range, show 4 * p = 2 * p + 2 * p by ring, sum_range_add, ← sum_add_distrib,
    mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have hz : ((2 * p + x + 1 : ℕ) : ZMod p) = ((x + 1 : ℕ) : ZMod p) := by push_cast; rw [ZMod.natCast_self]; ring
  have h4 : ((2 * p + x + 1 : ℕ) : ZMod 4) = ((x + 1 : ℕ) : ZMod 4) + 2 := by
    push_cast; rw [two_p_zmod4 hpo]; ring
  rw [hz, h4, chi4_add_two]; push_cast; ring

/-- For an even `ψ` and odd `p`: `∑_{n=1}^{2p} ψ(n) χ₋₄(n) = 2 ∑_{n=1}^{p-1} ψ(n) χ₋₄(n)`. -/
lemma sum_two_p (hp2 : p ≠ 2) (ψ : MulChar (ZMod p) ℂ) (heven : ψ (-1) = 1) :
    ∑ n ∈ Icc 1 (2 * p), ψ n * (ZMod.χ₄ (n : ZMod 4) : ℂ) =
      2 * ∑ n ∈ Icc 1 (p - 1), ψ n * (ZMod.χ₄ (n : ZMod 4) : ℂ) := by
  have hpo := BandIndex.prime_odd hp2
  have hp1 := hp.out.one_lt
  set f : ℕ → ℂ := fun n => ψ n * (ZMod.χ₄ (n : ZMod 4) : ℂ)
  have hf0 : f p = 0 := by
    show ψ ((p : ℕ) : ZMod p) * _ = 0; rw [ZMod.natCast_self, MulChar.map_zero, zero_mul]
  have hA : ∑ x ∈ range p, f (x + 1) = ∑ n ∈ Icc 1 (p - 1), f n := by
    rw [← sum_Icc_range, show p = (p - 1) + 1 by omega, sum_Icc_succ_top (by omega),
      show p - 1 + 1 - 1 = p - 1 by omega, show p - 1 + 1 = p by omega, hf0, add_zero]
  have hB : ∑ x ∈ range p, f (p + x + 1) = ∑ n ∈ Icc 1 (p - 1), f n := by
    rw [← sum_range_reflect]
    have e : ∀ x ∈ range p, f (p + (p - 1 - x) + 1) = f (2 * p - (x : ℕ)) := by
      intro x hx; simp only [mem_range] at hx; congr 1; omega
    rw [sum_congr rfl e, show p = (p - 1) + 1 by omega, sum_range_succ', show p - 1 + 1 = p by omega]
    have h2p : f (2 * p - 0) = 0 := by
      simp only [f, Nat.sub_zero]; push_cast; rw [ZMod.natCast_self, mul_zero, MulChar.map_zero, zero_mul]
    rw [h2p, add_zero, sum_Icc_range]
    refine sum_congr rfl fun x hx => ?_
    simp only [mem_range] at hx
    simp only [f]
    have hzp : ((2 * p - (x + 1) : ℕ) : ZMod p) = -((x + 1 : ℕ) : ZMod p) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [ZMod.natCast_self]; ring
    have hz4 : ((2 * p - (x + 1) : ℕ) : ZMod 4) = 2 - ((x + 1 : ℕ) : ZMod 4) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [two_p_zmod4 hpo]
    rw [hzp, hz4, chi4_two_sub, show -((x + 1 : ℕ) : ZMod p) = (-1) * ((x + 1 : ℕ) : ZMod p) by ring,
      map_mul, heven, one_mul]
  rw [sum_Icc_range, two_mul, sum_range_add, hA, hB, two_mul]

/-- For an even `ψ` and `p ≡ 1 (mod 4)`: `∑_{n=1}^{p-1} ψ(n) χ₋₄(n) = ψ(2) (2 ψ(2) S_ψ(1/4) - S_ψ(1/2))`. -/
lemma sum_p_chi4 (h1 : p % 4 = 1) (ψ : MulChar (ZMod p) ℂ) (heven : ψ (-1) = 1) :
    ∑ n ∈ Icc 1 (p - 1), ψ n * (ZMod.χ₄ (n : ZMod 4) : ℂ) =
      ψ 2 * (2 * (ψ 2 * BandIndex.qsum p ψ) - BandIndex.hsum p ψ) := by
  have hp2 : p ≠ 2 := by omega
  have hpo := BandIndex.prime_odd hp2
  rw [BandIndex.split_parity hpo, ← alt_half, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  simp only [mem_Icc] at ht
  have he : ZMod.χ₄ ((2 * t : ℕ) : ZMod 4) = 0 := by
    rw [← ZMod.natCast_mod, show 2 * t % 4 = 2 * (t % 2) by omega]
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;> rw [h] <;> decide
  have ho : (ZMod.χ₄ ((p - 2 * t : ℕ) : ZMod 4) : ℂ) = (-1) ^ t := by
    rw [← ZMod.natCast_mod]
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [show (p - 2 * t) % 4 = 1 by omega, (Nat.even_iff.2 h).neg_one_pow,
        show ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 by decide]; norm_num
    · rw [show (p - 2 * t) % 4 = 3 by omega, (Nat.odd_iff.2 h).neg_one_pow,
        show ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 by decide]; norm_num
  rw [he, ho, BandIndex.char_sub_two_mul ψ t (by omega), heven]; push_cast; ring

/-- **The `L`-value at `p ≡ 1 (mod 8)`.** For a quartic character `ψ`, `B_{1,ψχ₋₄} = -2 S_ψ(1/4)`, and so
`tw(p) = -2 Re B_{1,ψχ₋₄}`. -/
theorem bern4_one_eight (h8 : p % 8 = 1) {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) :
    bern4 p ψ = -2 * BandIndex.qsum p ψ ∧ tw p = -2 * ((bern4 p ψ).re : ℂ) := by
  have h1 : p % 4 = 1 := by omega
  have hp2 : p ≠ 2 := by omega
  obtain ⟨hne, -⟩ := quartic_ne_one hp2 hψ
  have hm1 : ψ (-1) = 1 := by rw [quartic_neg_one h1 hψ, ite_eq_left h8]
  have h22 : ψ 2 * ψ 2 = 1 := by
    rw [quartic_four hψ, BandIndex.chi_two_val hp2, ite_eq_left (Or.inl h8)]; norm_num
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hb : bern4 p ψ = -2 * BandIndex.qsum p ψ := by
    unfold bern4
    rw [sum_four_p hp2, sum_two_p hp2 ψ hm1, sum_p_chi4 h1 ψ hm1, hsum_even_zero hp2 hne hm1]
    field_simp
    linear_combination (-4 * BandIndex.qsum p ψ) * h22
  refine ⟨hb, ?_⟩
  rw [(tw_one_eight h8 hψ).2, hb]
  simp only [neg_mul, neg_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  push_cast; ring

/-! ## `p ≡ 5 (mod 8)` -/

/-- **The twist at `p ≡ 5 (mod 8)`.** For a quartic character `ψ`, `tw(p) = -i (S_ψ(1/2) + S_{ψ⁻¹}(1/2))
= -2i Re[(conj ψ(2) - 2) B_{1,ψ}]`. -/
theorem tw_five_eight (h5 : p % 8 = 5) {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ)) :
    tw p = -I * (BandIndex.hsum p ψ + BandIndex.hsum p ψ⁻¹) ∧
    tw p = -2 * I * ((((starRingEnd ℂ) (ψ 2) - 2) * bern p ψ).re : ℂ) := by
  have h1 : p % 4 = 1 := by omega
  have hp2 : p ≠ 2 := by omega
  have hm1 : ψ (-1) = -1 := by rw [quartic_neg_one h1 hψ, ite_eq_right (by omega)]
  have hm1' : ψ⁻¹ (-1) = -1 := by rw [inv_apply_eq_conj, hm1, map_neg, map_one]
  have h22 : ψ 2 * ψ 2 = -1 := by
    rw [quartic_four hψ, BandIndex.chi_two_val hp2, ite_eq_right (by omega)]; norm_num
  have h22' : ψ⁻¹ 2 * ψ⁻¹ 2 = -1 := by rw [inv_apply_eq_conj, ← map_mul, h22, map_neg, map_one]
  have key : ∀ φ : MulChar (ZMod p) ℂ, φ (-1) = -1 → φ 2 * φ 2 = -1 →
      ∑ a ∈ Icc 1 (p - 1), φ a * I ^ (3 * a) = -(1 + I) * BandIndex.hsum p φ := by
    intro φ ho h2
    have ht := BandIndex.transfer φ hp2 ho
    rw [Z_eq hp2, ho, I_pow_three_mul_p h1]
    linear_combination (1 + I) * φ 2 * ht + (1 + I) * BandIndex.hsum p φ * h2
  have h := two_tw_one h1 hψ
  rw [weight_split hψ, key ψ⁻¹ hm1' h22', key ψ hm1 h22] at h
  have e1 : tw p = -I * (BandIndex.hsum p ψ + BandIndex.hsum p ψ⁻¹) := by
    linear_combination h / 2 - (BandIndex.hsum p ψ⁻¹ + BandIndex.hsum p ψ) / 2 * I_sq
  refine ⟨e1, ?_⟩
  rw [e1, hsum_inv, add_conj, hsum_eq_bern hp2 ψ hm1]; push_cast; ring

/-- **The closed form at `p ≡ 5 (mod 8)`.** For the quartic character with `ψ(2) = i` and `β = B_{1,ψ} = k + it`,
`tw(p) = 2i(2k - t)`. -/
theorem tw_five_eight_closed (h5 : p % 8 = 5) {ψ : MulChar (ZMod p) ℂ} (hψ : ∀ a, ψ a ^ 2 = (χ a : ℂ))
    (h2 : ψ 2 = I) : tw p = 2 * I * (2 * ((bern p ψ).re : ℂ) - (bern p ψ).im) := by
  rw [(tw_five_eight h5 hψ).2, h2, conj_I]
  simp only [mul_re, sub_re, neg_re, I_re, re_ofNat, sub_im, neg_im, I_im, im_ofNat]
  push_cast; ring

end TwistLevelTwo
