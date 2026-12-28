module

public import SX.Short.Statements.GrowthPartition

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

open SKSharp
open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

noncomputable section

private lemma gx_nat_two_pow (m : ℕ) : m + 2 ≤ 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma gx_price_bound (M j k h : ℕ) (hM : 1 ≤ M) (hh1 : 1 ≤ h) (hhM : h ≤ 2 ^ M)
    (hk : 3 * j + 5 ≤ k) :
    (2:ℝ) ^ (j * M) + 1 ≤ (2:ℝ) ^ (k * M) ∧
      (h:ℝ) * ((h:ℝ) * ((2:ℝ) ^ (j * M) + 1) ^ 2) ≤ (2:ℝ) ^ (k * M) := by
  have hreal : (h:ℝ) ≤ (2:ℝ) ^ M := by exact_mod_cast hhM
  have hP1 : (1:ℝ) ≤ (2:ℝ) ^ (j * M) := one_le_pow₀ (by norm_num)
  have hP : (2:ℝ) ^ (j * M) + 1 ≤ (2:ℝ) ^ (j * M + 1) := by
    rw [pow_succ]
    linarith
  have hP2 : ((2:ℝ) ^ (j * M) + 1) ^ 2 ≤ (2:ℝ) ^ (2 * (j * M) + 2) := by
    have h0 : (0:ℝ) ≤ (2:ℝ) ^ (j * M) + 1 := by positivity
    calc ((2:ℝ) ^ (j * M) + 1) ^ 2 ≤ ((2:ℝ) ^ (j * M + 1)) ^ 2 := pow_le_pow_left₀ h0 hP 2
      _ = (2:ℝ) ^ (2 * (j * M) + 2) := by
        rw [← pow_mul]
        congr 1
        ring
  have hhh : (h:ℝ) * (h:ℝ) ≤ (2:ℝ) ^ M * (2:ℝ) ^ M :=
    mul_le_mul hreal hreal (by positivity) (by positivity)
  have hbig : (2:ℝ) ^ M * (2:ℝ) ^ M * (2:ℝ) ^ (2 * (j * M) + 2) ≤ (2:ℝ) ^ (k * M) := by
    rw [← pow_add, ← pow_add]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    have hk' := Nat.mul_le_mul_right M hk
    nlinarith
  have hmain : (h:ℝ) * ((h:ℝ) * ((2:ℝ) ^ (j * M) + 1) ^ 2) ≤ (2:ℝ) ^ (k * M) := by
    calc (h:ℝ) * ((h:ℝ) * ((2:ℝ) ^ (j * M) + 1) ^ 2)
        = ((h:ℝ) * (h:ℝ)) * ((2:ℝ) ^ (j * M) + 1) ^ 2 := by ring
      _ ≤ ((2:ℝ) ^ M * (2:ℝ) ^ M) * (2:ℝ) ^ (2 * (j * M) + 2) :=
          mul_le_mul hhh hP2 (by positivity) (by positivity)
      _ ≤ (2:ℝ) ^ (k * M) := hbig
  refine ⟨?_, hmain⟩
  have hh1' : (1:ℝ) ≤ (h:ℝ) := by exact_mod_cast hh1
  have hQ2 : (2:ℝ) ^ (j * M) + 1 ≤ ((2:ℝ) ^ (j * M) + 1) ^ 2 := by nlinarith
  have hsq : (1:ℝ) ≤ (h:ℝ) * (h:ℝ) := by nlinarith
  calc (2:ℝ) ^ (j * M) + 1 ≤ ((2:ℝ) ^ (j * M) + 1) ^ 2 := hQ2
    _ = 1 * ((2:ℝ) ^ (j * M) + 1) ^ 2 := by ring
    _ ≤ ((h:ℝ) * (h:ℝ)) * ((2:ℝ) ^ (j * M) + 1) ^ 2 :=
        mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = (h:ℝ) * ((h:ℝ) * ((2:ℝ) ^ (j * M) + 1) ^ 2) := by ring
    _ ≤ (2:ℝ) ^ (k * M) := hmain

private def gxShiftIdx {h : ℕ} (b : Fin h) (k : Fin (h - b.val)) : Fin h :=
  ⟨b.val + k.val, by have := b.isLt; have := k.isLt; omega⟩

private lemma gx_prod_reindex {h : ℕ} (b : Fin h) (E : Fin h → ℝ) :
    ∏ k : Fin (h - b.val), E (gxShiftIdx b k) =
      ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => b.val ≤ j.val ∧ j.val < h), E j := by
  refine Finset.prod_bij' (fun k _ => gxShiftIdx b k)
    (fun a ha => ⟨a.val - b.val, by
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := a.isLt
      omega⟩) ?_ ?_ ?_ ?_ ?_
  · intro k _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have := k.isLt
    show b.val ≤ b.val + k.val ∧ b.val + k.val < h
    constructor <;> omega
  · intro a _
    exact Finset.mem_univ _
  · intro k _
    apply Fin.ext
    show b.val + k.val - b.val = k.val
    omega
  · intro a ha
    have h1 := (Finset.mem_filter.mp ha).2
    apply Fin.ext
    show b.val + (a.val - b.val) = a.val
    omega
  · intro k _
    rfl

private lemma gx_prod_filter_empty {h i : ℕ} (hi : h ≤ i) (g : Fin h → ℝ) :
    ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => i ≤ j.val ∧ j.val < h), g j = 1 := by
  apply Finset.prod_eq_one
  intro j hj
  exfalso
  have h1 := (Finset.mem_filter.mp hj).2
  omega

private lemma gx_prod_shift_zero {h : ℕ} (hh : 0 < h) (E : Fin h → ℝ) (d : ℝ) :
    ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => 0 ≤ j.val ∧ j.val < h),
        (E j - if j.val = 0 then d else 0) =
      ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => 0 ≤ j.val ∧ j.val < h), E j
        - d * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => 1 ≤ j.val ∧ j.val < h), E j := by
  have e0 : (Finset.univ : Finset (Fin h)).filter (fun j => 0 ≤ j.val ∧ j.val < h) =
      Finset.univ := by
    ext j
    simp
  have e1 : (Finset.univ : Finset (Fin h)).filter (fun j => 1 ≤ j.val ∧ j.val < h) =
      Finset.univ.erase ⟨0, hh⟩ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase, ne_eq,
      Fin.ext_iff]
    have := j.isLt
    omega
  rw [e0, e1]
  have hm : (⟨0, hh⟩ : Fin h) ∈ (Finset.univ : Finset (Fin h)) := Finset.mem_univ _
  have hX : ∏ x ∈ Finset.univ.erase (⟨0, hh⟩ : Fin h), (E x - if x.val = 0 then d else 0) =
      ∏ x ∈ Finset.univ.erase (⟨0, hh⟩ : Fin h), E x := by
    apply Finset.prod_congr rfl
    intro x hx
    have hx0 : x.val ≠ 0 := fun h0 => (Finset.ne_of_mem_erase hx) (Fin.ext h0)
    simp only [hx0, ↓reduceIte, sub_zero]
  rw [← Finset.mul_prod_erase Finset.univ (fun x : Fin h => E x - if x.val = 0 then d else 0) hm,
    ← Finset.mul_prod_erase Finset.univ E hm, hX]
  simp only [↓reduceIte]
  ring

private lemma gx_zero_sum {h : ℕ} (hh : 0 < h) (c : Fin (h + 1) → ℝ) (hc : c 0 = 1) (X : ℝ) :
    ∑ b : Fin h, (if b.val = 0 then c b.castSucc * X else 0) = X := by
  rw [Finset.sum_eq_single (⟨0, hh⟩ : Fin h)]
  · have h0 : (⟨0, hh⟩ : Fin h).castSucc = 0 := Fin.ext (by simp)
    have h1 : (⟨0, hh⟩ : Fin h).val = 0 := rfl
    simp only [h0, hc, one_mul, ↓reduceIte]
  · intro b _ hb
    have : b.val ≠ 0 := fun e => hb (Fin.ext e)
    simp only [this, ↓reduceIte]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

private lemma gx_one_sum {h : ℕ} (hh : 0 < h) (d : ℝ) (E : Fin h → ℝ) :
    ∑ b : Fin h, (if b.val = 1 then
        d * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => b.val ≤ j.val ∧ j.val < h), E j
      else 0) + (if h = 1 then d else 0) =
      d * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => 1 ≤ j.val ∧ j.val < h), E j := by
  by_cases h1 : h = 1
  · subst h1
    have hne : ∀ b : Fin 1, b.val ≠ 1 := fun b => by have := b.isLt; omega
    simp only [hne, Finset.sum_const_zero, zero_add, ↓reduceIte]
    rw [gx_prod_filter_empty (le_refl 1), mul_one]
  · have h2 : 1 < h := by omega
    rw [Finset.sum_eq_single (⟨1, h2⟩ : Fin h)]
    · simp only [h1, ↓reduceIte, add_zero]
    · intro b _ hb
      have : b.val ≠ 1 := fun e => hb (Fin.ext e)
      simp only [this, ↓reduceIte]
    · intro hn
      exact absurd (Finset.mem_univ _) hn

private lemma gx_key {h : ℕ} (hh : 0 < h) (c : Fin (h + 1) → ℝ) (hc : c 0 = 1)
    (E : Fin h → ℝ) (d : ℝ) :
    ∑ i : Fin (h + 1), c i * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter
        (fun j => i.val ≤ j.val ∧ j.val < h), (E j - if j.val = 0 then d else 0) =
      ∑ b : Fin h, (c b.castSucc - if b.val = 1 then d else 0) *
          ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => b.val ≤ j.val ∧ j.val < h), E j +
        (c (Fin.last h) - if h = 1 then d else 0) := by
  have hper : ∀ b : Fin h,
      c b.castSucc * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter
          (fun j => b.val ≤ j.val ∧ j.val < h), (E j - if j.val = 0 then d else 0) =
        c b.castSucc * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter
          (fun j => b.val ≤ j.val ∧ j.val < h), E j
        - (if b.val = 0 then c b.castSucc *
            (d * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => 1 ≤ j.val ∧ j.val < h), E j)
          else 0) := by
    intro b
    by_cases hb0 : b.val = 0
    · simp only [hb0, ↓reduceIte]
      rw [gx_prod_shift_zero hh]
      ring
    · simp only [hb0, ↓reduceIte, sub_zero]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hj1 : b.val ≤ j.val := (Finset.mem_filter.mp hj).2.1
      have hj0 : j.val ≠ 0 := by omega
      simp only [hj0, ↓reduceIte, sub_zero]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [gx_prod_filter_empty (le_refl h), mul_one]
  rw [Finset.sum_congr rfl (fun b _ => hper b)]
  simp only [sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  have hz := gx_zero_sum hh c hc
    (d * ∏ j ∈ (Finset.univ : Finset (Fin h)).filter (fun j => 1 ≤ j.val ∧ j.val < h), E j)
  have ho := gx_one_sum hh d E
  linarith

private theorem gx_h_pos {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R) :
    0 < w.h := by
  have hk := w.kind
  show 0 < R.m + w.seed
  omega

private def gxMu {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R) (z : p.T) : ℝ :=
  SKSharp.UpperFlank.clipMeanAt R.D R.H (R.mark (w.u ⟨0, gx_h_pos w⟩) z)

private def gxShift {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R) (z : p.T) : ℝ :=
  if w.times z ∈ w.weak then (if w.clipped then gxMu w z / R.H else 0) else 0

private def gxCoef {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (b : Fin w.h) (z : p.T) : ℝ :=
  (if w.times z ∈ w.weak then w.coeff z b.castSucc else 0) -
    (if b.val = 1 then gxShift w z else 0)

private def gxLast {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) : ℝ :=
  (if w.times z ∈ w.weak then w.coeff z (Fin.last w.h) else 0) -
    (if w.h = 1 then gxShift w z else 0)

private def gxNRP {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (b : Fin w.h) (z : p.T) (t : Sample R.D) : ℝ :=
  normalizedRankProduct R.D R.ζ R.x R.q R.H R.W (fun k : Fin (w.h - b.val) => w.u (gxShiftIdx b k))
    (fun k => w.flag (gxShiftIdx b k)) z t

private lemma gx_ite_const {α : Type} [MeasurableSpace α] (c : Prop) [Decidable c] {f : α → ℝ}
    (hf : Measurable f) : Measurable (fun z => if c then f z else 0) := by
  by_cases hc : c
  · simp [hc, hf]
  · simp [hc]

private lemma gx_mu_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R) :
    Measurable (gxMu w) := by
  have := R.ζfin
  exact (SKSharp.UpperFlank.clipMeanAt_measurable R.D w.ht.1 R.H).comp
    (SKSharp.UpperFlank.rankHistoryMark_measurable R.list.rankMeas R.list.markMeas _)

private lemma gx_shift_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hT : Measurable w.times) (hW : MeasurableSet w.weak) : Measurable (gxShift w) := by
  have hd : Measurable (fun z : p.T => if w.clipped then gxMu w z / R.H else 0) := by
    by_cases hc : w.clipped = true
    · simp only [hc]
      exact (gx_mu_meas w).div_const R.H
    · simp only [hc]
      exact measurable_const
  exact Measurable.ite (hT hW) hd measurable_const

private lemma gx_coef_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hT : Measurable w.times) (hW : MeasurableSet w.weak)
    (hCo : ∀ i : Fin (w.h + 1), Measurable (fun z => if w.times z ∈ w.weak then w.coeff z i else 0))
    (b : Fin w.h) : Measurable (gxCoef w b) :=
  (hCo b.castSucc).sub (gx_ite_const (b.val = 1) (gx_shift_meas w hT hW))

private lemma gx_last_meas {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hT : Measurable w.times) (hW : MeasurableSet w.weak)
    (hCo : ∀ i : Fin (w.h + 1), Measurable (fun z => if w.times z ∈ w.weak then w.coeff z i else 0)) :
    Measurable (gxLast w) :=
  (hCo (Fin.last w.h)).sub (gx_ite_const (w.h = 1) (gx_shift_meas w hT hW))

private lemma gx_abs_mu_le {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (hH : 0 < R.H)
    (q : SKUpper.Level) : |SKSharp.UpperFlank.clipMeanAt R.D R.H q| ≤ R.H :=
  SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.absint_le R.D R.H
    (SKSharp.UpperFlank.pairClipAt_abs_le R.D hH.le q)

private lemma gx_abs_shift_le {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hH : 0 < R.H) (z : p.T) : |gxShift w z| ≤ 1 := by
  unfold gxShift
  split_ifs with h1 h2
  · rw [abs_div, abs_of_pos hH, div_le_one hH]
    exact gx_abs_mu_le hH _
  · simp
  · simp

private lemma gx_abs_ite_coef_le {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (i : Fin (w.h + 1)) (z : p.T) :
    |(if w.times z ∈ w.weak then w.coeff z i else 0)| ≤ ∑ i', |w.coeff z i'| := by
  split_ifs
  · exact Finset.single_le_sum (f := fun i' => |w.coeff z i'|) (fun i' _ => abs_nonneg _)
      (Finset.mem_univ _)
  · simp only [abs_zero]
    exact Finset.sum_nonneg (fun i' _ => abs_nonneg _)

private lemma gx_abs_coef_le {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hH : 0 < R.H) (b : Fin w.h) (z : p.T) :
    |gxCoef w b z| ≤ (∑ i, |w.coeff z i|) + 1 := by
  unfold gxCoef
  have h1 := gx_abs_ite_coef_le w b.castSucc z
  have h2 : |(if b.val = 1 then gxShift w z else 0)| ≤ 1 := by
    split_ifs
    · exact gx_abs_shift_le w hH z
    · simp
  calc _ ≤ |(if w.times z ∈ w.weak then w.coeff z b.castSucc else 0)| +
        |(if b.val = 1 then gxShift w z else 0)| := abs_sub _ _
    _ ≤ _ := by linarith

private lemma gx_abs_last_le {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hH : 0 < R.H) (z : p.T) :
    |gxLast w z| ≤ (∑ i, |w.coeff z i|) + 1 := by
  unfold gxLast
  have h1 := gx_abs_ite_coef_le w (Fin.last w.h) z
  have h2 : |(if w.h = 1 then gxShift w z else 0)| ≤ 1 := by
    split_ifs
    · exact gx_abs_shift_le w hH z
    · simp
  calc _ ≤ |(if w.times z ∈ w.weak then w.coeff z (Fin.last w.h) else 0)| +
        |(if w.h = 1 then gxShift w z else 0)| := abs_sub _ _
    _ ≤ _ := by linarith

private lemma gx_newSlot_eq {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (t : Sample R.D) (j : Fin w.h) :
    w.newSlot z j t = SKSharp.UpperFlank.normalizedSlot R.H R.W (w.flag j)
        (SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u j) z) t) -
      (if j.val = 0 then (if w.clipped then gxMu w z / R.H else 0) else 0) := by
  have hx := SKSharp.UpperFlank.rawPlanted_bound R.D (R.mark (w.u j) z) t
  show SKSharp.shortGrowthSlot R.D R.H R.W (w.flag j) (R.mark (w.u j) z)
      (SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u j) z) t) = _
  by_cases hj : j.val = 0
  · have hjeq : j = ⟨0, gx_h_pos w⟩ := Fin.ext hj
    subst hjeq
    by_cases hc : w.clipped = true
    · have hf : w.flag ⟨0, gx_h_pos w⟩ = true := by simp [GrowthInput.flag, hc]
      rw [hf]
      simp [SKSharp.shortGrowthSlot, SKSharp.UpperFlank.normalizedSlot, hc, gxMu, sub_div]
    · have hc' : w.clipped = false := by simpa using hc
      have hf : w.flag ⟨0, gx_h_pos w⟩ = false := by simp [GrowthInput.flag, hc']
      rw [hf, SKSharp.UpperFlank.normalizedSlot_unclipped R.H R.W hx]
      simp [SKSharp.shortGrowthSlot, hc']
  · have hf : w.flag j = false := by simp [GrowthInput.flag, hj]
    rw [hf, SKSharp.UpperFlank.normalizedSlot_unclipped R.H R.W hx]
    simp [SKSharp.shortGrowthSlot, hj]

private lemma gx_NRP_eq {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (z : p.T) (t : Sample R.D) (b : Fin w.h) :
    gxNRP w b z t = ∏ j ∈ (Finset.univ : Finset (Fin w.h)).filter
        (fun j => b.val ≤ j.val ∧ j.val < w.h),
      SKSharp.UpperFlank.normalizedSlot R.H R.W (w.flag j)
        (SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u j) z) t) := by
  unfold gxNRP SKSharp.UpperFlank.normalizedRankProduct
  exact gx_prod_reindex b (fun j => SKSharp.UpperFlank.normalizedSlot R.H R.W (w.flag j)
    (SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u j) z) t))

private lemma gx_pointwise {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)
    (hExp : ∀ (z : p.T) (t : Sample R.D), w.planted z t = w.poly z (fun i => w.newSlot z i t))
    (z : p.T) (t : Sample R.D) :
    w.zero z t = gxLast w z + ∑ b : Fin w.h, gxCoef w b z * gxNRP w b z t := by
  by_cases hz : w.times z ∈ w.weak
  · have hzero : w.zero z t = w.poly z (fun i => w.newSlot z i t) := by
      simp only [GrowthInput.zero, hz, ↓reduceIte]
      exact hExp z t
    have hsh : gxShift w z = if w.clipped then gxMu w z / R.H else 0 := by
      simp [gxShift, hz]
    have hc0 : w.coeff z 0 = 1 := by simp [GrowthInput.coeff]
    have hpos := gx_h_pos w
    rw [hzero]
    have hpoly : w.poly z (fun i => w.newSlot z i t) =
        ∑ i : Fin (w.h + 1), w.coeff z i * ∏ j ∈ (Finset.univ : Finset (Fin w.h)).filter
          (fun j => i.val ≤ j.val ∧ j.val < w.h),
            (SKSharp.UpperFlank.normalizedSlot R.H R.W (w.flag j)
              (SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u j) z) t) -
              (if j.val = 0 then (if w.clipped then gxMu w z / R.H else 0) else 0)) := by
      unfold GrowthInput.poly GrowthInput.range
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      exact gx_newSlot_eq w z t j
    rw [hpoly]
    refine (gx_key hpos (fun i => w.coeff z i) hc0
      (fun j => SKSharp.UpperFlank.normalizedSlot R.H R.W (w.flag j)
        (SKSharp.UpperFlank.rawPlanted R.D (R.mark (w.u j) z) t))
      (if w.clipped then gxMu w z / R.H else 0)).trans ?_
    simp only [gxLast, gxCoef, hz, ↓reduceIte, hsh, gx_NRP_eq w z t]
    exact add_comm _ _
  · have hz0 : gxShift w z = 0 := by simp [gxShift, hz]
    simp [GrowthInput.zero, hz, gxLast, gxCoef, hz0]

private theorem gx_suffix_of {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N) (j k : ℕ)
    (hk : 3 * j + 5 ≤ k) (hR : growthData R j) : growthSuffix R k := by
  obtain ⟨hBase, hBlocks⟩ := hR
  obtain ⟨⟨hScales, -⟩, -⟩ := hBase
  obtain ⟨⟨hExp, hChart⟩, -, -, hCoef⟩ := hBlocks
  have hH : 0 < R.H := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hH', -⟩ := hScales
    exact hH'
  show ∀ w : GrowthInput R, _
  intro w
  obtain ⟨hT, hW, -, hCo, -⟩ := hChart w
  have hExpP : ∀ (z : p.T) (t : Sample R.D),
      w.planted z t = w.poly z (fun i => w.newSlot z i t) :=
    fun z t => (hExp w z).2.2.2 t
  have hpos := gx_h_pos w
  have hpj : ∀ x : ℕ, R.price x = (2:ℝ) ^ (x * (R.m + 1) ^ 2) := fun x => rfl
  have hM : 1 ≤ (R.m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hhM : w.h ≤ 2 ^ ((R.m + 1) ^ 2) := by
    have h2 : R.m + 2 ≤ 2 ^ (R.m + 1) := gx_nat_two_pow R.m
    have h3 : 2 ^ (R.m + 1) ≤ 2 ^ ((R.m + 1) ^ 2) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hkind := w.kind
    have h4 : w.h ≤ R.m + 2 := by
      show R.m + w.seed ≤ R.m + 2
      omega
    omega
  have hbd := gx_price_bound ((R.m + 1) ^ 2) j k w.h hM hpos hhM hk
  rw [← hpj j, ← hpj k] at hbd
  have hpjpos : (0:ℝ) < R.price j := SKSharp.Sides.price_pos R.m j
  refine ⟨Fin w.h, inferInstance, fun b => w.h - b.val,
    fun b k => w.u (gxShiftIdx b k), fun b k => w.flag (gxShiftIdx b k),
    fun b => gxCoef w b, fun _ => R.price j + 1, gxLast w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    have := b.isLt
    show 1 ≤ w.h - b.val ∧ w.h - b.val ≤ w.h
    constructor <;> omega
  · intro b k
    exact w.active _
  · intro b
    exact gx_coef_meas w hT hW hCo b
  · intro b
    show (0:ℝ) < R.price j + 1
    linarith
  · intro b
    filter_upwards [hCoef w] with z hz
    exact (gx_abs_coef_le w hH b z).trans (by linarith [hz.1])
  · simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simpa [Fintype.card_fin] using hbd.2
  · exact gx_last_meas w hT hW hCo
  · filter_upwards [hCoef w] with z hz
    exact (gx_abs_last_le w hH z).trans (by linarith [hz.1, hbd.1])
  · exact Filter.Eventually.of_forall (fun z t => gx_pointwise w hExpP z t)

end

public theorem GrowthSuffix : SKSharp.GrowthSuffixStatement := by
  unfold SKSharp.GrowthSuffixStatement SKSharp.GrowthNext
  intro p j
  filter_upwards [Filter.eventually_ge_atTop (3 * j + 5)] with k hk
  exact Filter.Eventually.of_forall (fun N R hR => gx_suffix_of R j k hk hR)

end SKSharp.Short.Proofs
