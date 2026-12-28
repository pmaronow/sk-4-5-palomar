module
public import SKUpper.Definitions.Local.III.Source

@[expose] public section
noncomputable section

open Set
open scoped BigOperators

namespace SKUpper.Marked

open QuantitativePaper

theorem anchorMean_mem_unit (D : Trial) (x : ℝ) : anchorMean D x ∈ Icc (0:ℝ) 1 := by
  unfold anchorMean
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_rfl,zero_le_one⟩
  exact QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) _

theorem extendedMean_mem_unit (D : Trial) (q : Level) : extendedMean D q ∈ Icc (0:ℝ) 1 := by
  classical
  let x : ℝ := q
  let l := sSup (clockAnchors D ∩ Iic x)
  let r := sInf (clockAnchors D ∩ Ici x)
  have hl : l ≤ x := csSup_le ⟨0, by
      have h : 0 ∈ clockAnchors D := by simp [clockAnchors]
      exact ⟨h,q.property.1⟩⟩ (fun _ h => h.2)
  have hr : x ≤ r := le_csInf ⟨1, by
      have h : 1 ∈ clockAnchors D := by simp [clockAnchors]
      exact ⟨h,q.property.2⟩⟩ (fun _ h => h.2)
  change (if x ∈ clockAnchors D then anchorMean D x
    else anchorMean D l + (x-l)/(r-l)*(anchorMean D r-anchorMean D l)) ∈ Icc (0:ℝ) 1
  split_ifs
  · exact anchorMean_mem_unit D _
  have ht : (x-l)/(r-l) ∈ Icc (0:ℝ) 1 := by
    by_cases h : l = r
    · simp [h]
    have hp : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (hl.trans hr) h)
    exact ⟨div_nonneg (sub_nonneg.mpr hl) hp.le,
      (div_le_one hp).mpr (sub_le_sub_right hr l)⟩
  have ha := anchorMean_mem_unit D l
  have hb := anchorMean_mem_unit D r
  have hconv : anchorMean D l + (x-l)/(r-l)*(anchorMean D r-anchorMean D l) =
      (1-(x-l)/(r-l))*anchorMean D l + (x-l)/(r-l)*anchorMean D r := by ring
  rw [hconv]
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) ha.1) (mul_nonneg ht.1 hb.1)
  · calc
      _ ≤ (1-(x-l)/(r-l))*1 + (x-l)/(r-l)*1 :=
        add_le_add (mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left hb.2 ht.1)
      _ = _ := by ring

private theorem comparison_abs_spinSign (b : Bool) : |Paper.spinSign b| = 1 := by
  cases b <;> norm_num [Paper.spinSign]

theorem comparison_abs_overlap_le {n : ℕ} (σ τ : Configuration n) : |overlap n σ τ| ≤ 1 := by
  have hsum : |∑ i, Paper.spinSign (σ i)*Paper.spinSign (τ i)| ≤ (n:ℝ) := by
    calc
      _ ≤ ∑ i, |Paper.spinSign (σ i)*Paper.spinSign (τ i)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by simp [abs_mul]
  rw [overlap, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ))]
  by_cases h : n = 0
  · simp [h]
  · have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    calc
      _ ≤ (1/(n:ℝ))*(n:ℝ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := div_mul_cancel₀ _ hn.ne'

theorem abs_sourcePairTest_le (D : Trial) (color : Fin 2) (z : Level)
    (σ τ : SourceSpin D) :
    |sourcePairTest D color (sourceDefect D) z σ τ| ≤ 2 := by
  have hm := extendedMean_mem_unit D z
  have ha : |extendedMean D z| ≤ 1 := by simpa only [abs_of_nonneg hm.1] using hm.2
  have ho : |sourceRestOverlap D σ τ| ≤ 1 := comparison_abs_overlap_le _ _
  have hd := (abs_sub (sourceRestOverlap D σ τ) (extendedMean D z)).trans (add_le_add ho ha)
  simpa only [sourcePairTest, sourceDefect, sourceProbeFeature, abs_mul, comparison_abs_spinSign,
    one_mul, one_add_one_eq_two] using hd

end SKUpper.Marked
