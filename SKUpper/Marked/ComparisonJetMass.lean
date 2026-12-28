module
public import SKUpper.Marked.GenealogyRanks
public import SKUpper.Definitions.Local.III.Source

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SKUpper.Marked

theorem addressedAppend_arity_bounds {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H) :
    k ≤ A.arity ∧ A.arity ≤ k+2 := by
  constructor
  · simpa using Fintype.card_le_of_injective A.keep.spin A.keep.spin_injective
  · let f : Fin k ⊕ Fin 2 → Fin A.arity := Sum.elim A.keep.spin
      (fun i => if i = 0 then A.first else A.second)
    have hf : Function.Surjective f := by
      intro i
      rcases A.exhaustive i with ⟨j,rfl⟩ | rfl | rfl
      · exact ⟨.inl j,rfl⟩
      · exact ⟨.inr 0,by simp [f]⟩
      · exact ⟨.inr 1,by simp [f]⟩
    simpa using Fintype.card_le_of_surjective f hf

theorem finite_addressRankMeasure {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    IsFiniteMeasure (addressRankMeasure D T) := by
  let _ : IsFiniteMeasure (freeMeasure D) := by
    change IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s)
    infer_instance
  have hfin : IsFiniteMeasure (addressMeasure D T) := by
    unfold addressMeasure
    letI : ∀ i : Fin (v+1), IsFiniteMeasure
        (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i) +
          ((freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))).map (fun q => (i,q))) :=
      fun i => by
        letI : IsFiniteMeasure (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i)) :=
          Measure.smul_finite _ ENNReal.ofReal_ne_top
        infer_instance
    infer_instance
  refine ⟨?_⟩
  have hmap := addressRankMeasure_map D T
  have hu := hfin.measure_univ_lt_top
  rw [← hmap, Measure.map_apply (measurable_choiceAddress D T) MeasurableSet.univ,
    preimage_univ] at hu
  exact hu

theorem addressRankMeasure_real_univ_le {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (hk : 0 < k) : (addressRankMeasure D T).real univ ≤ (k : ℝ) := by
  have h := (addressMass D v k T hk).2
  simp only [measureReal_def] at h ⊢
  rw [← addressRankMeasure_map D T, Measure.map_apply (measurable_choiceAddress D T)
    MeasurableSet.univ, preimage_univ] at h
  rw [h]
  linarith [D.floorRange.1]

theorem freeRanks_finite (D : Trial) : IsFiniteMeasure (freeRanks D.s) := by
  refine ⟨?_⟩
  rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

theorem freeRanks_real_univ_le (D : Trial) : (freeRanks D.s).real univ ≤ 1 := by
  rw [measureReal_def, freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  linarith [D.floorRange.1]

private theorem comparison_abs_integral_le {α : Type} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {M V : ℝ}
    (hM : 0 ≤ M) (hV : μ.real univ ≤ V) (hf : ∀ x, |f x| ≤ M) :
    |∫ x, f x ∂μ| ≤ M * V := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := M)
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hf x)
  exact (by simpa only [Real.norm_eq_abs] using h : |∫ x, f x ∂μ| ≤ M * μ.real univ).trans
    (mul_le_mul_of_nonneg_left hV hM)

set_option maxHeartbeats 700000 in

theorem abs_rankedSourceEvaluation_le {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (hk : 0 < k) (F : RankedSourceTests v k) (M : ℝ) (hM : 0 ≤ M)
    (hOld : ∀ i j, |F.oldPair i j| ≤ M)
    (hOldFresh : ∀ i b, |F.oldFresh i b| ≤ M)
    (hSeparate : ∀ a b, |F.separate a b| ≤ M)
    (hSame : ∀ b, |F.same b| ≤ M)
    (hBranch : ∀ b w, |F.branch b w| ≤ M)
    (hIndep : ∀ w, |F.independent w| ≤ M) :
    |rankedSourceEvaluation D T F| ≤ (4*(k:ℝ)^2+2*(k:ℝ)+1)*M := by
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D T
  let _ : IsFiniteMeasure ν := freeRanks_finite D
  have hω : ω.real univ ≤ (k:ℝ) := addressRankMeasure_real_univ_le D T hk
  have hν : ν.real univ ≤ 1 := freeRanks_real_univ_le D
  have hOld' :
      |∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else F.oldPair i j| ≤ (k:ℝ)*((k:ℝ)*M) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : Fin k, (k:ℝ)*M := by
        apply Finset.sum_le_sum
        intro i _
        refine (Finset.abs_sum_le_sum_abs ..).trans ?_
        calc
          _ ≤ ∑ _ : Fin k, M := by
            apply Finset.sum_le_sum
            intro j _
            by_cases h : i = j <;> simp [h, hM, hOld]
          _ = _ := by simp [nsmul_eq_mul]
      _ = _ := by simp [nsmul_eq_mul]
  have hOldFresh' : |2*(∑ i : Fin k, ∫ a, F.oldFresh i a ∂ω)| ≤ 2*((k:ℝ)*(M*k)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ _ : Fin k, M*k :=
        Finset.sum_le_sum fun i _ => comparison_abs_integral_le hM hω (hOldFresh i)
      _ = _ := by simp [nsmul_eq_mul]
  have hSeparate' : |∫ a, (∫ b, F.separate a b ∂ω) ∂ω| ≤ M*k*k :=
    comparison_abs_integral_le (by positivity) hω (fun a =>
      comparison_abs_integral_le hM hω (hSeparate a))
  have hSame' : |∫ a, cdf D (choiceAddress D T a).2 * F.same a ∂ω| ≤ M*k := by
    apply comparison_abs_integral_le hM hω
    intro a
    rw [abs_mul, abs_of_nonneg (show 0 ≤ cdf D _ from Paper.parisiCDF_nonneg _ _)]
    calc
      _ ≤ 1*M := mul_le_mul (Paper.parisiCDF_le_one _ _) (hSame a) (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hBranch' : |∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F.branch a w ∂ν) ∂ω|
      ≤ M*k := by
    apply comparison_abs_integral_le hM hω
    intro a
    have hb : (ν.restrict {w | (choiceAddress D T a).2 < freeQuantile D w}).real univ ≤ 1 :=
      by rw [measureReal_restrict_apply_univ]; exact (measureReal_mono (subset_univ _)).trans hν
    simpa only [mul_one] using comparison_abs_integral_le hM hb (hBranch a)
  have hIndep' : |D.s * ∫ w, F.independent w ∂ν| ≤ M := by
    rw [abs_mul, abs_of_pos D.floorRange.1]
    have h := comparison_abs_integral_le hM hν hIndep
    rw [mul_one] at h
    calc
      _ ≤ 1*M := mul_le_mul (D.floorRange.2.trans (by norm_num)) h
        (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have triangle (o a b c d e : ℝ) :
      |o-a+b+c+d+e| ≤ |o|+|a|+|b|+|c|+|d|+|e| := by
    have h₁ := abs_sub o a
    have h₂ := abs_add_le (o-a) b
    have h₃ := abs_add_le (o-a+b) c
    have h₄ := abs_add_le (o-a+b+c) d
    have h₅ := abs_add_le (o-a+b+c+d) e
    linarith
  unfold rankedSourceEvaluation
  dsimp only
  refine (triangle _ _ _ _ _ _).trans ?_
  apply (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hOld' hOldFresh') hSeparate') hSame') hBranch') hIndep').trans
  ring_nf
  rfl

end SKUpper.Marked
