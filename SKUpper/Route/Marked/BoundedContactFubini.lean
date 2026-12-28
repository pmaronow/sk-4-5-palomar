module
public import SKUpper.MarkedAdapters.RankedRecordFubiniV5
public import SKUpper.MarkedAdapters.RankedRecordScoreV5

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat
open SKUpper.Marked SKUpper.Marked.IncidentSpatial

private theorem prod_unit {a b : ℝ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 := by
  rw [norm_mul]
  simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one

theorem boundedContactFubini {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (W : Ω → ℝ) (hW : Measurable W)
    (K : ℝ) (hbound : ∀ z, ‖W z‖ ≤ K)
    (f : Fin k → Ω → ℝ) (hf : ∀ l, Measurable (f l)) (hfu : ∀ l z, ‖f l z‖ ≤ 1)
    (conditional : Ω → TreeAddress v → ℝ) (future : Ω → TreeAddress v → Level → ℝ)
    (hM : Measurable (fun p : Ω × AddressChoice v => conditional p.1 (choiceAddress D T p.2)))
    (hMu : ∀ p : Ω × AddressChoice v, ‖conditional p.1 (choiceAddress D T p.2)‖ ≤ 1)
    (hJ : Measurable (fun p : Ω × (AddressChoice v × ℝ) =>
        future p.1 (choiceAddress D T p.2.1) (freeQuantile D p.2.2)))
    (hJu : ∀ p : Ω × (AddressChoice v × ℝ), (choiceAddress D T p.2.1).2 < freeQuantile D p.2.2 →
      ‖future p.1 (choiceAddress D T p.2.1) (freeQuantile D p.2.2)‖ ≤ 1) :
    JointRankIntegrableV5 μ D T (fun z => scaleRankedV5 (W z)
      (rankedRecordSlotsV5 D T (fun l => f l z) (conditional z) (future z))) := by
  let ω := addressRankMeasure D T
  let τ := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D T
  let _ : IsFiniteMeasure τ := SKUpper.Marked.freeRanks_finite D
  let A := choiceAddress D T
  let Q := freeQuantile D
  let M := fun p : Ω × AddressChoice v => conditional p.1 (A p.2)
  let J := fun p : Ω × (AddressChoice v × ℝ) => future p.1 (A p.2.1) (Q p.2.2)
  let C := fun b : AddressChoice v => cdf D (A b).2
  have hA : Measurable A := measurable_choiceAddress D T
  have hQ : Measurable Q := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hC : Measurable C := (Paper.parisiCDF_monotone D.profile.val).measurable.comp
    (measurable_subtype_coe.comp hA.snd)
  have hCu b : ‖C b‖ ≤ 1 := by
    change |cdf D (A b).2| ≤ 1
    have hu : 0 ≤ cdf D (A b).2 := Paper.parisiCDF_nonneg _ _
    rw [abs_of_nonneg hu]
    exact Paper.parisiCDF_le_one _ _
  have weighted {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (π : X → Ω)
      (hπ : Measurable π) (g : X → ℝ) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
      Integrable (fun p => W (π p)*g p) ν := by
    apply Integrable.of_bound ((hW.comp hπ).mul hg).aestronglyMeasurable K
    exact .of_forall fun p => by
      change ‖W (π p)*g p‖ ≤ K
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)).trans ((mul_one _).le.trans (hbound _))
  constructor
  · intro j l
    exact weighted μ id measurable_id _ ((hf j).mul (hf l)) (fun z => prod_unit (hfu j z) (hfu l z))
  · intro l
    exact weighted (μ.prod ω) Prod.fst measurable_fst _ (((hf l).comp measurable_fst).mul hM)
      (fun z => prod_unit (hfu l z.1) (hMu z))
  · exact weighted (μ.prod (ω.prod ω)) Prod.fst measurable_fst _
      ((hM.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hM.comp (measurable_fst.prodMk measurable_snd.snd)))
      (fun p => prod_unit (hMu (p.1,p.2.1)) (hMu (p.1,p.2.2)))
  · have hm := weighted (μ.prod ω) Prod.fst measurable_fst _
      ((hC.comp measurable_snd).mul (hM.pow_const 2))
      (fun p => prod_unit (hCu p.2) (by simpa [pow_two] using prod_unit (hMu p) (hMu p)))
    convert hm using 1
    funext p
    change C p.2*(W p.1*(M p)^2) = W p.1*(C p.2*(M p)^2)
    ring
  · let U := fun p : Ω × ((AddressChoice v) × ℝ) => if (A p.2.1).2 < Q p.2.2 then J p else 0
    have hU : Measurable U := Measurable.ite
      (measurableSet_lt (hA.comp measurable_snd.fst).snd (hQ.comp measurable_snd.snd)) hJ measurable_const
    have hUu p : ‖U p‖ ≤ 1 := by
      by_cases h : (A p.2.1).2 < Q p.2.2
      · simpa only [U,ite_eq_left h] using hJu p h
      · simp [U,h]
    have hm := weighted (μ.prod (ω.prod τ)) Prod.fst measurable_fst U hU hUu
    convert hm using 1
    funext p
    change (if (A p.2.1).2 < Q p.2.2 then W p.1*J p else 0) = W p.1*U p
    by_cases h : (A p.2.1).2 < Q p.2.2 <;> simp [U,h]
  · change Integrable (fun p : Ω × ℝ => W p.1*0) (μ.prod τ)
    simp

end SKUpper.Route.MarkedHeat
