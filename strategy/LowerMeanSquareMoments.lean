module
public import LowerMeanSquareLimit
public import Power

@[expose] public section

open Set MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup

namespace SKSharp.LowerMeanSquare
noncomputable section
set_option maxHeartbeats 1200000

theorem measureMeanSquare_moment {n : ℕ} (hn : 0 < n) (μ : Paper.ParisiMeasure)
    (β t a : ℝ) (hβ : β ≠ 0) (ht : t < 1) (ha : a ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor a)
    (κ : Paper.Overlap → ℝ) (hκ : Continuous κ) (m : ℕ) :
    let P := vectorMeasureSpinPathLaw (n:=n) μ β t a ht.le
    let S := fun ω : VectorDisorderBrownianSample n × Configuration n =>
      ∫ q, κ q*measureScore μ β t ht.le q ω.1 ∂parisiFreeMeasure μ a
    let G := fun ω : VectorDisorderBrownianSample n × Configuration n =>
      4 * ∫ q, κ q^2*measureBudget μ β t ht.le q ω.1 ∂parisiFreeMeasure μ a
    (∫ ω, ((S ω-(∫ v, S v ∂P))^2)^(m+1) ∂P) ≤
      (1+((m:ℝ)+1)^2)^(m+1)*(∫ ω, G ω^(m+1) ∂P) := by
  let P := vectorMeasureSpinPathLaw (n:=n) μ β t a ht.le
  let S := fun ω : VectorDisorderBrownianSample n × Configuration n =>
    ∫ q, κ q*measureScore μ β t ht.le q ω.1 ∂parisiFreeMeasure μ a
  let G := fun ω : VectorDisorderBrownianSample n × Configuration n =>
    4 * ∫ q, κ q^2*measureBudget μ β t ht.le q ω.1 ∂parisiFreeMeasure μ a
  let c := ∫ ω, S ω ∂P
  let F := fun ω => S ω-c
  have : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability μ β t a ht.le
  let Ω := VectorDisorderBrownianSample n × Configuration n
  have hfst : Measurable (fun z : Paper.Overlap × Ω => z.1) := measurable_fst
  have hdrop : Measurable (fun z : Paper.Overlap × Ω => (z.1,z.2.1)) :=
    hfst.prodMk (measurable_fst.comp measurable_snd)
  have hS : Measurable S := by
    have hc := (measurable_measureScore (n:=n) μ β t ht.le).comp hdrop
    have hm : Measurable (fun z : Paper.Overlap × Ω =>
        κ z.1 * measureScore μ β t ht.le z.1 z.2.1) :=
      (hκ.measurable.comp hfst).mul hc
    exact hm.stronglyMeasurable.integral_prod_left'.measurable
  have hG : Measurable G := by
    have hc := (measurable_measureBudget (n:=n) μ β t ht.le).comp hdrop
    have hm : Measurable (fun z : Paper.Overlap × Ω =>
        κ z.1^2 * measureBudget μ β t ht.le z.1 z.2.1) :=
      ((hκ.measurable.comp hfst).pow_const 2).mul hc
    exact (measurable_const (a := (4:ℝ))).mul hm.stronglyMeasurable.integral_prod_left'.measurable
  obtain ⟨K,hK⟩ := (isCompact_univ.image hκ.norm).bddAbove
  have hKb (q : Paper.Overlap) : ‖κ q‖ ≤ K := hK (mem_image_of_mem _ (mem_univ _))
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hKb zeroOverlap)
  have hSLp : MemLp S ⊤ P := by
    apply MemLp.of_bound hS.aestronglyMeasurable K
    refine .of_forall fun ω => Energy.markedIntegral_bound μ a ha _ _ hK0 (fun q => ?_)
    rw [norm_mul]
    exact (mul_le_mul (hKb _) (measureScore_bound hn μ β t ht.le q ω.1)
      (norm_nonneg _) hK0).trans_eq (mul_one _)
  have hGLp : MemLp G ⊤ P := by
    apply MemLp.of_bound hG.aestronglyMeasurable (4*K^2)
    refine .of_forall fun ω => ?_
    unfold G
    rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    apply mul_le_mul_of_nonneg_left (Energy.markedIntegral_bound μ a ha _ _ (sq_nonneg _) ?_) (by norm_num)
    intro q
    rw [norm_mul,norm_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hKb _) 2)
      (measureBudget_bound hn μ β t ht.le q ω.1) (norm_nonneg _) (sq_nonneg _)).trans_eq (mul_one _)
  have hGN : 0 ≤ᵐ[P] G := .of_forall fun ω =>
    mul_nonneg (by norm_num) (integral_nonneg fun q =>
      mul_nonneg (sq_nonneg _) (measureBudget_nonneg μ β t ht.le q ω.1))
  have hF : MemLp F ⊤ P := hSLp.sub (memLp_const c)
  have h₀ : (∫ ω, F ω ∂P) = 0 := by
    change (∫ ω, S ω-c ∂P) = 0
    rw [integral_sub (hSLp.integrable le_top) (integrable_const _)]
    simp [c]
  have hb := measureMeanSquarePowerVariance hn μ β t a hβ ht ha hμ κ hκ c m
  have hv := measureMeanSquarePowerVariance hn μ β t a hβ ht ha hμ κ hκ c 0
  have h₁ : Var[F; P] ≤ 1 * ∫ ω, G ω ∂P := by
    simpa only [F,S,G,P,Nat.zero_add,pow_one,Nat.cast_zero,zero_add,pow_zero,mul_one,one_pow,one_mul] using hv
  have h₂ : Var[fun ω => F ω^(m+1); P] ≤ ((m:ℝ)+1)^2 * ∫ ω, (F ω^2)^m*G ω ∂P := by
    rw [← integral_const_mul]
    change Var[fun ω => F ω^(m+1); P] ≤ ∫ ω, _ ∂P at hb
    refine hb.trans_eq (integral_congr_ae (.of_forall fun ω => ?_))
    change (((m:ℝ)+1)*F ω^m)^2*G ω = ((m:ℝ)+1)^2*((F ω^2)^m*G ω)
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm m 2,mul_assoc]
  exact Power.twoTests m hF hGLp hGN h₀ zero_le_one (sq_nonneg _) h₁ h₂

end
end SKSharp.LowerMeanSquare
