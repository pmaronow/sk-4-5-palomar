module
public import SKUpper.MarkedAdapters.RankedRecordScoreV5

@[expose] public section
noncomputable section
open Set Filter MeasureTheory FourPapersCommon QuantitativePaper
open scoped BigOperators Classical
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Marked.IncidentSpatial

def expectRankedV5 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) {v k : ℕ}
    (F : Ω → RankedSourceTests v k) : RankedSourceTests v k where
  oldPair i j := ∫ z, (F z).oldPair i j ∂μ
  oldFresh i b := ∫ z, (F z).oldFresh i b ∂μ
  separate a b := ∫ z, (F z).separate a b ∂μ
  same b := ∫ z, (F z).same b ∂μ
  branch b w := ∫ z, (F z).branch b w ∂μ
  independent w := ∫ z, (F z).independent w ∂μ

def scaleRankedV5 {v k : ℕ} (c : ℝ) (F : RankedSourceTests v k) : RankedSourceTests v k where
  oldPair i j := c*F.oldPair i j
  oldFresh i b := c*F.oldFresh i b
  separate a b := c*F.separate a b
  same b := c*F.same b
  branch b w := c*F.branch b w
  independent w := c*F.independent w

theorem rankedSourceEvaluation_scaleV5 (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k)
    (c : ℝ) (F : RankedSourceTests v k) :
    rankedSourceEvaluation D T (scaleRankedV5 c F) = c*rankedSourceEvaluation D T F := by
  have hp (i j : Fin k) : (if i=j then 0 else c*F.oldPair i j) =
      c*(if i=j then 0 else F.oldPair i j) := by by_cases h : i=j <;> simp [h]
  have hs (b) : cdf D (choiceAddress D T b).2*(c*F.same b) = c*(cdf D (choiceAddress D T b).2*F.same b) := by ring
  simp only [rankedSourceEvaluation,scaleRankedV5,hp,hs,integral_const_mul,← Finset.mul_sum]
  ring

private def rankMask (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (F : RankedSourceTests v k)
    (p : AddressChoice v × ℝ) : ℝ :=
  if (choiceAddress D T p.1).2 < freeQuantile D p.2 then F.branch p.1 p.2 else 0

structure JointRankIntegrableV5 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (D : Trial)
    {v k : ℕ} (T : MarkedSkeleton v k) (F : Ω → RankedSourceTests v k) : Prop where
  oldPair : ∀ i j, Integrable (fun z => (F z).oldPair i j) μ
  oldFresh : ∀ i, Integrable (fun p : Ω × AddressChoice v => (F p.1).oldFresh i p.2) (μ.prod (addressRankMeasure D T))
  separate : Integrable (fun p : Ω × (AddressChoice v × AddressChoice v) => (F p.1).separate p.2.1 p.2.2)
    (μ.prod ((addressRankMeasure D T).prod (addressRankMeasure D T)))
  same : Integrable (fun p : Ω × AddressChoice v => cdf D (choiceAddress D T p.2).2*(F p.1).same p.2)
    (μ.prod (addressRankMeasure D T))
  branch : Integrable (fun p : Ω × (AddressChoice v × ℝ) =>
      if (choiceAddress D T p.2.1).2 < freeQuantile D p.2.2 then (F p.1).branch p.2.1 p.2.2 else 0)
    (μ.prod ((addressRankMeasure D T).prod (freeRanks D.s)))
  independent : Integrable (fun p : Ω × ℝ => (F p.1).independent p.2) (μ.prod (freeRanks D.s))

private theorem branch_iterated (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (F : RankedSourceTests v k)
    (h : Integrable (rankMask D T F) ((addressRankMeasure D T).prod (freeRanks D.s))) :
    (∫ a, ∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F.branch a w ∂freeRanks D.s ∂addressRankMeasure D T) =
      ∫ p, rankMask D T F p ∂(addressRankMeasure D T).prod (freeRanks D.s) := by
  let := freeRanks_finite D
  let := finite_addressRankMeasure D T
  rw [integral_prod _ h]
  apply integral_congr_ae
  exact .of_forall fun a => by
    have hm : MeasurableSet {w | (choiceAddress D T a).2 < freeQuantile D w} :=
      measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
    exact (integral_indicator (f := F.branch a) (μ := freeRanks D.s) hm).symm

theorem integral_rankedSourceEvaluationV5 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (F : Ω → RankedSourceTests v k)
    (h : JointRankIntegrableV5 μ D T F) :
    Integrable (fun z => rankedSourceEvaluation D T (F z)) μ ∧
      (∫ z, rankedSourceEvaluation D T (F z) ∂μ) = rankedSourceEvaluation D T (expectRankedV5 μ F) := by
  let ω := addressRankMeasure D T
  let τ := freeRanks D.s
  let := finite_addressRankMeasure D T
  let := freeRanks_finite D
  let old := fun i j z => if i=j then 0 else (F z).oldPair i j
  let sep := fun z (p : AddressChoice v × AddressChoice v) => (F z).separate p.1 p.2
  let same := fun z a => cdf D (choiceAddress D T a).2*(F z).same a
  let branch := fun z => rankMask D T (F z)
  have hold i j : Integrable (old i j) μ := by by_cases e : i=j <;> simp [old,e,h.oldPair]
  have h₀ i : Integrable (fun z => ∑ j, old i j z) μ := integrable_finsetSum _ (fun j _ => hold i j)
  have h₁ : Integrable (fun z => ∑ i, ∑ j, old i j z) μ := integrable_finsetSum _ (fun i _ => h₀ i)
  have h₂ : Integrable (fun z => 2*(∑ i, ∫ a, (F z).oldFresh i a ∂ω)) μ :=
    (integrable_finsetSum _ (fun i _ => (h.oldFresh i).integral_prod_left)).const_mul _
  have h₃ : Integrable (fun z => ∫ p, sep z p ∂ω.prod ω) μ := h.separate.integral_prod_left
  have h₄ : Integrable (fun z => ∫ b, same z b ∂ω) μ := h.same.integral_prod_left
  have h₅ : Integrable (fun z => ∫ p, branch z p ∂ω.prod τ) μ := h.branch.integral_prod_left
  have h₆ : Integrable (fun z => D.s*(∫ w, (F z).independent w ∂τ)) μ := h.independent.integral_prod_left.const_mul _
  let flat := fun z => (∑ i, ∑ j, old i j z) - 2*(∑ i, ∫ a, (F z).oldFresh i a ∂ω) +
    (∫ p, sep z p ∂ω.prod ω) + (∫ b, same z b ∂ω) + (∫ p, branch z p ∂ω.prod τ) + D.s*(∫ w, (F z).independent w ∂τ)
  have hflat : (fun z => rankedSourceEvaluation D T (F z)) =ᵐ[μ] flat := by
    filter_upwards [h.separate.prod_right_ae,h.branch.prod_right_ae] with z hs hb
    simp only [rankedSourceEvaluation]
    rw [branch_iterated D T (F z) hb,← integral_prod _ hs]
  have hflatInt := ((((h₁.sub h₂).add h₃).add h₄).add h₅).add h₆
  refine ⟨hflatInt.congr hflat.symm,?_⟩
  rw [integral_congr_ae hflat]
  have ho i j : (∫ z, old i j z ∂μ) = if i=j then 0 else (expectRankedV5 μ F).oldPair i j := by
    by_cases e : i=j <;> simp [old,e,expectRankedV5]
  have hf i := integral_integral_swap (f := fun z a => (F z).oldFresh i a) (h.oldFresh i)
  have hs := integral_integral_swap (f := sep) h.separate
  have hb := integral_integral_swap (f := branch) h.branch
  have hsm := integral_integral_swap (f := same) h.same
  have hi := integral_integral_swap (f := fun z w => (F z).independent w) h.independent
  have hs' : Integrable (fun p : AddressChoice v × AddressChoice v => (expectRankedV5 μ F).separate p.1 p.2) (ω.prod ω) :=
    h.separate.integral_prod_right
  have hmask p : rankMask D T (expectRankedV5 μ F) p = ∫ z, branch z p ∂μ := by
    by_cases e : (choiceAddress D T p.1).2 < freeQuantile D p.2 <;> simp [rankMask,branch,e,expectRankedV5]
  have hb' : Integrable (rankMask D T (expectRankedV5 μ F)) (ω.prod τ) := by
    exact h.branch.integral_prod_right.congr (.of_forall fun p => (hmask p).symm)
  have l₆ := integral_add ((((h₁.sub h₂).add h₃).add h₄).add h₅) h₆
  have l₅ := integral_add (((h₁.sub h₂).add h₃).add h₄) h₅
  have l₄ := integral_add ((h₁.sub h₂).add h₃) h₄
  have l₃ := integral_add (h₁.sub h₂) h₃
  have l₂ := integral_sub h₁ h₂
  simp only [Pi.add_apply,Pi.sub_apply] at l₆ l₅ l₄ l₃ l₂
  unfold flat
  rw [l₆, l₅, l₄, l₃, l₂]
  rw [integral_finsetSum _ (fun i _ => h₀ i)]
  simp_rw [integral_finsetSum _ (fun j _ => hold _ j),ho]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => (h.oldFresh i).integral_prod_left),integral_const_mul]
  simp_rw [hf]
  rw [hs,hb,hsm,hi]
  simp only [rankedSourceEvaluation]
  rw [branch_iterated D T (expectRankedV5 μ F) hb',← integral_prod _ hs']
  rw [funext hmask]
  simp only [sep,same,branch,expectRankedV5,integral_const_mul]
  rfl

end SKUpper.Marked.IncidentSpatial
