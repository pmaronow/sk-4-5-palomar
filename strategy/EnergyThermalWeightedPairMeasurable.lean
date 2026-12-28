module
public import EnergyThermalWeightedPairing

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

open Thermal
set_option maxHeartbeats 825000
set_option backward.isDefEq.respectTransparency false

theorem weightedPathPair_bound (D : Trial) (p : Level) {H : Sample D → ℝ}
    {K B : ℝ} (hK : 0 ≤ K) (hHb : ∀ᵐ ω ∂physicalLaw D, ‖H ω‖ ≤ K)
    {F : Path.Point D → ℝ} (hFb : ∀ ω, |F ω| ≤ B) :
    |weightedPathPair D p H F| ≤ 2*K*B := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hHb' : ∀ᵐ (ω : Path.Point D) ∂Path.law D, ‖H ω‖ ≤ K := hHb
  have hB : ∀ᵐ (ω : Path.Point D) ∂Path.law D, ‖H ω*longitudinalResidual D p ω*F ω‖ ≤ 2*K*B := by
    filter_upwards [hHb'] with ω hω
    rw [norm_mul,norm_mul,Real.norm_eq_abs (F ω),Real.norm_eq_abs (longitudinalResidual D p ω)]
    exact (mul_le_mul (mul_le_mul hω (directionBound D p p ω) (abs_nonneg _) hK) (hFb ω) (abs_nonneg _)
      (mul_nonneg hK (by norm_num))).trans_eq (by ring)
  have h := norm_integral_le_of_norm_le_const hB
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one,weightedPathPair] using h

theorem weightedPathPair_continuous {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y] (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) {H : Sample D → ℝ} {K B : ℝ} (hK : 0 ≤ K) (hHb : ∀ᵐ ω ∂physicalLaw D, ‖H ω‖ ≤ K)
    (hH : MemLp (fun ω : Path.Point D => H ω) ⊤ (Path.law D))
    {F : Y → Path.Point D → ℝ} (hf : ∀ y, MemLp (F y) ⊤ (Path.law D))
    (hFb : ∀ y ω, |F y ω| ≤ B) (hFc : ∀ ω, Continuous (fun y => F y ω)) :
    Continuous (fun y => weightedPathPair D p H (F y)) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  let f (y : Y) (ω : Path.Point D) := H ω*longitudinalResidual D p ω*F y ω
  apply continuous_of_dominated (μ:=Path.law D) (F:=f) (bound:=fun _ => 2*K*B)
  · intro y
    have hHP : MemLp (fun ω : Path.Point D => H ω*longitudinalResidual D p ω) ⊤ (Path.law D) :=
      hH.fun_mul (directionMemLp hN ht p p ⊤)
    have hP : MemLp (f y) ⊤ (Path.law D) := hHP.fun_mul (hf y)
    exact hP.aestronglyMeasurable
  · intro y
    have hHb' : ∀ᵐ (ω : Path.Point D) ∂Path.law D, ‖H ω‖ ≤ K := hHb
    filter_upwards [hHb'] with ω hω
    unfold f
    rw [norm_mul,norm_mul,Real.norm_eq_abs (F y ω),Real.norm_eq_abs (longitudinalResidual D p ω)]
    exact (mul_le_mul (mul_le_mul hω (directionBound D p p ω) (abs_nonneg _) hK) (hFb y ω) (abs_nonneg _)
      (mul_nonneg hK (by norm_num))).trans_eq (by ring)
  · exact integrable_const _
  · exact .of_forall fun ω => (hFc ω).const_mul _

theorem weightedLater_components (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (p : Level) {H : Sample D → ℝ} {K : ℝ} (hK : 0 ≤ K) (hHb : ∀ᵐ ω ∂physicalLaw D, ‖H ω‖ ≤ K)
    (hH : MemLp (fun ω : Path.Point D => H ω) ⊤ (Path.law D)) :
    Continuous (fun q : Level => weightedLaterCov D p q H) ∧
      Continuous (fun q : Level => weightedLaterResidual D p q H) ∧
      Continuous (fun z : Level × Level => weightedLaterProjected D p z.1 z.2 H) := by
  refine ⟨weightedPathPair_continuous D hN ht p hK hHb hH (F:=planted D)
    (planted_memLp_top D hN ht) (planted_abs_le D) (planted_continuous_levels D),?_,?_⟩
  · refine weightedPathPair_continuous D hN ht p hK hHb hH (F:=longitudinalResidual D)
      (fun q => directionMemLp hN ht q q ⊤) (fun q => directionBound D q q) ?_
    intro ω
    have h : Continuous (fun q : Level => (q,q)) := continuous_id.prodMk continuous_id
    have h₁ := (direction_continuous D ω).comp h
    change Continuous (fun q : Level => direction D q q ω)
    exact h₁
  · refine weightedPathPair_continuous D hN ht p hK hHb hH
      (F:=fun z : Level × Level => fun ω => longitudinalResidual D z.1 ω - direction D z.1 z.2 ω)
      (fun z => (directionMemLp hN ht z.1 z.1 ⊤).sub (directionMemLp hN ht z.1 z.2 ⊤))
      (fun z ω => (abs_sub _ _).trans ((add_le_add (directionBound D z.1 z.1 ω)
        (directionBound D z.1 z.2 ω)).trans_eq (by norm_num : (2:ℝ)+2=4))) ?_
    intro ω
    have hz : Continuous (fun z : Level × Level => (z.1,z.1)) := continuous_fst.prodMk continuous_fst
    have h₁ := (direction_continuous D ω).comp hz
    have h₂ := h₁.sub (direction_continuous D ω)
    change Continuous (fun z : Level × Level => direction D z.1 z.1 ω-direction D z.1 z.2 ω)
    exact h₂

end
end SKSharp.Energy
