module
public import HeatCubicPrefixCauchy
public import HeatCubicSubsetEnvelope

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving

variable {I X : Type} {k : ℕ} (D : Trial)

theorem armSpin_eq_prefix (S R : Spine X) (hN : (S.concat R).labels.Nodup)
    (T : Fin k → CompactTree X) (j : Fin k) (ζ : SideOutcome D.N (S.concat R))
    (v : ForkChild D (T j)) (x : X) (hx : activeChild T x=some j ∨ x∈S.labels) :
    armSpin D (S.concat R) T j ζ v x=armSpin D S T j (sidePrefix S R ζ) v x := by
  unfold armSpin
  by_cases h : activeChild T x=some j
  · rw [ite_eq_left h,ite_eq_left h]
  · rw [ite_eq_right h,ite_eq_right h]
    exact S.sideSpin_eq_prefix D R hN ζ (hx.resolve_left h)

theorem armProduct_eq_prefix (S R : Spine X) (hN : (S.concat R).labels.Nodup)
    (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X)
    (F : I → Configuration D.N → Configuration D.N → ℝ) (j : Fin k)
    (hJ : ∀ i∈armPairSet T A a b j,
      (activeChild T (a i)=some j ∨ a i∈S.labels) ∧ (activeChild T (b i)=some j ∨ b i∈S.labels))
    (ζ : SideOutcome D.N (S.concat R)) :
    armProduct D (S.concat R) T A a b F j ζ=armProduct D S T A a b F j (sidePrefix S R ζ) := by
  funext v
  unfold armProduct
  apply Finset.prod_congr rfl
  intro i hi
  obtain ⟨ha,hb⟩ := hJ i hi
  rw [armSpin_eq_prefix D S R hN T j ζ v _ ha,armSpin_eq_prefix D S R hN T j ζ v _ hb]

set_option maxHeartbeats 1700000 in
theorem sideArmEnergy_prefix (S R : Spine X) {u : Level}
    (hS : S.ordered u) (hR : (S.concat R).ordered u)
    (T : CompactTree X) (F : SideOutcome D.N S → ForkChild D T → ℝ) (v : Level) :
    sideArmEnergy D T F (trialSideMass D S) v =
      sideArmEnergy D T (fun ζ => F (sidePrefix S R ζ)) (trialSideMass D (S.concat R)) v := by
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := forestOutcomeSingleton (S := Configuration D.N) (S.concat R).sideShape
  let G (ζ : SideOutcome D.N S) := compactArm D v T (fun z => (F ζ z)^2)
  let _ := S.trialSideKernel_markov D
  let _ := (S.concat R).trialSideKernel_markov D
  let r (ζ : SideOutcome D.N S) (ω : Sample D) := trialSideMass D S ζ ω*G ζ ω
  let s (ζ : SideOutcome D.N (S.concat R)) (ω : Sample D) :=
    trialSideMass D (S.concat R) ζ ω*G (sidePrefix S R ζ) ω
  change (∑ ζ,∫ ω,r ζ ω ∂P)=∑ ζ,∫ ω,s ζ ω ∂P
  have hr (ζ : SideOutcome D.N S) : Integrable (r ζ) P := by
    have hW : MemLp (trialSideMass D S ζ) ⊤ P := by
      simpa only [mul_one] using (sideWeighted_memLp D S ζ (S.cut u) u hS le_rfl 1).2
    exact (hW.fun_mul (r := ⊤) (armProjection_memLp D v _ _ _)).integrable le_top
  have hs (ζ : SideOutcome D.N (S.concat R)) : Integrable (s ζ) P := by
    have hW : MemLp (trialSideMass D (S.concat R) ζ) ⊤ P := by
      simpa only [mul_one] using (sideWeighted_memLp D (S.concat R) ζ ((S.concat R).cut u) u hR le_rfl 1).2
    exact (hW.fun_mul (r := ⊤) (armProjection_memLp D v _ _ _)).integrable le_top
  rw [←integral_finsetSum _ (fun ζ _ => hr ζ),←integral_finsetSum _ (fun ζ _ => hs ζ)]
  apply integral_congr_ae (.of_forall fun ω => ?_)
  have h : (∫ ζ,G ζ ω ∂S.trialSideKernel D ω)=
      ∫ ζ,G (sidePrefix S R ζ) ω ∂(S.concat R).trialSideKernel D ω := by
    rw [←trialSideKernel_map_prefix D S R ω,
      integral_map (sidePrefix_measurable S R).aemeasurable
        (measurable_of_finite (fun ζ => G ζ ω)).aestronglyMeasurable]
  rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite] at h
  exact h

end
end SKSharp.Heat.Cubic
