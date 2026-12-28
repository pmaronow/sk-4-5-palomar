module
public import HeatCubicPrefixTests

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

variable {I X : Type} {k : ℕ} (D : Trial)

set_option maxHeartbeats 1700000 in
theorem forkIncrementSum_prefix_pointwise (S R : Spine X) {u p q : Level}
    (hS : S.ordered u) (hR : (S.concat R).ordered u) (hN : (S.concat R).labels.Nodup)
    (T : Fin k → CompactTree X) (A : Finset I) (a b : I → X)
    (F : I → Configuration D.N → Configuration D.N → ℝ)
    (H : SideOutcome D.N (S.concat R) → ℝ)
    (B J : Finset (Fin k)) {i j : Fin k} (hi : i∈J) (hj : j∈J) (hne : i≠j)
    (hJ : ∀ l∈J,∀ r∈armPairSet T A a b l,
      (activeChild T (a r)=some l ∨ a r∈S.labels) ∧ (activeChild T (b r)=some l ∨ b r∈S.labels))
    {C E : ℝ} (hC : 0≤C) (hE : 0≤E) (hH : ∀ ζ,|H ζ|≤C)
    (hRest : ∀ ζ,∀ᵐ ω ∂physicalLaw D,|remainingIncrement B J i j
      (fun l => compactArm D q (T l) (armProduct D (S.concat R) T A a b F l ζ))
      (fun l => compactArm D p (T l) (armProduct D (S.concat R) T A a b F l ζ)) ω|≤E) :
    |forkIncrementSum D (S.concat R) T (armProduct D (S.concat R) T A a b F) H B J p q| ≤
      (C*E)*∑ ζ,Real.sqrt (armEnergy D (trialSideMass D S ζ) (T i) (armProduct D S T A a b F i ζ) p q)*
        Real.sqrt (armEnergy D (trialSideMass D S ζ) (T j) (armProduct D S T A a b F j ζ) p q) := by
  let V (ζ : SideOutcome D.N (S.concat R)) (l : Fin k) :=
    compactArm D q (T l) (armProduct D (S.concat R) T A a b F l ζ)
  let U (ζ : SideOutcome D.N (S.concat R)) (l : Fin k) :=
    compactArm D p (T l) (armProduct D (S.concat R) T A a b F l ζ)
  let Δ (l : Fin k) (ζ : SideOutcome D.N S) (ω : Sample D) :=
    compactArm D q (T l) (armProduct D S T A a b F l ζ) ω-
      compactArm D p (T l) (armProduct D S T A a b F l ζ) ω
  let K (ζ : SideOutcome D.N (S.concat R)) (ω : Sample D) :=
    H ζ*remainingIncrement B J i j (V ζ) (U ζ) ω
  have hΔ (l : Fin k) (ζ : SideOutcome D.N S) : MemLp (Δ l ζ) ⊤ (physicalLaw D) :=
    (armProjection_memLp D q _ _ _).sub (armProjection_memLp D p _ _ _)
  have hK (ζ : SideOutcome D.N (S.concat R)) : ∀ᵐ ω ∂physicalLaw D,|K ζ ω|≤C*E := by
    filter_upwards [hRest ζ] with ω hω
    unfold K
    rw [abs_mul]
    exact mul_le_mul (hH ζ) hω (abs_nonneg _) hC
  have e (l : Fin k) (hl : l∈J) (ζ : SideOutcome D.N (S.concat R)) (ω : Sample D) :
      V ζ l ω-U ζ l ω=Δ l (sidePrefix S R ζ) ω := by
    unfold V U Δ
    rw [armProduct_eq_prefix D S R hN T A a b F l (hJ l hl) ζ]
  have h := prefix_increment_cauchy D S R hR hS (Δ i) (Δ j) (hΔ i) (hΔ j) K (mul_nonneg hC hE) hK
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  unfold forkIncrementSum
  apply Finset.sum_congr rfl
  intro ζ _
  apply integral_congr_ae (.of_forall fun ω => ?_)
  change trialSideMass D (S.concat R) ζ ω*H ζ*incrementProduct B J (V ζ) (U ζ) ω =
    trialSideMass D (S.concat R) ζ ω*K ζ ω*(Δ i (sidePrefix S R ζ) ω*Δ j (sidePrefix S R ζ) ω)
  rw [incrementProduct_split_two B J hi hj hne (V ζ) (U ζ),e i hi,e j hj]
  unfold K
  ring

end
end SKSharp.Heat.Cubic
