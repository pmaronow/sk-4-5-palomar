module
public import HeatCubicActualChange

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving

variable {I X : Type} {k : ℕ}

def remainingIncrement {Ω : Type*} (S J : Finset I) (i j : I) (V U : I → Ω → ℝ) (z : Ω) : ℝ :=
  (∏ a ∈ (J.erase i).erase j,(V a z-U a z))*(∏ a ∈ S\J,U a z)

theorem incrementProduct_split_two {Ω : Type*} (S J : Finset I) {i j : I} (hi : i∈J) (hj : j∈J)
    (hne : i≠j) (V U : I → Ω → ℝ) (z : Ω) :
    incrementProduct S J V U z =
      (V i z-U i z)*(V j z-U j z)*remainingIncrement S J i j V U z := by
  have hj' : j∈J.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne,hj⟩
  unfold incrementProduct remainingIncrement
  rw [← Finset.mul_prod_erase J (fun a => V a z-U a z) hi,
    ← Finset.mul_prod_erase (J.erase i) (fun a => V a z-U a z) hj']
  ring

theorem incrementSubset_abs_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (S J : Finset I) {i j : I} (hi : i∈J) (hj : j∈J) (hne : i≠j)
    (V U : I → Ω → ℝ) {W H : Ω → ℝ} (hW : MemLp W ⊤ P) (hW₀ : 0 ≤ᵐ[P] W)
    (hV : ∀ a,MemLp (V a) ⊤ P) (hU : ∀ a,MemLp (U a) ⊤ P)
    {C A : ℝ} (hC : 0≤C) (hA : 0≤A)
    (hH : ∀ᵐ z ∂P,|H z|≤C) (hRest : ∀ᵐ z ∂P,|remainingIncrement S J i j V U z|≤A) :
    |∫ z,W z*H z*incrementProduct S J V U z ∂P| ≤
      (C*A)*(Real.sqrt (∫ z,W z*(V i z-U i z)^2 ∂P)*Real.sqrt (∫ z,W z*(V j z-U j z)^2 ∂P)) := by
  simp_rw [incrementProduct_split_two S J hi hj hne V U]
  exact abs_integral_le_integral_abs.trans
    (weighted_increment_cauchy hW hW₀ ((hV i).sub (hU i)) ((hV j).sub (hU j)) hC hA hH hRest)

variable (D : Trial)

def forkIncrementSum (S : Spine X) (T : Fin k → CompactTree X)
    (F : ∀ j,SideOutcome D.N S → ForkChild D (T j) → ℝ)
    (H : SideOutcome D.N S → ℝ) (B J : Finset (Fin k)) (p p' : Level) : ℝ :=
  ∑ ζ, ∫ ω,(trialSideMass D S ζ ω*H ζ)*
    incrementProduct B J (fun j => compactArm D p' (T j) (F j ζ))
      (fun j => compactArm D p (T j) (F j ζ)) ω ∂physicalLaw D

theorem forkIncrementSum_pointwise (S : Spine X) (T : Fin k → CompactTree X)
    (F : ∀ j,SideOutcome D.N S → ForkChild D (T j) → ℝ) (H : SideOutcome D.N S → ℝ)
    {u p q : Level} (hS : S.ordered u) (hp : S.cut u≤p) (B J : Finset (Fin k))
    {i j : Fin k} (hi : i∈J) (hj : j∈J) (hne : i≠j)
    {C A : ℝ} (hC : 0≤C) (hA : 0≤A) (hH : ∀ ζ,|H ζ|≤C)
    (hRest : ∀ ζ,∀ᵐ ω ∂physicalLaw D,|remainingIncrement B J i j
      (fun j => compactArm D q (T j) (F j ζ)) (fun j => compactArm D p (T j) (F j ζ)) ω|≤A) :
    |forkIncrementSum D S T F H B J p q| ≤ (C*A)*∑ ζ,
      Real.sqrt (armEnergy D (trialSideMass D S ζ) (T i) (F i ζ) p q)*
        Real.sqrt (armEnergy D (trialSideMass D S ζ) (T j) (F j ζ) p q) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  unfold forkIncrementSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ζ _
  let W := trialSideMass D S ζ
  have hW : MemLp W ⊤ (physicalLaw D) := by
    simpa only [mul_one] using (sideWeighted_memLp D S ζ p u hS hp 1).2
  exact incrementSubset_abs_le (P := physicalLaw D) B J hi hj hne _ _ hW
    (.of_forall fun _ => trialSideMass_nonneg D S ζ _)
    (fun a => armProjection_memLp D q _ _ (F a ζ)) (fun a => armProjection_memLp D p _ _ (F a ζ))
    hC hA (.of_forall fun _ => hH ζ) (hRest ζ)

end
end SKSharp.Heat.Cubic
