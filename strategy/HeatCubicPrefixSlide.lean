module
public import HeatCubicPrefixPointwise
public import HeatCubicPairSlide

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving

variable {I X : Type} {k : ℕ} (D : Trial)

set_option maxHeartbeats 1800000 in
theorem forkIncrementSum_prefix_slide (S : Spine X) (R : ℝ → Spine X) {u v : Level}
    (hS : S.ordered u) (hcut : S.cut u≤v) (T : Fin k → CompactTree X)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (H : (x : ℝ) → SideOutcome D.N (S.concat (R x)) → ℝ)
    (B J : Finset (Fin k)) {i j : Fin k} (hi : i∈J) (hj : j∈J) (hne : i≠j)
    (hJ : ∀ l∈J,∀ r∈armPairSet T A a b l,
      (activeChild T (a r)=some l ∨ a r∈S.labels) ∧ (activeChild T (b r)=some l ∨ b r∈S.labels))
    (hT : clockOrdered v (shapeOf (T i)).1 (shapeOf (T i)).2)
    (hU : clockOrdered v (shapeOf (T j)).1 (shapeOf (T j)).2)
    {C E : ℝ} (hC : 0≤C) (hE : 0≤E) {l r s h : ℝ} (hlr : l≤r) (hh : 0≤h)
    {χ : Measure ℝ} [IsFiniteMeasure χ] (hχ : χ≤volume.restrict (Ioc l r))
    (hSupport : ∀ᵐ x ∂χ, (S.concat (R x)).ordered u ∧ (S.concat (R x)).labels.Nodup ∧
      S.cut u≤level (x+s) ∧ ∀ l,
      clockOrdered (level (x+s)) (shapeOf (T l)).1 (shapeOf (T l)).2 ∧
      clockOrdered (level (x+s+h)) (shapeOf (T l)).1 (shapeOf (T l)).2)
    (hH : ∀ᵐ x ∂χ,∀ ζ,|H x ζ|≤C)
    (hRest : ∀ᵐ x ∂χ,∀ ζ,∀ᵐ ω ∂physicalLaw D,|remainingIncrement B J i j
      (fun l => compactArm D (level (x+s+h)) (T l) (armProduct D (S.concat (R x)) T A a b F l ζ))
      (fun l => compactArm D (level (x+s)) (T l) (armProduct D (S.concat (R x)) T A a b F l ζ)) ω|≤E)
    {P Q : ℝ}
    (hP : sideArmEnergy D (T i) (armProduct D S T A a b F i) (trialSideMass D S) v≤P)
    (hQ : sideArmEnergy D (T j) (armProduct D S T A a b F j) (trialSideMass D S) v≤Q) :
    Majorant χ (fun x => |forkIncrementSum D (S.concat (R x)) T (armProduct D (S.concat (R x)) T A a b F)
      (H x) B J (level (x+s)) (level (x+s+h))|) ((C*E)*h*(Real.sqrt P*Real.sqrt Q)) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have hW := fun ζ : SideOutcome D.N S => sideWeighted_memLp D S ζ (S.cut u) u hS le_rfl 1
  have hWM : ∀ ζ,StronglyMeasurable[brownianPast D (S.cut u)] (trialSideMass D S ζ) := by
    intro ζ
    simpa only [mul_one] using (hW ζ).1
  have hWb : ∀ ζ,MemLp (trialSideMass D S ζ) ⊤ (physicalLaw D) := by
    intro ζ
    simpa only [mul_one] using (hW ζ).2
  have hW₀ : ∀ ζ,0≤ᵐ[physicalLaw D] trialSideMass D S ζ :=
    fun ζ => .of_forall fun ω => trialSideMass_nonneg D S ζ ω
  apply movingArm_pair_price D (T i) (T j) (armProduct D S T A a b F i)
    (armProduct D S T A a b F j) hcut hT hU (trialSideMass D S) hWM hWb hW₀ hlr hh hχ
    (hSupport.mono fun _ hx => ⟨hx.2.2.1,hx.2.2.2 i⟩) (hSupport.mono fun _ hx => ⟨hx.2.2.1,hx.2.2.2 j⟩)
    (C := C*E) (mul_nonneg hC hE) hP hQ
  filter_upwards [hSupport,hH,hRest] with x hx h₁ h₂
  exact forkIncrementSum_prefix_pointwise D S (R x) hS hx.1 hx.2.1 T A a b F (H x) B J
    hi hj hne hJ hC hE h₁ h₂

end
end SKSharp.Heat.Cubic
