module
public import HeatCubicPrefixPointwise
public import HeatShiftArmPair

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree Spine SKSharp.Moving

variable {I X Y : Type} [MeasurableSpace Y] {k : ℕ} (D : Trial)

set_option maxHeartbeats 1800000 in
theorem forkIncrementSum_prefix_shift (S : Spine X) (R : Y → Spine X) {u v : Level}
    (hS : S.ordered u) (hcut : S.cut u≤v) (T : Fin k → CompactTree X)
    (A : Finset I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (H : (x : Y) → SideOutcome D.N (S.concat (R x)) → ℝ)
    (B J : Finset (Fin k)) {i j : Fin k} (hi : i∈J) (hj : j∈J) (hne : i≠j)
    (hJ : ∀ l∈J,∀ r∈armPairSet T A a b l,
      (activeChild T (a r)=some l ∨ a r∈S.labels) ∧ (activeChild T (b r)=some l ∨ b r∈S.labels))
    (hT : clockOrdered v (shapeOf (T i)).1 (shapeOf (T i)).2)
    (hU : clockOrdered v (shapeOf (T j)).1 (shapeOf (T j)).2)
    {C E : ℝ} (hC : 0≤C) (hE : 0≤E)
    {χ : Measure Y} [IsFiniteMeasure χ] (winLo winHi aClock bClock : Y→Level)
    (ha : Measurable aClock) (hb : Measurable bClock)
    {e : ℝ} (hOcc : ∀ q,χ.real {z | q∈Icc (winLo z) (winHi z)}≤e)
    (hDom : ∀ᵐ z ∂χ,winLo z≤aClock z ∧ aClock z≤bClock z ∧ bClock z≤winHi z)
    (hSupport : ∀ᵐ x ∂χ, (S.concat (R x)).ordered u ∧ (S.concat (R x)).labels.Nodup ∧
      S.cut u≤aClock x ∧ ∀ l,
      clockOrdered (aClock x) (shapeOf (T l)).1 (shapeOf (T l)).2 ∧
      clockOrdered (bClock x) (shapeOf (T l)).1 (shapeOf (T l)).2)
    (hH : ∀ᵐ x ∂χ,∀ ζ,|H x ζ|≤C)
    (hRest : ∀ᵐ x ∂χ,∀ ζ,∀ᵐ ω ∂physicalLaw D,|remainingIncrement B J i j
      (fun l => compactArm D (bClock x) (T l) (armProduct D (S.concat (R x)) T A a b F l ζ))
      (fun l => compactArm D (aClock x) (T l) (armProduct D (S.concat (R x)) T A a b F l ζ)) ω|≤E)
    {P Q : ℝ}
    (hP : sideArmEnergy D (T i) (armProduct D S T A a b F i) (trialSideMass D S) v≤P)
    (hQ : sideArmEnergy D (T j) (armProduct D S T A a b F j) (trialSideMass D S) v≤Q) :
    Majorant χ (fun x => |forkIncrementSum D (S.concat (R x)) T (armProduct D (S.concat (R x)) T A a b F)
      (H x) B J (aClock x) (bClock x)|) ((C*E)*e*(Real.sqrt P*Real.sqrt Q)) := by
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
  apply armEnergy_shift_pair D (T i) (T j) (armProduct D S T A a b F i)
    (armProduct D S T A a b F j) hcut hT hU (trialSideMass D S) hWM hWb hW₀ χ winLo winHi aClock bClock ha hb hOcc hDom
    (hSupport.mono fun _ hx => ⟨hx.2.2.1,hx.2.2.2 i⟩) (hSupport.mono fun _ hx => ⟨hx.2.2.1,hx.2.2.2 j⟩)
    (C := C*E) (mul_nonneg hC hE) hP hQ
  filter_upwards [hSupport,hH,hRest] with x hx h₁ h₂
  exact forkIncrementSum_prefix_pointwise D S (R x) hS hx.1 hx.2.1 T A a b F (H x) B J
    hi hj hne hJ hC hE h₁ h₂

end
end SKSharp.Heat.Cubic
