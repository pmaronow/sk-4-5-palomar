module
public import SKUpper.Route.Marked.ThirdNativeScalarDomain
import all SKUpper.Assemblies.VI.ReservedScalarResponseRootForkV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativeFollowup QuantitativePaper FourPapersCommon FiniteTerminalGenealogy Set
open scoped ENNReal NNReal Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
open private SKUpper.abs_odd_le_field from SKUpper.Assemblies.VI.ReservedScalarResponseRootForkV5

theorem rootSecondMoment {D : Trial} (h : ScalarCutDomain D) (g : Couplings 1) (q : Level) :
    let P := edgeEndpoint (responseScalarRow D) g 0 q 0
    Integrable (fun y => (y 0)^2) P ∧
      (∫ y, (y 0)^2 ∂P) ≤ (2 * scalarSpeed D + 2 * (scalarSpeed D)^2) * (q : ℝ) := by
  let P := edgeEndpoint (responseScalarRow D) g 0 q 0
  let read := fun y : Fin 1 → ℝ => y 0
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let endpoint := fun W : C(Level, ℝ) => parisiPhysicalRestartEndpoint β μ 0 q q.property.1 (0,W)
  have βne : β ≠ 0 := Real.sqrt_ne_zero'.mpr h.speed
  have hRead : Measurable read := measurable_pi_apply 0
  have hSquare : Measurable (fun t : ℝ => t^2) := by fun_prop
  have hEnd : Measurable endpoint :=
    (measurable_parisiPhysicalRestartEndpoint β βne μ 0 q q.property.1).comp
      (measurable_const.prodMk measurable_id)
  have hP : P.map read = Paper.canonicalWienerMeasure.map endpoint := by
    have h := h.endpoint g 0 q q.property.1 0
    rw [scalarTransitionKernel, independentNoiseKernel_apply _ _
      (measurable_parisiPhysicalRestartEndpoint β βne μ 0 q q.property.1)] at h
    exact h
  obtain ⟨hint, bound⟩ := reservedScalarTransition_rootSecondMomentV5 β βne μ q
  have hin : Integrable (fun t : ℝ => t^2) (P.map read) := by
    rw [hP]
    exact (integrable_map_measure hSquare.aestronglyMeasurable hEnd.aemeasurable).2 hint
  refine ⟨(integrable_map_measure hSquare.aestronglyMeasurable hRead.aemeasurable).1 hin, ?_⟩
  change (∫ y, (y 0)^2 ∂P) ≤ _
  calc
    _ = ∫ t, t^2 ∂P.map read := (integral_map hRead.aemeasurable hSquare.aestronglyMeasurable).symm
    _ = scalarTransitionExpectation β μ 0 q q.property.1 (fun t => t^2) 0 := by
      rw [hP, integral_map hEnd.aemeasurable hSquare.aestronglyMeasurable]
      rfl
    _ ≤ (2 * scalarSpeed D + 2 * (scalarSpeed D)^2) * (q : ℝ) := by
      have hs : β ^ 2 = scalarSpeed D := Real.sq_sqrt h.speed.le
      have h₄ : β ^ 4 = (scalarSpeed D)^2 := by rw [show β ^ 4 = (β^2)^2 by ring, hs]
      rw [hs, h₄] at bound
      exact bound

theorem rootForkBound {D : Trial} (h : ScalarCutDomain D) (g : Couplings 1) (q : Level)
    (F G : ℝ → ℝ) {L K : ℝ≥0} (hF : LipschitzWith L F) (hG : LipschitzWith K G)
    (oddF : Function.Odd F) (oddG : Function.Odd G) :
    let P := edgeEndpoint (responseScalarRow D) g 0 q 0
    Integrable (fun y => |F (y 0) * G (y 0)|) P ∧
      (∫ y, |F (y 0) * G (y 0)| ∂P) ≤
        (L : ℝ) * (K : ℝ) * ((2 * scalarSpeed D + 2 * (scalarSpeed D)^2) * (q : ℝ)) := by
  let P := edgeEndpoint (responseScalarRow D) g 0 q 0
  let L₀ := (L : ℝ) * (K : ℝ)
  let f := fun y : Fin 1 → ℝ => |F (y 0) * G (y 0)|
  let cap := fun y : Fin 1 → ℝ => L₀ * (y 0)^2
  have hL₀ : 0 ≤ L₀ := mul_nonneg L.coe_nonneg K.coe_nonneg
  obtain ⟨squareInt, squareBound⟩ := h.rootSecondMoment g q
  change Integrable (fun y : Fin 1 → ℝ => (y 0)^2) P at squareInt
  have hCap : Integrable cap P := squareInt.const_mul _
  have hF₀ : Measurable f := ((hF.continuous.measurable.comp (measurable_pi_apply 0)).mul
    (hG.continuous.measurable.comp (measurable_pi_apply 0))).abs
  have hBound (y : Fin 1 → ℝ) : f y ≤ cap y := by
    dsimp only [f, cap, L₀]
    rw [abs_mul]
    calc
      _ ≤ ((L : ℝ)*|y 0|) * ((K : ℝ)*|y 0|) :=
        mul_le_mul (abs_odd_le_field hF oddF _) (abs_odd_le_field hG oddG _) (abs_nonneg _)
          (mul_nonneg L.coe_nonneg (abs_nonneg _))
      _ = _ := by rw [← sq_abs (y 0)]; ring
  have hInt : Integrable f P := hCap.mono' hF₀.aestronglyMeasurable (.of_forall fun y => by
    dsimp only [f] at hBound ⊢
    simpa only [Real.norm_eq_abs, abs_abs] using hBound y)
  refine ⟨hInt, ?_⟩
  change (∫ y, f y ∂P) ≤ _
  calc
    _ ≤ ∫ y, cap y ∂P := integral_mono hInt hCap hBound
    _ = L₀ * (∫ y, (y 0)^2 ∂P) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left squareBound hL₀

end SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
