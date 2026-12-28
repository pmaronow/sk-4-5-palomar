module
public import SKUpper.Route.Marked.ThirdNativeScalarLipschitz
import all SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativeFollowup QuantitativePaper FourPapersCommon FiniteTerminalGenealogy Set
open scoped ENNReal NNReal Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
open private SKUpper.scalarRootPrefix SKUpper.scalarRootReadout from SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5

private theorem edgeProbability (rows : RowKernelStatement) {D : Trial} (law : ScalarCutDomain D)
    (g : Couplings 1) (a b : Level) (hab : a ≤ b) (x : Fin 1 → ℝ) :
    IsProbabilityMeasure (edgeEndpoint (responseScalarRow D) g a b x) := by
  let R := responseScalarRow D
  let _ := (rows 1 R (law.row)).2.2.2.2.1 g a b x hab
  have h : Measurable (fun w : VectorBrownianSample 1 => edgeField R a x w b) :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance

theorem rootAdvance (rows : RowKernelStatement) (semi : RowSemigroupStatement)
    {D : Trial} (law : ScalarCutDomain D)
    (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    scalarCutReadout D 0 Q (.advance T) L ≤ scalarCutReadout D 0 Q T L := by
  let R := responseScalarRow D
  let a := Q (d+1)
  let b := Q d
  let P := edgeEndpoint (responseScalarRow D) 0 0 a 0
  let Va := reservedScalarTreeValueV5 D 0 Q (.advance T) L
  let Vb := reservedScalarTreeValueV5 D 0 Q T L
  let pay := fun y : Fin 1 → ℝ => |Vb (y 0)|
  let K := edgeEndpoint R 0 a b
  have hab : a ≤ b := mono (Nat.le_succ _)
  have hR := law.row
  let _ : IsProbabilityMeasure P := edgeProbability rows law 0 0 a a.property.1 0
  have pK (x : Fin 1 → ℝ) : IsProbabilityMeasure (K x) := edgeProbability rows law 0 a b hab x
  have hK : Measurable K := (Marked.measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.1.measurable)).comp
    (show Measurable (fun x : Fin 1 → ℝ => ((0 : Couplings 1),a,b,x)) by fun_prop)
  have ha := (law.regularity Q top mono (.advance T) L).1
  have hb := (law.regularity Q top mono T L).1
  have payM : Measurable pay := (hb.continuous.measurable.comp (measurable_pi_apply 0)).abs
  have payB (y : Fin 1 → ℝ) : |pay y| ≤ 1 := by
    simpa only [pay, abs_abs] using law.bound Q mono T L (y 0)
  let cost := fun x => ∫ y, pay y ∂K x
  have costM : Measurable cost :=
    (payM.stronglyMeasurable.integral_kernel (κ := ⟨K,hK⟩)).measurable
  have costB (x : Fin 1 → ℝ) : |cost x| ≤ 1 := by
    let _ := pK x
    have h := norm_integral_le_of_norm_le_const (μ := K x) (f := pay) (C := (1 : ℝ))
      (.of_forall fun y => by simpa only [Real.norm_eq_abs] using payB y)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h
  have lhsInt : Integrable (fun x => |Va (x 0)|) P :=
    reservedScalarBounded_integrableV5 (ha.continuous.measurable.comp (measurable_pi_apply 0)).abs
      (fun x => by simpa only [abs_abs] using (law.bound Q mono (.advance T) L (x 0)))
  have rhsInt : Integrable cost P := reservedScalarBounded_integrableV5 costM costB
  have comparison (x : Fin 1 → ℝ) : |Va (x 0)| ≤ cost x := by
    have he := law.advance_edge Q mono T L hb.continuous.measurable (x 0)
    have hx : (fun _ : Fin 1 => x 0) = x := funext fun i => congrArg x (Subsingleton.elim 0 i)
    rw [hx] at he
    change Va (x 0) = ∫ y, Vb (y 0) ∂K x at he
    rw [he]
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (f := fun y : Fin 1 → ℝ => Vb (y 0)) (μ := K x))
  have hbind := reservedScalarProbability_integral_bindV5 P K hK pK pay payM payB
  have he : P.bind K = edgeEndpoint (responseScalarRow D) 0 0 b 0 := (semi 1 R hR 0 0 a b 0 a.property.1 hab).2
  change (∫ x, |Va (x 0)| ∂P) ≤ _
  exact (integral_mono lhsInt rhsInt comparison).trans_eq (by rw [← hbind, he]; rfl)

private theorem rootIntegrable (rows : RowKernelStatement) {D : Trial} (law : ScalarCutDomain D)
    (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    Integrable (fun x => |reservedScalarTreeValueV5 D 0 Q T L (x 0)|)
      (edgeEndpoint (responseScalarRow D) 0 0 (Q d) 0) := by
  let _ : IsProbabilityMeasure (edgeEndpoint (responseScalarRow D) 0 0 (Q d) 0) :=
    edgeProbability rows law 0 0 (Q d) (Q d).property.1 0
  have h := (law.regularity Q top mono T L).1
  exact reservedScalarBounded_integrableV5 (h.continuous.measurable.comp (measurable_pi_apply 0)).abs
    (fun x => by simpa only [abs_abs] using (law.bound Q mono T L (x 0)))

theorem rootFork (rows : RowKernelStatement) {D : Trial} (law : ScalarCutDomain D)
    (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T U : FiniteTerminalGenealogy d) (L : List (SpinAddress (.fork T U))) :
    scalarCutReadout D 0 Q (.fork T U) L ≤ scalarCutReadout D 0 Q T (reservedScalarLeftLeavesV5 L) ∧
      scalarCutReadout D 0 Q (.fork T U) L ≤ scalarCutReadout D 0 Q U (reservedScalarRightLeavesV5 L) := by
  have hL := rootIntegrable rows law Q top mono T (reservedScalarLeftLeavesV5 L)
  have hR := rootIntegrable rows law Q top mono U (reservedScalarRightLeavesV5 L)
  have hF := rootIntegrable rows law Q top mono (.fork T U) L
  constructor
  · refine integral_mono hF hL (fun x => ?_)
    rw [law.fork Q mono T U L, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (law.bound Q mono U _ _)
  · refine integral_mono hF hR (fun x => ?_)
    rw [law.fork Q mono T U L, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (law.bound Q mono T _ _)

end SKUpper.Route.MarkedHeat.ThirdNative.ScalarCutDomain
