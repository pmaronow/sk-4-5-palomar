module
public import SKUpper.Route.TaggedSingleChildFirstSeparateScore
public import SKUpper.Route.TaggedSingleChildFirstRankTop
import all SKUpper.Route.TaggedSingleChildFirstSeparateScore
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKUpper.Route
open TaggedLaterV3
open private actualChildJets taggedClock scalarTransition_at_levels from SKUpper.Assemblies.III.TaggedLaterV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

private theorem integrable_ownerRead {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (i : Fin 2) (f : Level → ℝ) (hf : Measurable f) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ r, |f r| ≤ B) :
    let T := A.val.base.skeleton
    Integrable (fun r => if (choiceAddress D T r).1 = T.terminal i then f (choiceAddress D T r).2 else 0)
      (addressRankMeasure D T) := by
  intro T
  let _ := Marked.finite_addressRankMeasure D T
  have hs : MeasurableSet {r : AddressChoice A.val.base.vertices | (choiceAddress D T r).1 = T.terminal i} :=
    measurableSet_eq_fun (measurable_choiceAddress D T).fst measurable_const
  have hm : Measurable (fun r : AddressChoice A.val.base.vertices =>
      if (choiceAddress D T r).1 = T.terminal i then f (choiceAddress D T r).2 else 0) :=
    Measurable.ite hs (hf.comp (measurable_choiceAddress D T).snd) measurable_const
  refine (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun r => ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · exact hb _
  · simpa only [abs_zero] using hB

private theorem fixedFirstSeparateReadout_integral {D : Trial} {p : Level} (A : singleForkAppendsChoice D p)
    (hp : p ∈ physicalInterior)
    (atom : ∀ z : Level, ∀ᵐ w ∂freeRanks D.s, freeQuantile D w ≠ z)
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N) (x : ℝ) :
    let ν := addressRankMeasure D A.val.base.skeleton
    (∫ z : AddressChoice A.val.base.vertices × AddressChoice A.val.base.vertices,
      singleFirstSeparateReadout A z.1 z.2 x ∂ν.prod ν) = singleSeparateTrace D p x := by
  intro ν
  let Y := AddressChoice A.val.base.vertices
  let T := A.val.base.skeleton
  let t := singleTaggedVertex A
  let a := varianceMap D p
  let m := scalarColumnGradient D a x
  let v := deriv (scalarColumnGradient D a) x
  let s := singleSameStrictTail D p x
  let d := deriv (singleSameStrictTail D p) x
  let c := cdf D p
  let C (r : Y) : ℝ := if choiceAddress D T r = (t,p) then 1 else 0
  let P (i : Fin 2) (r : Y) :=
    if (choiceAddress D T r).1 = T.terminal i then singleForkFirstPairRead D p (choiceAddress D T r).2 x else 0
  let Q (i : Fin 2) (r : Y) :=
    if (choiceAddress D T r).1 = T.terminal i then singleForkFirstPairSlope D p (choiceAddress D T r).2 x else 0
  let J := 2 * Real.exp ((Real.sqrt (scalarSpeed D))^2)
  let _ : IsFiniteMeasure ν := Marked.finite_addressRankMeasure D T
  have hC : Integrable C ν := by
    have hS : MeasurableSet {r : Y | choiceAddress D T r = (t,p)} :=
      measurableSet_eq_fun (measurable_choiceAddress D T) measurable_const
    have hM : Measurable C := Measurable.ite hS measurable_const measurable_const
    refine (integrable_const (1 : ℝ)).mono' hM.aestronglyMeasurable (.of_forall fun r => ?_)
    change ‖if choiceAddress D T r = (t,p) then (1 : ℝ) else 0‖ ≤ 1
    split_ifs <;> norm_num
  obtain ⟨hRV,hRD⟩ := singleForkFirstPairReads_joint clock.1 p
  let input : Level → Level × ℝ := fun r => (r,x)
  have hInput : Measurable input := measurable_id.prodMk measurable_const
  have mRead : Measurable (fun r : Level => singleForkFirstPairRead D p r x) := by
    change Measurable ((fun z : Level × ℝ => singleForkFirstPairRead D p z.1 z.2) ∘ input)
    exact hRV.comp hInput
  have mSlope : Measurable (fun r : Level => singleForkFirstPairSlope D p r x) := by
    change Measurable ((fun z : Level × ℝ => singleForkFirstPairSlope D p z.1 z.2) ∘ input)
    exact hRD.comp hInput
  have hP (i : Fin 2) : Integrable (P i) ν :=
    integrable_ownerRead A i (fun r => singleForkFirstPairRead D p r x)
      mRead 1 zero_le_one (fun r => pairRead_bound D p r x)
  have hQ (i : Fin 2) : Integrable (Q i) ν :=
    integrable_ownerRead A i (fun r => singleForkFirstPairSlope D p r x)
      mSlope J (by dsimp [J]; positivity)
      (fun r => pairSlope_bound D p r x)
  have intC : (∫ r, C r ∂ν) = c := by
    have e := singleTaggedCut_rankIntegral A hp (atom p) (fun _ => (1 : ℝ))
    exact e.trans (mul_one c)
  have intP (i : Fin 2) : (∫ r, P i r ∂ν) = s :=
    (singleForkOriginalArm_pairJet A hp i (atom 1) clock flow hN x).1
  have intQ (i : Fin 2) : (∫ r, Q i r ∂ν) = d :=
    (singleForkOriginalArm_pairJet A hp i (atom 1) clock flow hN x).2
  let H (r : Y) := (4 * v * m) * (Q 0 r + Q 1 r) + (2 * v^2) * (P 0 r + P 1 r)
  have hH : Integrable H ν := ((hQ 0).add (hQ 1) |>.const_mul (4 * v * m)).add
    ((hP 0).add (hP 1) |>.const_mul (2 * v^2))
  have intH : (∫ r, H r ∂ν) = 4 * v * m * (2 * d) + 2 * v^2 * (2 * s) := by
    have h₁ : (∫ r, H r ∂ν) =
        (∫ r, (4 * v * m) * (Q 0 r + Q 1 r) ∂ν) + ∫ r, (2 * v^2) * (P 0 r + P 1 r) ∂ν :=
      integral_add ((hQ 0).add (hQ 1) |>.const_mul (4 * v * m))
        ((hP 0).add (hP 1) |>.const_mul (2 * v^2))
    have h₂ : (∫ r, Q 0 r + Q 1 r ∂ν) = (∫ r, Q 0 r ∂ν) + ∫ r, Q 1 r ∂ν :=
      integral_add (hQ 0) (hQ 1)
    have h₃ : (∫ r, P 0 r + P 1 r ∂ν) = (∫ r, P 0 r ∂ν) + ∫ r, P 1 r ∂ν :=
      integral_add (hP 0) (hP 1)
    rw [h₁,integral_const_mul,integral_const_mul,h₂,h₃,intQ,intQ,intP,intP]
    ring
  let r₁ (z : Y × Y) := 2 * (Q 0 z.1 * Q 1 z.2)
  let r₂ (z : Y × Y) := 2 * (Q 1 z.1 * Q 0 z.2)
  let r₃ (z : Y × Y) := C z.1 * H z.2
  let r₄ (z : Y × Y) := H z.1 * C z.2
  let r₅ (z : Y × Y) := (12 * v^2 * m^2) * (C z.1 * C z.2)
  have hc₁ : Integrable r₁ (ν.prod ν) := ((hQ 0).mul_prod (hQ 1)).const_mul 2
  have hc₂ : Integrable r₂ (ν.prod ν) := ((hQ 1).mul_prod (hQ 0)).const_mul 2
  have hc₃ : Integrable r₃ (ν.prod ν) := hC.mul_prod hH
  have hc₄ : Integrable r₄ (ν.prod ν) := hH.mul_prod hC
  have hc₅ : Integrable r₅ (ν.prod ν) := (hC.mul_prod hC).const_mul (12 * v^2 * m^2)
  have readSum : (fun z : Y × Y => singleFirstSeparateReadout A z.1 z.2 x) =
      r₁ + r₂ + r₃ + r₄ + r₅ := by
    funext z
    change 2 * (Q 0 z.1 * Q 1 z.2 + Q 1 z.1 * Q 0 z.2) + C z.1 * H z.2 + C z.2 * H z.1 +
      12 * v^2 * m^2 * C z.1 * C z.2 =
      r₁ z + r₂ z + r₃ z + r₄ z + r₅ z
    dsimp only [r₁,r₂,r₃,r₄,r₅]
    ring
  let I : (Y × Y → ℝ) → ℝ := integral (ν.prod ν)
  have add₅ : I (r₁ + r₂ + r₃ + r₄ + r₅) = I (r₁ + r₂ + r₃ + r₄) + I r₅ :=
    integral_add (((hc₁.add hc₂).add hc₃).add hc₄) hc₅
  have add₄ : I (r₁ + r₂ + r₃ + r₄) = I (r₁ + r₂ + r₃) + I r₄ :=
    integral_add ((hc₁.add hc₂).add hc₃) hc₄
  have add₃ : I (r₁ + r₂ + r₃) = I (r₁ + r₂) + I r₃ :=
    integral_add (hc₁.add hc₂) hc₃
  have add₂ : I (r₁ + r₂) = I r₁ + I r₂ := integral_add hc₁ hc₂
  rw [readSum]
  change I (r₁ + r₂ + r₃ + r₄ + r₅) = _
  rw [add₅,add₄,add₃,add₂]
  dsimp only [I]
  simp only [r₁,r₂,r₃,r₄,r₅,integral_const_mul]
  rw [integral_prod_mul (μ := ν) (ν := ν) (Q 0) (Q 1),
    integral_prod_mul (μ := ν) (ν := ν) (Q 1) (Q 0),
    integral_prod_mul (μ := ν) (ν := ν) C H,integral_prod_mul (μ := ν) (ν := ν) H C,
    integral_prod_mul (μ := ν) (ν := ν) C C,intQ 0,intQ 1,intC,intH]
  have eqS : singleSameStrictTail D p = fun y => 1 - testedChildOnRanks D p y := by
    funext y
    have h := congrArg Prod.fst (actualChildJets flow hN clock p y).1
    change testedChildOnRanks D p y = _ at h
    change 1 - (deriv (scalarColumnGradient D a) y + c * (scalarColumnGradient D a y)^2) = _
    rw [h]
  have eqd : d = -deriv (testedChildOnRanks D p) x := by
    have hd := tiedFour_testedChildOnRanks_hasDerivAt clock.1 p x
    change deriv (singleSameStrictTail D p) x = _
    rw [eqS]
    exact (hd.const_sub 1).deriv.trans (congrArg Neg.neg hd.deriv.symm)
  change _ = 4 * (-deriv (testedChildOnRanks D p) x)^2 + 4 * c *
    (4 * (-deriv (testedChildOnRanks D p) x) * v * m + 2 * (1 - testedChildOnRanks D p x) * v^2) +
    12 * c^2 * v^2 * m^2
  rw [← eqd,← congrFun eqS x]
  change _ = 4 * d^2 + 4 * c * (4 * d * v * m + 2 * s * v^2) + 12 * c^2 * v^2 * m^2
  ring

theorem singleTaggedSeparateRows_of_score
    (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement)
    (score : SingleFirstSeparateScoreV1Statement) : SingleTaggedSeparateRowsV1Statement := by
  intro D K tag htag dom p hp A
  let T := A.val.base.skeleton
  let Y := AddressChoice A.val.base.vertices
  let ν := addressRankMeasure D T
  let ω := Paper.canonicalWienerMeasure
  let W := C(Paper.Overlap,ℝ)
  let a := varianceMap D p
  let P := singleFirstSeparateReadout A
  let G := singleSeparateTrace D p
  let _ : IsFiniteMeasure ν := Marked.finite_addressRankMeasure D T
  have clock := taggedClock variance htag dom
  have atom := (source.2.2.2 D K tag ⟨dom.1,dom.2.1,dom⟩ htag).1
  let xOf : W → ℝ := fun w => parisiPhysicalRestartEndpoint (Real.sqrt (scalarSpeed D)) (imageProfile D)
    (0 : Level) a a.property.1 (0,w)
  have hX : Measurable xOf := (measurable_parisiPhysicalRestartEndpoint _
    (Real.sqrt_pos.2 clock.1.2.2.1).ne' _ (0 : Level) a a.property.1).comp (measurable_const.prodMk measurable_id)
  have trans (F : ℝ → ℝ) : scalarColumnTransition D 0 a F 0 = ∫ w, F (xOf w) ∂ω := by
    change scalarColumnTransition D ((0 : Level) : ℝ) a F 0 = _
    rw [scalarTransition_at_levels D (0 : Level) a a.property.1]
    rfl
  have legal : ∀ᵐ b : Y ∂ν, legalChoice D T b :=
    (addressRankMeasureLaw D A.val.base.vertices 2 T (by decide)).2.1
  have paid := legal.and (singleForkOriginalAddress_ae_belowTerminal A hp.2 (atom 1))
  have actual :
      (∫ b, ∫ c, taggedSingleFirstRead A (.separate b c) ∂ν ∂ν) =
        ∫ b, ∫ c, ∫ w, P b c (xOf w) ∂ω ∂ν ∂ν := by
    apply integral_congr_ae
    exact paid.mono fun b hb => integral_congr_ae (paid.mono fun c hc =>
      (score D K tag htag dom p hp A b c hb.1 hc.1 hb.2 hc.2).trans (trans (P b c)))
  let E := fun z : (Y × Y) × W => P z.1.1 z.1.2 (xOf z.2)
  let input : (Y × Y) × W → (Y × Y) × ℝ := fun z => (z.1,xOf z.2)
  have hInput : Measurable input := measurable_fst.prodMk (hX.comp measurable_snd)
  have hE : Measurable E := by
    change Measurable ((fun z : (Y × Y) × ℝ => singleFirstSeparateReadout A z.1.1 z.1.2 z.2) ∘ input)
    exact (singleFirstSeparateReadout_measurable clock.1 A).comp hInput
  obtain ⟨B,hB⟩ := singleFirstSeparateReadout_bounded A
  have hI : Integrable E ((ν.prod ν).prod ω) :=
    (integrable_const B).mono' hE.aestronglyMeasurable (.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact hB z.1.1 z.1.2 (xOf z.2))
  have hJ : Integrable (fun z : Y × Y => ∫ w, P z.1 z.2 (xOf w) ∂ω) (ν.prod ν) := hI.integral_prod_left
  change (∫ b, ∫ c, taggedSingleFirstRead A (.separate b c) ∂ν ∂ν) = scalarColumnTransition D 0 a G 0
  rw [actual,← integral_prod _ hJ,trans G]
  exact (integral_integral_swap hI).trans
    (integral_congr_ae (.of_forall fun w => fixedFirstSeparateReadout_integral A hp.2 atom clock flow dom.2.1 (xOf w)))

end SKUpper.Route
