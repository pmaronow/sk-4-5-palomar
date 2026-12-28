module
public import SKUpper.Assemblies.III.ReservedFreshSlotSplitV2
public import SKUpper.Assemblies.III.OriginalThermalSquaresV6
public import SKUpper.Assemblies.III.ReservedWholeSlotReceiptsV6
public import SKUpper.Assemblies.III.ReservedWholeSlotSpecialRoutesV6
public import SKUpper.Assemblies.VI.ReservedClassSevenFreshV2
import all SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Assemblies.III.ReservedWholeSlotSpecialRoutesV6
import all SKUpper.Assemblies.III.ReservedWholeSlotReceiptsV6
import all SKUpper.Assemblies.III.ReservedClassSevenNative
import all SKUpper.Assemblies.VI.ReservedClassSevenFreshV2

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper QuantitativeFollowup

namespace SKUpper.ReservedClassSeven

private theorem pairMarginals_of_joint {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {H : HistoryTree 4} (X : ConnectedSummand H)
    (j : Fin 3) (hne : (X.pair 2 3 j).1 ≠ (X.pair 2 3 j).2) :
    let P := physicalSummandLaw D X 2 3
    let ab := X.pair 2 3 j
    let r := pairMeet X.history.original ab
    P.map (fun y => (y.1,y.2.2 j)) = physicalNativeForkState D r ∧
      P.map (fun y => (y.2.1 ab.1,y.2.1 ab.2)) = (replicaLaw D r).map Prod.snd := by
  intro P ab r
  let f : ObservedTreeSample D.N X.arity 3 → RowEntrance D.N × (Configuration D.N × Configuration D.N) :=
    fun y => ((y.1,y.2.2 j),y.2.1 ab.1,y.2.1 ab.2)
  have hf : Measurable f :=
    (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd)).prodMk
    (((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
      ((measurable_pi_apply ab.2).comp measurable_snd.fst))
  have he : P.map f = physicalNativeForkState D r ⊗ₘ
      (physicalNativeForkArm D r ×ₖ physicalNativeForkArm D r) :=
    physicalSummand_map_thermalForkV6 dom hρ X 2 3 j hne
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsProbabilityMeasure (physicalNativeForkState D r) := by
    rw [← physicalNativeForkState_eq_physicalLaw_map]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_physicalLawForkEntrance D r).aemeasurable).2 inferInstance
  constructor
  · change P.map (Prod.fst ∘ f) = _
    rw [← Measure.map_map measurable_fst hf, he, ← Measure.fst, Measure.fst_compProd]
  · change P.map (Prod.snd ∘ f) = _
    rw [← Measure.map_map measurable_snd hf, he, ← replicaLaw_map_thermalForkV6 D r]
    let readRep : Sample D × (Configuration D.N × Configuration D.N) →
      RowEntrance D.N × (Configuration D.N × Configuration D.N) :=
        fun y => (physicalLawForkEntrance D r y.1,y.2)
    have hm : Measurable readRep :=
      ((measurable_physicalLawForkEntrance D r).comp measurable_fst).prodMk measurable_snd
    change ((replicaLaw D r).map readRep).map Prod.snd = _
    exact Measure.map_map measurable_snd hm

private theorem protectedSummandIsProbability {D : Trial} {H : HistoryTree 4}
    (X : ConnectedSummand H) : IsProbabilityMeasure (physicalSummandLaw D X 2 3) := by
  let G := X.history.original
  have hraw := (Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
    _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  exact Marked.observedTreeLaw_probability (physicalRow D) G _ _ hraw

theorem freshSlotObservationsV6 {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (hρ : 0 < D.ρ) {H : HistoryTree 4}
    (X : ConnectedSummand H) (q : Level) (a : ℝ) (originalFirst : Bool) (fresh : OverlapPart)
    (hne : (X.pair 2 3 (if originalFirst then 2 else 1)).1 ≠
      (X.pair 2 3 (if originalFirst then 2 else 1)).2) :
    FreshSlotObservations (D := D) q a X originalFirst fresh := by
  let P := physicalSummandLaw D X 2 3
  let _ : IsProbabilityMeasure P := protectedSummandIsProbability X
  let j : Fin 3 := if originalFirst then 2 else 1
  let F := X.pair 2 3 j
  let f := fun y : ObservedTreeSample D.N X.arity 3 => physicalPairPart D X.history.original
    (if originalFirst then X.second else X.first) y.1 y.2.1 (y.2.2 j) fresh
  let r := fun y : ObservedTreeSample D.N X.arity 3 =>
    physicalProtectedPart (D := D) q X y .whole * physicalPairPart D X.history.original
      (if originalFirst then X.first else X.second) y.1 y.2.1 (y.2.2 (if originalFirst then 1 else 2)) .prefix
  let u := reservedWholeSlot (D := D) a q X originalFirst
  let m := ∫ y, u y ∂P
  have hF : F = if originalFirst then X.second else X.first := by cases originalFirst <;> rfl
  have hm := pairMarginals_of_joint dom hρ X j hne
  have hz := physicalSummand_pairParts_centered_of_marginals hρ X F j hm.1 hm.2 fresh
  rw [hF] at hz
  obtain ⟨hfi, hfm⟩ := hz
  have hC := (reservedReplacementPartBound (D := D) q a X originalFirst fresh false).integrable (ν := P)
  have hR := (reservedReplacementPartBound (D := D) q a X originalFirst fresh true).integrable (ν := P)
  change Integrable (fun y => (u y - m) * f y) P at hC
  change Integrable (fun y => (r y - u y) * f y) P at hR
  have hU : Integrable (fun y => u y * f y) P := by
    apply (hC.add (hfi.const_mul m)).congr
    exact Eventually.of_forall fun y => by change (u y - m) * f y + m * f y = _; ring
  have hP : Integrable (fun y => r y * f y) P := by
    apply (hR.add hU).congr
    exact Eventually.of_forall fun y => by change (r y - u y) * f y + u y * f y = _; ring
  exact ⟨hfi,hfm,hP,hU⟩

theorem replacementMoment_abs_leV6 {D : Trial} {H : HistoryTree 4}
    (X : ConnectedSummand H) (q : Level) {a : ℝ} (ha : 0 ≤ a) (originalFirst raw : Bool)
    (part : OverlapPart) :
    |reservedReplacementMoment (D := D) q a X originalFirst part raw| ≤ 8 * endpointWidth D.N := by
  let μ := physicalSummandLaw D X 2 3
  let _ : IsProbabilityMeasure μ := protectedSummandIsProbability X
  let T := endpointWidth D.N
  have hT : 0 ≤ T := endpointWidth_nonneg' D
  let U := reservedWholeSlot (D := D) a q X originalFirst
  have hU (y) : |U y| ≤ 2*T := reservedWholeSlot_abs_leV6 a ha q X originalFirst y
  let Y := fun y : ObservedTreeSample D.N X.arity 3 =>
    reservedReplacementPair (D := D) q a X originalFirst part raw y
  have hf (y) : |(Y y).2| ≤ 2 := freshPart_abs_le_two _ _ _ _ _ _ _
  have hm : |∫ y, U y ∂μ| ≤ 2*T := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := U)
        (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hU x)
  have hr (y) : |(Y y).1| ≤ 4*T := by
    cases raw
    · change |U y - ∫ z, U z ∂μ| ≤ _
      exact (abs_sub _ _).trans (by linarith only [hU y,hm])
    · let w : Fin 3 := if originalFirst then 1 else 2
      let f := physicalPairPart D X.history.original (if originalFirst then X.first else X.second)
        y.1 y.2.1 (y.2.2 w) .prefix
      have hf₁ : |f| ≤ 1 := prefix_abs_le_one _ _ _ _ _ _
      have hC : |physicalProtectedPart (D := D) q X y .whole| ≤ 2*T := by
        change |clip T (overlap D.N (y.2.1 (X.original 2)) (y.2.1 (X.original 3)) -
          expectedSelfOverlap D q) - clipMean D q| ≤ _
        have hb := abs_clip_le_radius hT
          (overlap D.N (y.2.1 (X.original 2)) (y.2.1 (X.original 3)) - expectedSelfOverlap D q)
        have hC := abs_clipMean_le_radius D q
        exact (abs_sub _ _).trans (by linarith only [hb,hC])
      change |physicalProtectedPart (D := D) q X y .whole * f - U y| ≤ _
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      linarith only [mul_le_mul hC hf₁ (abs_nonneg _) (by positivity : 0 ≤ 2*T), hU y]
  have hb (y) : |(Y y).1 * (Y y).2| ≤ 8*T := by
    rw [abs_mul]
    exact (mul_le_mul (hr y) (hf y) (abs_nonneg _) (by positivity : 0 ≤ 4*T)).trans_eq (by ring)
  change |∫ y, (Y y).1 * (Y y).2 ∂μ| ≤ _
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => (Y y).1 * (Y y).2)
      (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

end SKUpper.ReservedClassSeven
