module
public import SKUpper.Assemblies.VI.ReservedClassSevenTinyOccurrenceV4
public import SKUpper.Assemblies.III.ReservedWholeSlotSpecialRoutesV6
import all SKUpper.Assemblies.III.ReservedWholeSlotReceiptsV6
import all SKUpper.Assemblies.III.ReservedWholeSlotSpecialRoutesV6
import all SKUpper.Assemblies.III.ReservedClassSevenNative

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon QuantitativePaper
open scoped ENNReal BigOperators Classical
namespace SKUpper

open ReservedClassSeven

attribute [local irreducible] reservedThermalShapeSlotCountV4

private theorem tiny_occupiedMoment_abs_leV4 (rows : RowKernelStatement)
    {D : Trial} {H : HistoryTree 4} (q : Level) {a : ℝ} (ha : 0 ≤ a)
    (X : ConnectedSummand H) (originalFirst raw : Bool) (fresh : OverlapPart) :
    |reservedReplacementMoment (D := D) q a X originalFirst fresh raw| ≤ 8 * signedMesh D := by
  let G := X.history.original
  let μ := physicalSummandLaw D X 2 3
  let T := signedMesh D
  let U := reservedWholeSlot (D := D) a q X originalFirst
  let Y := fun x : ObservedTreeSample D.N X.arity 3 =>
    physicalPairPart D G (if originalFirst then X.first else X.second) x.1 x.2.1
      (x.2.2 (if originalFirst then 1 else 2)) .prefix
  let F := reservedReplacementPair (D := D) q a X originalFirst fresh raw
  have hT : 0 ≤ T := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hraw : IsProbabilityMeasure (rawLaw (physicalRow D) G.level G.tree) :=
    (rows D.N _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2 G.depth G.level G.tree
      G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability (physicalRow D) G _ _ hraw
  have hU (x) : |U x| ≤ 2*T := reservedWholeSlot_abs_leV6 a ha q X originalFirst x
  have hY (x) : |Y x| ≤ 1 := prefix_abs_le_one _ _ _ _ _ _
  have hOld (x) : |physicalProtectedPart (D := D) q X x .whole| ≤ 2*T := by
    change |clip T (overlap D.N (x.2.1 (X.original 2)) (x.2.1 (X.original 3)) -
      expectedSelfOverlap D q) - clipMean D q| ≤ _
    have hclip := abs_clip_le_radius hT
      (overlap D.N (x.2.1 (X.original 2)) (x.2.1 (X.original 3)) - expectedSelfOverlap D q)
    have hm : |clipMean D q| ≤ T := abs_clipMean_le_radius D q
    exact (abs_sub _ _).trans (by linarith only [hclip, hm])
  have hMean : |∫ x, U x ∂μ| ≤ 2*T := by
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := U)
        (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hU x)
  have h₁ (x) : |(F x).1| ≤ 4*T := by
    cases raw
    · change |U x - ∫ y, U y ∂μ| ≤ _
      exact (abs_sub _ _).trans (by linarith only [hU x, hMean])
    · change |physicalProtectedPart (D := D) q X x .whole * Y x - U x| ≤ _
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have hprod := mul_le_mul (hOld x) (hY x) (abs_nonneg _) (by positivity : 0 ≤ 2*T)
      linarith only [hprod, hU x]
  have h₂ (x) : |(F x).2| ≤ 2 :=
    freshPart_abs_le_two D G (if originalFirst then X.second else X.first) x.1 x.2.1
      (x.2.2 (if originalFirst then 2 else 1)) fresh
  have hProd (x) : |(F x).1 * (F x).2| ≤ 8*T := by
    rw [abs_mul]
    exact (mul_le_mul (h₁ x) (h₂ x) (abs_nonneg _) (by positivity : 0 ≤ 4*T)).trans_eq (by ring)
  change |∫ x, (F x).1 * (F x).2 ∂μ| ≤ _
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => (F x).1 * (F x).2)
      (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hProd x)

theorem reservedTinyPiece_price_abs_leV4 (rows : RowKernelStatement)
    {D : Trial} {π : Measure (Level × Level)} {a : ℝ} (ha : 0 ≤ a) {exterior : Set (Level × Level)}
    {paired : ReservedPairedAppendsV3 D exterior} {key : ReservedSourceKeyV2} {raw : Bool}
    (P : ReservedPairedNativePieceV3 D π a raw paired key) :
    |P.price| ≤ (8 * signedMesh D) * P.variation.real univ := by
  let μ := P.native.paying.law
  let c := P.native.paying.coefficient
  let J := fun y : key.Labels => reservedReplacementMoment (D := D) y.1.2 a
    (P.native.source y).reservedSummand key.originalFirst key.freshPart raw
  have hvar : P.variation.real univ = ∫ z, ‖c z‖ ∂μ := by
    dsimp only [ReservedPairedNativePieceV3.variation, MeasureTheory.measureReal_def]
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ,
      SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ P.integrableCoefficient,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      integral_norm_eq_lintegral_enorm P.integrableCoefficient.aestronglyMeasurable]
  rw [reservedPairedNativePiece_price_eq_momentsV2, hvar, ← integral_const_mul, ← Real.norm_eq_abs]
  change ‖∫ y, c y * J y ∂μ‖ ≤ _
  apply norm_integral_le_of_norm_le (P.integrableCoefficient.norm.const_mul _)
  exact .of_forall fun y => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (tiny_occupiedMoment_abs_leV4 rows y.1.2 ha
      (P.native.source y).reservedSummand key.originalFirst raw key.freshPart) (abs_nonneg _)).trans_eq
      (mul_comm _ _)

private theorem tiny_variation_finiteV4 {D : Trial} {π : Measure (Level × Level)} {a : ℝ}
    {exterior : Set (Level × Level)} {paired : ReservedPairedAppendsV3 D exterior}
    {key : ReservedSourceKeyV2} {raw : Bool} (P : ReservedPairedNativePieceV3 D π a raw paired key) :
    P.variation univ ≠ ⊤ := by
  dsimp only [ReservedPairedNativePieceV3.variation]
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ]
  exact measure_ne_top _ _

theorem reservedTinyLane_absCost_leV4 (rows : RowKernelStatement) (clocks : VarianceMapTransportStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} {π : Measure (Level × Level)}
    {i : ℕ} {C C₀ G V a : ℝ} (hC : 0 ≤ C) (dom : ReservedExteriorDomainV2 D K tag i π C G)
    (ha : signedMesh D ≤ a) (cover : ReservedReceiverCoverV2 D π i C₀ V (min a 1))
    (raw : Bool) (part : OverlapPart) (J : ℕ) :
    (∑ j, if (cover.pieces raw J j).route = .tiny ∧ (cover.pieces raw J j).key.freshPart = part then
      |(cover.pieces raw J j).term.price| else 0) ≤
      (16 * ((reservedThermalShapeSlotCountV4 : ℝ) * (C * (432 * D.β^4))) * C * D.β^2) *
        (a / signedMass D) := by
  let _ : IsFiniteMeasure π := by
    refine ⟨lt_top_iff_ne_top.2 ?_⟩
    intro he
    have hp := dom.2.2.2.1
    simp [Measure.real, he] at hp
  let B := (reservedThermalShapeSlotCountV4 : ℝ) * (C * (432 * D.β^4))
  let H := fun j : Fin (cover.count raw J) =>
    if (cover.pieces raw J j).route = .tiny then (cover.pieces raw J j).term.variation univ else 0
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hT : 0 ≤ signedMesh D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha₀ := hT.trans ha
  have hMul := reservedTinyOccurrence_leV4 cover raw J
    (reservedScalarSourceLaw_probabilityV4 rows clocks dom.1)
    (dom.2.2.2.2.2.1.mono fun _ hz => hz.2.2.2.2.1)
  have hH (j) : H j ≠ ⊤ := by
    dsimp only [H]
    split
    · exact tiny_variation_finiteV4 (cover.pieces raw J j).term
    · exact ENNReal.zero_ne_top
  have hTop : ENNReal.ofReal B * (π univ * ENNReal.ofReal (2/(D.N : ℝ))) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
  have hMass : (∑ j, (H j).toReal) ≤ B * (π.real univ * (2/(D.N : ℝ))) := by
    have h := ENNReal.toReal_mono hTop hMul
    rw [ENNReal.toReal_sum (fun j _ => hH j), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hπ : π.real univ ≤ C := by
    have hv : signedBand D i ≤ 1 := by
      by_contra! h
      have hFalse : ∀ᵐ _ ∂π, False :=
        dom.2.2.2.2.2.1.mono fun _ hz => (not_le_of_gt h) hz.2.2.1.1
      have hzero : π univ = 0 := by simpa [ae_iff] using hFalse
      have hpos := dom.2.2.2.1
      simp [Measure.real, hzero] at hpos
    exact dom.2.2.2.2.1.trans ((mul_le_mul_of_nonneg_left hv hC).trans_eq (mul_one _))
  have hM : 0 < signedMass D := by
    have hρ := dom.2.1
    have hβ := D.positiveBeta
    unfold signedMass clockMass fieldSpeed
    positivity
  have hscale : a / (D.N : ℝ) ≤ D.β^2 * (a / signedMass D) := by
    have hf : a / (D.N : ℝ) = D.β^2 * (a / signedMass D) * D.ρ := by
      unfold signedMass clockMass fieldSpeed
      field_simp [hN.ne', D.positiveBeta.ne', dom.2.1.ne']
    rw [hf]
    exact mul_le_of_le_one_right (by positivity) D.timeRange.2
  calc
    _ ≤ ∑ j, (8*signedMesh D) * (H j).toReal := by
      apply Finset.sum_le_sum
      intro j _
      let P := cover.pieces raw J j
      change (if P.route = .tiny ∧ P.key.freshPart = part then |P.term.price| else 0) ≤
        (8*signedMesh D) * (H j).toReal
      by_cases ht : P.route = .tiny
      · have hH' : H j = P.term.variation univ := ite_eq_left ht
        rw [hH']
        by_cases hp : P.key.freshPart = part
        · rw [ite_eq_left (And.intro ht hp)]
          exact reservedTinyPiece_price_abs_leV4 rows (le_min ha₀ zero_le_one) P.term
        · rw [ite_eq_right (show ¬ (P.route = .tiny ∧ P.key.freshPart = part) from fun h => hp h.2)]
          positivity
      · have hH' : H j = 0 := ite_eq_right ht
        rw [hH', ite_eq_right (show ¬ (P.route = .tiny ∧ P.key.freshPart = part) from fun h => ht h.1)]
        simp
    _ ≤ (8*signedMesh D) * (B * (π.real univ * (2/(D.N : ℝ)))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hMass (by positivity)
    _ ≤ (8*a) * (B * (C * (2/(D.N : ℝ)))) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hπ (by positivity)) hB)
        (by positivity) (by positivity)
    _ = (16*B*C) * (a/(D.N : ℝ)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 16*B*C)).trans_eq (by ring)

end SKUpper
