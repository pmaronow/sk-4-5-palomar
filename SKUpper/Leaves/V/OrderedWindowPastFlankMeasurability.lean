module
public import SKUpper.Statements.II.SpinMomentsBrackets
public import SKUpper.Statements.V.OrderedWindowIdentityParts

open MeasureTheory Set
open scoped Topology BigOperators
set_option maxHeartbeats 1000000

public theorem SKUpper.orderedFlankPastMeasurable_of_spinMomentsBrackets
    (h : SpinMomentsBracketsStatement) (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (πminus πplus : ProbabilityMeasure Level) (l : Level)
    (hcore : windowCoreLevel πminus πplus l) :
    let 𝓕 := augmentedPast (physicalLaw D) (observedPast D) l
    Measurable[MeasurableSpace.prod
      (inferInstance : MeasurableSpace {q : Level // q ≤ l}) 𝓕]
      (fun z : {q : Level // q ≤ l} × Sample D => spinMean D z.1.val z.2.1) ∧
    Measurable[𝓕] (windowFlankDistance D πminus l) := by
  have hmat := h.2.1 D hN hρ
  obtain ⟨F, hF, _, _, _, hMart, _, _⟩ := h.2.2.2 D hN hρ
  dsimp only
  let 𝓕 : MeasurableSpace (Sample D) := augmentedPast (physicalLaw D) (observedPast D) l
  have hM (q : Level) (hq : q ≤ l) : StronglyMeasurable[𝓕]
      (fun z : Sample D => spinMean D q z.1) := by
    have hs := hMart.stronglyAdapted q
    have hs' := hs.mono (F.mono hq)
    have heq : (↑(F l) : MeasurableSpace (Sample D)) = 𝓕 := hF l
    exact heq ▸ hs'
  have hFirst : Measurable[MeasurableSpace.prod
      (inferInstance : MeasurableSpace {q : Level // q ≤ l}) 𝓕]
      (fun z : {q : Level // q ≤ l} × Sample D => spinMean D z.1.val z.2.1) := by
    letI : MeasurableSpace (Sample D) := 𝓕
    change Measurable (Function.uncurry
      (fun q : {q : Level // q ≤ l} => fun z : Sample D => spinMean D q.val z.1))
    apply measurable_uncurry_of_continuous_of_measurable
    · intro z
      exact (hmat.1 z).comp continuous_subtype_val
    · intro q
      exact (hM q.val q.property).measurable
  have hDisp : Measurable[MeasurableSpace.prod
      (inferInstance : MeasurableSpace {q : Level // q ≤ l}) 𝓕]
      (fun z : {q : Level // q ≤ l} × Sample D => windowDisplacement D l z.1.val z.2) := by
    letI : MeasurableSpace (Sample D) := 𝓕
    have hl : Measurable (fun z : {q : Level // q ≤ l} × Sample D =>
        spinMean D l z.2.1) := (hM l le_rfl).measurable.comp measurable_snd
    let scale : ℝ := (Real.sqrt (D.N : ℝ))⁻¹
    change Measurable (fun z : {q : Level // q ≤ l} × Sample D =>
      ‖scale • spinMean D l z.2.1 - scale • spinMean D z.1.val z.2.1‖ ^ 2)
    exact ((hl.const_smul scale).sub (hFirst.const_smul scale)).norm.pow_const 2
  have hSuppMinus : ∀ᵐ q ∂(πminus : Measure Level), q ≤ l := by
    filter_upwards [(πminus : Measure Level).support_mem_ae] with q hq
    exact hcore.1 q hq
  have hInt (z : Sample D) : windowFlankDistance D πminus l z =
      ∫ q : {q : Level // q ≤ l}, windowDisplacement D l q.val z ∂
        ((πminus : Measure Level).comap Subtype.val) := by
    unfold windowFlankDistance
    have hEq : (∫ q, windowDisplacement D l q z ∂(πminus : Measure Level)) =
        ∫ q, (Iic l).indicator (windowDisplacement D l · z) q ∂(πminus : Measure Level) := by
      apply integral_congr_ae
      filter_upwards [hSuppMinus] with q hq
      simp [Set.indicator_of_mem, hq]
    rw [hEq, integral_indicator measurableSet_Iic, ← integral_subtype_comap measurableSet_Iic]
    rfl
  have hDist : Measurable[𝓕] (windowFlankDistance D πminus l) := by
    letI : MeasurableSpace (Sample D) := 𝓕
    have hi : Measurable (fun z : Sample D => ∫ q : {q : Level // q ≤ l},
        windowDisplacement D l q.val z ∂((πminus : Measure Level).comap Subtype.val)) :=
      ((hDisp.comp measurable_swap).stronglyMeasurable.integral_prod_right'
        (ν := (πminus : Measure Level).comap Subtype.val)).measurable
    exact (funext hInt).symm ▸ hi
  exact ⟨hFirst, hDist⟩
