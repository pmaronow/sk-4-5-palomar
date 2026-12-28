module
public import UActualThermalFork
public import UTaggedThermal
public import SKUpper.Route.TwiceOriginalRankSections
import all SKUpper.Route.TwiceOriginalRankSections
import all SKUpper.Route.RetainedTwiceOriginalReducer
import all SKUpper.Assemblies.III.OriginalThermalSquaresV6
import all SKUpper.Assemblies.III.SingleForkMixedPartsV4
import all SKUpper.Assemblies.III.SingleForkRawParityV4
import all SKUpper.Native.PhysicalSummandForkMarginals
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter FourPapersCommon FiniteTerminalGenealogy
  QuantitativePaper QuantitativeFollowup SKUpper
open SKUpper.Marked (RawSample)
open scoped Classical ENNReal

namespace SKSharp

open private singleFork_taggedEntry_ae singleFork_taggedVertex_eq
  from SKUpper.Route.RetainedTwiceOriginalReducer
open private taggedTest_integrable from SKUpper.Route.TwiceOriginalRankSections
open private replicaLaw_map_thermalForkV6 from SKUpper.Assemblies.III.OriginalThermalSquaresV6
open private enteringSelf_physicalLawForkEntrance from SKUpper.Native.PhysicalSummandForkMarginals
open private replica_overlap_mean_ae from SKUpper.Assemblies.III.SingleForkRawParityV4
open private firstPart secondPart pairProduct_integrable measurable_enteringSelf abs_physicalPairPart_le
  partMoment_sum measurable_physicalPairPart enteringSelf_bounds from SKUpper.Assemblies.III.SingleForkMixedPartsV4

private theorem actualSingleFork_thermal_centered {D : Trial} (hρ : 0 < D.ρ) {H : HistoryTree 2}
    (X : ConnectedSummand H) (slot : Fin 3)
    (hne : (X.pair 0 1 slot).1 ≠ (X.pair 0 1 slot).2)
    (W : RowEntrance D.N → ℝ) (hW : Measurable W) {M : ℝ} (hb : ∀ p, |W p| ≤ M) :
    let ab := X.pair 0 1 slot
    (∫ y, W (y.1, y.2.2 slot) *
        physicalPairPart D X.history.original ab y.1 y.2.1 (y.2.2 slot) .thermal
      ∂physicalSummandLaw D X 0 1) = 0 := by
  intro ab
  let q := pairMeet X.history.original ab
  let read : ObservedTreeSample D.N X.arity 3 → RowEntrance D.N × (Configuration D.N × Configuration D.N) :=
    fun y => ((y.1, y.2.2 slot), y.2.1 ab.1, y.2.1 ab.2)
  have hread : Measurable read :=
    (measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)).prodMk
      (((measurable_pi_apply ab.1).comp measurable_snd.fst).prodMk
        ((measurable_pi_apply ab.2).comp measurable_snd.fst))
  let ov (p : Configuration D.N × Configuration D.N) := overlap D.N p.1 p.2
  let F : RowEntrance D.N × (Configuration D.N × Configuration D.N) → ℝ := fun y =>
    W y.1 * (ov y.2 - enteringSelf D q y.1.1 y.1.2)
  have hF : Measurable F := (hW.comp measurable_fst).mul
    (((measurable_of_finite ov).comp measurable_snd).sub ((measurable_enteringSelf D q).comp measurable_fst))
  let e := physicalLawForkEntrance D q
  let r : Sample D × (Configuration D.N × Configuration D.N) →
      RowEntrance D.N × (Configuration D.N × Configuration D.N) := fun y => (e y.1, y.2)
  have hr : Measurable r := ((measurable_physicalLawForkEntrance D q).comp measurable_fst).prodMk
    measurable_snd
  let Q := physicalLaw D
  let κ := terminalKernel D q
  let _ : IsProbabilityMeasure Q := vectorMeasureSpinPathLaw_probability _ _ _ _ (oldTimeBound D)
  let _ : IsMarkovKernel κ := vectorConditionalTerminalSpinKernel_markov _ _ _ _ (oldTimeBound D) q
  have hI : Integrable (F ∘ r) (Q ⊗ₘ (κ ×ₖ κ)) := by
    apply (integrable_const (M * 2)).mono' (hF.comp hr).aestronglyMeasurable
    refine .of_forall fun y => ?_
    change ‖W (e y.1) * (ov y.2 - enteringSelf D q (e y.1).1 (e y.1).2)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    have hOv := abs_vectorOverlap_le_one D.positiveSize y.2.1 y.2.2
    have hSelf := enteringSelf_bounds D q (e y.1).1 (e y.1).2
    have hR : |ov y.2 - enteringSelf D q (e y.1).1 (e y.1).2| ≤ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hSelf.1]
      simpa only [one_add_one_eq_two] using add_le_add hOv hSelf.2
    exact mul_le_mul (hb (e y.1)) hR (abs_nonneg _) ((abs_nonneg _).trans (hb (e y.1)))
  calc
    _ = ∫ y, F y ∂(physicalSummandLaw D X 0 1).map read :=
      (integral_map hread.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ y, F y ∂(replicaLaw D q).map r := by
      rw [actualSummand_map_thermalFork hρ X 0 1 slot hne, replicaLaw_map_thermalForkV6]
    _ = 0 := by
      rw [integral_map hr.aemeasurable hF.aestronglyMeasurable]
      change (∫ y, (F ∘ r) y ∂Q ⊗ₘ (κ ×ₖ κ)) = 0
      rw [Measure.integral_compProd hI]
      apply integral_eq_zero_of_ae
      filter_upwards [replica_overlap_mean_ae D hρ q] with p hO
      change (∫ z, W (e p) * (ov z - enteringSelf D q (e p).1 (e p).2) ∂(κ ×ₖ κ) p) = 0
      rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _), hO,
        integral_const, probReal_univ, smul_eq_mul, one_mul, enteringSelf_physicalLawForkEntrance D q,
        sub_self, mul_zero]

private theorem actualSingleFork_summand_gap {D : Trial} (hρ : 0 < D.ρ) {q : Level}
    (A : singleForkAppendsChoice D q) (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : singleForkLegalMoveV4 D A.val.base u)
    (hv : singleForkLegalMoveV4 D (u.apply A.val.first).after v)
    (h : singleForkTaggedV4 q (A.val.summand u v)) :
    let X := A.val.summand u v
    |physicalSourceMoment D X 0 1 (fun _ => 1) - singleForkPhysicalPrefixProduct D X| ≤
      physicalThermalSquare D q := by
  intro X
  let μ := physicalSummandLaw D X 0 1
  let G := X.history.original
  let _ : IsProbabilityMeasure μ := Marked.observedTreeLaw_probability (physicalRow D) G _ _
    ((Marked.normalizedRowLawsV3.1 _ _ (physicalSourceRow_admissible D)).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2)
  have hne₁ : X.first.1 ≠ X.first.2 :=
    fun e => (u.apply A.val.first).distinct ((v.apply (A.val.second u)).keep.spin_injective e)
  have hne₂ : X.second.1 ≠ X.second.2 := (v.apply (A.val.second u)).distinct
  have hsame := singleFork_taggedEntry_ae (D := D) X h (singleFork_taggedVertex_eq A u v hu hv h)
  have hm₁ : pairMeet G X.first = q := h.1.1
  have hm₂ : pairMeet G X.second = q := h.2.1
  dsimp only [G] at hm₁ hm₂
  let W (p : RowEntrance D.N) := enteringSelf D q p.1 p.2 - expectedSelfOverlap D q
  have hW : Measurable W := (measurable_enteringSelf D q).sub_const _
  have hWb (p : RowEntrance D.N) : |W p| ≤ 2 := by
    simpa only [physicalPairPart, hm₁, W] using
      abs_physicalPairPart_le D X.history.original X.first p.1 (fun _ => fun _ => default) p.2 .prefix
  have hzero₁ := actualSingleFork_thermal_centered hρ X 1 hne₁ W hW hWb
  have hzero₂ := actualSingleFork_thermal_centered hρ X 2 hne₂ W hW hWb
  have h₁ : (∫ y, firstPart D X .prefix y * secondPart D X .thermal y ∂μ) = 0 := by
    refine (integral_congr_ae ?_).trans hzero₂
    filter_upwards [hsame] with y hy
    change firstPart D X .prefix y * secondPart D X .thermal y =
      W (y.1, y.2.2 2) * secondPart D X .thermal y
    simp only [firstPart, physicalPairPart, hm₁, W, hy]
  have h₂ : (∫ y, firstPart D X .thermal y * secondPart D X .prefix y ∂μ) = 0 := by
    refine (integral_congr_ae ?_).trans hzero₁
    filter_upwards [hsame] with y hy
    change firstPart D X .thermal y * secondPart D X .prefix y =
      W (y.1, y.2.2 1) * firstPart D X .thermal y
    rw [mul_comm]
    simp only [secondPart, physicalPairPart, hm₂, W, hy]
  have mixed : singleForkPartMomentV4 D X .oneThermal = 0 := by
    change (∫ y, firstPart D X .prefix y * secondPart D X .thermal y +
      firstPart D X .thermal y * secondPart D X .prefix y ∂μ) = 0
    rw [integral_add (pairProduct_integrable D X .prefix .thermal)
      (pairProduct_integrable D X .thermal .prefix), h₁, h₂, add_zero]
  rw [partMoment_sum, mixed, zero_add,
    show singleForkPartMomentV4 D X .bothPrefixes = singleForkPhysicalPrefixProduct D X from rfl,
    add_sub_cancel_left]
  let t := firstPart D X .thermal
  let s := secondPart D X .thermal
  have hsq₁ : (∫ y, t y ^ 2 ∂μ) = physicalThermalSquare D q :=
    (actualSummand_thermalSquare_eq hρ X 0 1 1 hne₁).trans (congrArg _ hm₁)
  have hsq₂ : (∫ y, s y ^ 2 ∂μ) = physicalThermalSquare D q :=
    (actualSummand_thermalSquare_eq hρ X 0 1 2 hne₂).trans (congrArg _ hm₂)
  have ht : Integrable (fun y => t y ^ 2) μ := by
    refine ((integrable_const (4 : ℝ)).mono' ?_ (.of_forall fun y => ?_))
    · exact ((measurable_physicalPairPart D G X.first 1 .thermal).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_physicalPairPart_le D G X.first
        y.1 y.2.1 (y.2.2 1) .thermal) 2).trans_eq (by norm_num)
  have hs : Integrable (fun y => s y ^ 2) μ := by
    refine ((integrable_const (4 : ℝ)).mono' ?_ (.of_forall fun y => ?_))
    · exact ((measurable_physicalPairPart D G X.second 2 .thermal).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_physicalPairPart_le D G X.second
        y.1 y.2.1 (y.2.2 2) .thermal) 2).trans_eq (by norm_num)
  change |∫ y, t y * s y ∂μ| ≤ _
  calc
    _ ≤ ∫ y, |t y * s y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, (1 / 2 : ℝ) * (t y ^ 2 + s y ^ 2) ∂μ := by
      refine integral_mono (pairProduct_integrable D X .thermal .thermal).abs
        ((ht.add hs).const_mul _) fun y => ?_
      rw [abs_mul]
      nlinarith only [sq_nonneg (|t y| - |s y|), sq_abs (t y), sq_abs (s y)]
    _ = _ := by rw [integral_const_mul, integral_add ht hs, hsq₁, hsq₂]; ring

theorem actualTaggedThermal {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D)
    {q : Level} (hq : q ∈ physicalInterior) {L : ℝ} (hL : 0 ≤ L)
    (hOdd : SingleForkOddBlocksOnShellV4 S q L) :
    |S.bothOriginal q - S.taggedPrefix q| ≤
      (D.β^4/8)*(9198*L*(varianceMap D q:ℝ)+11184*cdf D q)*physicalThermalSquare D q := by
  let A := Marked.singleForkRealizedAppendsV4 q S.choices S.realized
  exact twiceTaggedThermal_bound clock mass S q hL hOdd
    ⟨taggedTest_integrable A hq false clock mass, taggedTest_integrable A hq true clock mass⟩
    (actualSingleFork_summand_gap clock.1.1 A)

end SKSharp
