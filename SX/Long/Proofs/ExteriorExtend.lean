module
public import SX.Long.Statements.Exterior
import HeatCompactChoiceLimit
import HeatCompactBound
import SpineOrder
import SitesNative
import ShortMixedObservable
import HeatEndpointCumulants
import HeatPairTrialMarginal
import KPlacementRectangleWeight
import ShortMixedSlotGate
import ShortMixedSlotFree
import ShortMixedAnchorRetime
import HeatTwoStampedRun

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter SKSharp.Heat CompactShape
open scoped Topology Classical

section Payoff

open SKUpper SKSharp.Heat.Sites SKSharp.LongTwig SKSharp.UpperFlank QuantitativePaper
  QuantitativeFollowup ProbabilityTheory SKSharp.Thermal SKSharp.Heat.Spine

private theorem clipMean_eq (D : Trial) (H : ℝ) (q : Level) :
    clipMeanAt D H q =
      ∫ z : Configuration D.N × Configuration D.N,
        SKUpper.clip H (overlap D.N z.1 z.2 - expectedSelfOverlap D q)
        ∂(replicaLaw D q).map Prod.snd := by
  let μ := physicalLaw D
  let κ := terminalKernel D q
  let _ : IsProbabilityMeasure μ :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let _ : IsMarkovKernel κ := vectorConditionalTerminalSpinKernel_markov
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  let f := fun z : Configuration D.N × Configuration D.N =>
    SKUpper.clip H (overlap D.N z.1 z.2 - expectedSelfOverlap D q)
  have hf : Measurable f := measurable_of_finite f
  have hi : Integrable (f ∘ Prod.snd) (μ ⊗ₘ (κ ×ₖ κ)) :=
    (Integrable.of_finite : Integrable f ((μ ⊗ₘ (κ ×ₖ κ)).map Prod.snd)).comp_measurable
      measurable_snd
  change (∫ p, pairClipAt D H q p ∂μ) = ∫ z, f z ∂(μ ⊗ₘ (κ ×ₖ κ)).map Prod.snd
  rw [integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  change (∫ p, pairClipAt D H q p ∂μ) = ∫ z, (f ∘ Prod.snd) z ∂(μ ⊗ₘ (κ ×ₖ κ))
  rw [Measure.integral_compProd hi]
  apply integral_congr_ae
  filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q] with p hp
  change pairClipAt D H q p = ∫ z, f z ∂(κ ×ₖ κ) p
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, pairClipAt]
  refine Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl fun τ _ => ?_)
  rw [Kernel.prod_apply, ← singleton_prod_singleton, measureReal_prod_prod]
  change (jointSpinWeight D q p σ * jointSpinWeight D q p τ) * f (σ,τ) =
    (κ p).real {σ} * (κ p).real {τ} * f (σ,τ)
  rw [show κ p = _ from hp]
  rfl

private theorem expected_cont (D : Trial) : Continuous (expectedSelfOverlap D) :=
  continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem clipMean_cont (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) : Continuous (clipMeanAt D H) := by
  let f : Level → Configuration D.N × Configuration D.N → ℝ := fun q ω =>
    SKUpper.clip H (overlap D.N ω.1 ω.2 - expectedSelfOverlap D q)
  let M : Finset Bool := {false, true}
  have hfc : ∀ ω : Configuration D.N × Configuration D.N, Continuous (fun q => f q ω) := fun ω =>
    (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.clip_cont H).comp
      (continuous_const.sub (expected_cont D))
  have he : ∀ q, clipMeanAt D H q = namedTrialEndpoint D hρ M
      (fun a => f q (readAssignment a false, readAssignment a true)) (Spine.pairSlot q false true) := by
    intro q
    rw [Spine.trialNamedEndpoint_pairFork D hρ q Bool.false_ne_true M (by simp [M]) (by simp [M]) (f q),
      clipMean_eq, integral_map measurable_snd.aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
  let S : CompactShape Bool := .fork (.cons (.leaf (false ::ₘ 0)) (.cons (.leaf (true ::ₘ 0)) .nil))
  have hS : ∀ q : Level, Spine.pairSlot q false true =
      CompactShape.realize S ((q, ((), ((), ()))) : clocks S) := fun _ => rfl
  refine continuous_iff_continuousAt.mpr fun q0 => ?_
  rw [ContinuousAt, he q0, hS q0]
  refine Tendsto.congr (fun q => by rw [he q, hS q]) ?_
  exact endpointValue_tendsto (trialCompleted D hρ) D.s tendsto_const_nhds monotone_id rfl
    continuous_id (fun q => fun t _ z => f q (readAssignment (readNames M t z) false,
      readAssignment (readNames M t z) true))
    (fun t _ z => f q0 (readAssignment (readNames M t z) false,
      readAssignment (readNames M t z) true)) S
    (q := fun q => ((q, ((), ((), ()))) : clocks S)) (Q := ((q0, ((), ((), ()))) : clocks S))
    ((clockTendsto_iff S _ _).mpr ((continuous_id.prodMk continuous_const).continuousAt.tendsto))
    (fun σ => (hfc _).continuousAt.tendsto)

private theorem seed_cont (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (w : O → Configuration D.N) :
    Continuous (fun q => LongTwig.seed D H q w) :=
  ((SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.clip_cont H).comp
    (continuous_const.sub (expected_cont D))).sub (clipMean_cont D hρ H)

private theorem joint_cont (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (A : Cavity.Labels)
    (t : CompactShape X) (σ : Outcome (Configuration D.N) t) :
    Continuous (fun z : Level × clocks t =>
      jointPhysicalTest D (LongTwig.seed D H z.1) A t z.2 σ) := by
  have h1 := jointPhysicalTest_continuous D (fun _ => (1:ℝ)) A t σ
  have h2 := seed_cont D hρ H (old (readName t σ))
  refine ((h2.comp continuous_fst).mul (h1.comp continuous_snd)).congr fun z => ?_
  simp only [jointPhysicalTest, one_mul]
  rfl

private theorem phys_cont (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (A : Cavity.Labels)
    (t : CompactShape X) :
    Continuous (fun z : Level × clocks t =>
      clippedProductMoment D hρ D.profile.val (LongTwig.seed D H z.1) A (CompactShape.realize t z.2)) := by
  let _ := clockSecondCountable t
  have hJ := joint_cont D hρ H A t
  refine continuous_iff_continuousAt.mpr fun z0 => ?_
  have hq : clockTendsto (𝓝 z0) t (fun z => z.2) z0.2 :=
    (clockTendsto_iff t _ _).mpr continuous_snd.continuousAt.tendsto
  have hF : ∀ σ, Tendsto (fun z : Level × clocks t => jointPhysicalTest D (LongTwig.seed D H z.1) A t z.2 σ)
      (𝓝 z0) (𝓝 (jointPhysicalTest D (LongTwig.seed D H z0.1) A t z0.2 σ)) :=
    fun σ => (hJ σ).continuousAt.tendsto
  have h := endpointValue_tendsto (trialCompleted D hρ) D.s (μs := fun _ => D.profile.val)
    tendsto_const_nhds monotone_id rfl continuous_id
    (fun z : Level × clocks t => jointPhysicalTest D (LongTwig.seed D H z.1) A)
    (jointPhysicalTest D (LongTwig.seed D H z0.1) A) t hq hF
  exact h

private theorem scalar_cont {n : ℕ} (Q : CompactRow n) (μ : Paper.ParisiMeasure)
    (L : (O → Bool) → ℝ) (A : Cavity.Labels) (t : CompactShape X) :
    Continuous (fun c : clocks t => scalarFactor Q μ L A (CompactShape.realize t c)) := by
  let _ := clockSecondCountable t
  refine continuous_iff_continuousAt.mpr fun c0 => ?_
  unfold scalarFactor
  apply Cavity.cumulant_tendsto A
  intro b U _
  exact endpointValue_tendsto Q.scalarModel Q.floor tendsto_const_nhds Q.levelClock_mono
    Q.levelClock_zero Q.levelClock_continuous (fun _ => scalarObservable L b U)
    (scalarObservable L b U) t ((clockTendsto_iff t _ _).mpr tendsto_id)
    (fun σ => tendsto_const_nhds)

private noncomputable def payoffC (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    (H : ℝ) (i j : ℕ) (q : Level) (V : Tree) : ℝ :=
  scalarFactor Q D.profile.val (pair (current false) (current true)) {i,j} V *
    clippedProductMoment D ht D.profile.val (LongTwig.seed D H q) {i,j} V

private theorem payoffC_cont (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    (H : ℝ) (i j : ℕ) (t : CompactShape X) :
    Continuous (fun z : Level × clocks t => payoffC D ht Q H i j z.1 (CompactShape.realize t z.2)) :=
  ((scalar_cont Q D.profile.val _ _ t).comp continuous_snd).mul (phys_cont D ht H _ t)

private theorem payoffC_bound (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    {H : ℝ} (hH : 0 ≤ H) (i j : ℕ) (q : Level) (V : Tree) :
    ‖payoffC D ht Q H i j q V‖ ≤
      cumulantBound ({i,j} : Cavity.Labels) * ((2*H)*2^({i,j} : Cavity.Labels).card) := by
  unfold payoffC
  rw [norm_mul]
  refine mul_le_mul ?_ (clippedProductMoment_bound D ht D.profile.val (LongTwig.seed D H q)
    (by positivity) (fun w => by
      rw [Real.norm_eq_abs]
      exact centeredPairClipAt_bound D hH q _ _) _ V) (norm_nonneg _) (by positivity)
  rw [Real.norm_eq_abs]
  exact abs_scalarFactor Q D.profile.val _ (fun w => (pair_abs _ _ w).le) _ V

private theorem pairTest_eq_payoffC (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    (H : ℝ) (i j : ℕ) (q : Level) :
    pairTest D ht Q (current false) (current true) (LongTwig.seed D H q) i j =
      payoffC D ht Q H i j q := by
  funext V
  have hfam : productEndpointFamily D id (LongTwig.seed D H q) {i,j} =
      jointPhysicalTest D (LongTwig.seed D H q) {i,j} := by
    funext t c z
    rw [jointPhysicalTest_realize]
    rfl
  simp only [pairTest, endpointCubicTest, payoffC, endpointProductMoment, clippedProductMoment, hfam]

end Payoff

section Slots

open SKSharp.Heat.Placement

variable {Y : Type}

private theorem slotsAE_patch {ν : Measure ClockLevel} (P : Times → Prop) (I : Finset ClockLevel)
    (τ : Times) (l : List ClockLevel) (hl : ∀ q ∈ l, q ∉ I) (σ : Times)
    (h : SlotsAE ν P l (patchTimes I σ τ)) : SlotsAE ν (fun σ => P (patchTimes I σ τ)) l σ := by
  induction l generalizing σ with
  | nil => exact h
  | cons q l ih =>
    change ∀ᵐ r ∂ν, SlotsAE ν P l (Function.update (patchTimes I σ τ) q r) at h
    change ∀ᵐ r ∂ν, SlotsAE ν _ l (Function.update σ q r)
    refine h.mono fun r hr => ?_
    rw [← patchTimes_update I σ τ (hl q List.mem_cons_self)] at hr
    exact ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) _ hr

private theorem slots_cont {X : Type} [TopologicalSpace Y] [FirstCountableTopology Y]
    {w : CompactWeights} [IsFiniteMeasure w.free] (hν : ∀ p, w.free {p} = 0)
    (hL : Continuous w.left) (hR : Continuous w.right)
    (R : Route X) (hc : ∀ d ∈ R.draws, d.Clean) (I : Finset ClockLevel)
    (hI : ∀ q ∈ R.freeSlots, q ∉ I) (σ : Times) (τ : Y → Times)
    (hτ : ∀ c, Continuous (fun y => τ y c)) (F : Y → CompactTree X → ℝ)
    (hF : ∀ t : CompactShape X,
      Continuous (fun z : Y × clocks t => F z.1 (CompactShape.realize t z.2)))
    (C B : ℝ) (hFb : ∀ y V, ‖F y V‖ ≤ C) (hB : ∀ ρ, ‖R.factor w ρ‖ ≤ B) :
    Continuous (fun y => integrateSlots w.free (R.panel w (F y)) R.freeSlots
      (patchTimes I σ (τ y))) := by
  refine continuous_iff_continuousAt.mpr fun y0 => ?_
  have he : ∀ y, integrateSlots w.free (R.panel w (F y)) R.freeSlots (patchTimes I σ (τ y)) =
      integrateSlots w.free (fun ρ => R.panel w (F y) (patchTimes I ρ (τ y))) R.freeSlots σ :=
    fun y => (integrateSlots_patch _ _ _ I hI σ (τ y)).symm
  unfold ContinuousAt
  simp_rw [he]
  have hMeasF (y : Y) : TreeTestMeasurable (fun _ : Unit => F y) := fun P => by
    let _ := clockBorel P
    exact ((hF P).comp (continuous_const.prodMk continuous_id)).measurable.comp measurable_snd
  have hFac : Measurable (fun ρ => R.factor w ρ) := by
    unfold Route.factor
    induction R.draws with
    | nil => exact measurable_const
    | cons d _ ih =>
      simpa only [List.map_cons, List.prod_cons, Pi.mul_def] using
        (d.measurable_gate hL.measurable hR.measurable).mul ih
  apply tendsto_integrateSlots R.freeSlots σ _ _ (B*C)
  · intro y
    have hp : Measurable (fun ρ : Times => patchTimes I ρ (τ y)) :=
      (measurable_patchTimes I).comp (measurable_id.prodMk measurable_const)
    exact (hFac.mul (times_eval (F y) (hMeasF y) R.tree)).comp hp
  · intro y ρ
    rw [Route.panel, norm_mul]
    exact mul_le_mul (hB _) (hFb _ _) (norm_nonneg _) ((norm_nonneg _).trans (hB ρ))
  have hSep := slotsAE_patch _ I (τ y0) R.freeSlots hI σ
    (R.slotsAE_separated hν hc (patchTimes I σ (τ y0)))
  refine SlotsAE.mono R.freeSlots σ hSep ?_
  intro ρ hρ
  have hT : ∀ c, Tendsto (fun y => patchTimes I ρ (τ y) c) (𝓝 y0)
      (𝓝 (patchTimes I ρ (τ y0) c)) := by
    intro c
    by_cases hcI : c ∈ I
    · simp only [patchTimes_of_mem _ _ _ hcI]
      exact (hτ c).continuousAt.tendsto
    · simp only [patchTimes_of_nmem _ _ _ hcI]
      exact tendsto_const_nhds
  have hFac' := R.factor_tendsto hL hR (fun y => patchTimes I ρ (τ y)) _ hT hρ
  let S := (shapeOf R.tree).1
  let p := (shapeOf R.tree).2
  have hMap (g : Times) : R.tree.retimeClocks g = CompactShape.realize S (mapClocks g S p) := by
    rw [realize_mapClocks_retime, show CompactShape.realize S p = R.tree from realize_shapeOf R.tree]
  have hClk : Tendsto (fun y => mapClocks (patchTimes I ρ (τ y)) S p) (𝓝 y0)
      (𝓝 (mapClocks (patchTimes I ρ (τ y0)) S p)) :=
    (clockTendsto_iff S _ _).mp (treeClockTendsto_retime S p hT)
  have hTest : Tendsto (fun y => F y (R.tree.retimeClocks (patchTimes I ρ (τ y)))) (𝓝 y0)
      (𝓝 (F y0 (R.tree.retimeClocks (patchTimes I ρ (τ y0))))) := by
    simp_rw [hMap]
    exact (hF S).continuousAt.tendsto.comp (tendsto_id.prodMk_nhds hClk)
  simpa only [Route.panel] using hFac'.mul hTest

end Slots

section Main

open SKUpper SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.LongTwig SKSharp.Long
  SKSharp.Long.Exterior

private theorem row_H_nonneg (d : Row) : 0 ≤ d.H := by
  unfold Row.H rankWidth Row.r Row.A
  apply mul_nonneg
  · unfold radius
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · apply Real.rpow_nonneg
    exact div_nonneg d.ht.1.le (by unfold hardStart; positivity)

private theorem clocks_cont (f : Panel) (c : ClockLevel) :
    Continuous (fun z : LongList => f.clocks z c) := by
  unfold Panel.clocks
  by_cases hp : c = f.pivot
  · subst hp
    simp only [Function.update_self]
    exact continuous_fst
  · simp only [Function.update_of_ne hp]
    by_cases ho : c = f.old
    · subst ho
      simp only [Function.update_self]
      exact continuous_snd
    · simp only [Function.update_of_ne ho]
      exact continuous_const

private theorem route_cont (d : Row) (f : Panel) (r : Route X) (hr : r ∈ f.all) :
    Continuous (fun z => route d f r z) := by
  let ν := freeMeasure d.D
  let w := CompactWeights.ofFree d.D.s ν
  have _ : IsFiniteMeasure ν := by unfold ν freeMeasure; infer_instance
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have hν : ∀ p, ν {p} = 0 := Placement.trialFree_atomless d.D d.hc.2.2.2.2.1 d.geo.mass
  have hW := ofFree_continuous d.D.s hν
  have hU : Unused 0 f.base f.slots := f.comb.fresh
  have hI : ∀ q ∈ r.freeSlots, q ∉ f.base.forkNodes := by
    intro q hq
    obtain ⟨z, hz, hEq⟩ := List.mem_map.mp ((freeSlots_sub hr).subset hq)
    exact hEq ▸ (hU.2 z hz).2
  have h1 : TreeTestMeasurable (fun _ : Unit => fun _ : CompactTree X => (1:ℝ)) :=
    fun _ => measurable_const
  obtain ⟨B, _, hB⟩ := (r.regular_panel (CompactWeights.ofFree_bounded d.D.s ν)
    hW.1.measurable hW.2.measurable h1 zero_le_one (fun _ => by simp) hr).bound
  have hB' : ∀ ρ, ‖r.factor w ρ‖ ≤ B := fun ρ => by
    simpa only [Route.panel, mul_one] using hB ρ
  have hcont := slots_cont (Y := LongList) (w := w) hν hW.1 hW.2 r (r.clean_draws hU hr)
    f.base.forkNodes hI (Function.update (Function.update id 0 0) 1 1) f.clocks
    (clocks_cont f) (fun z => payoffC d.D d.ht.1 d.Q d.H f.i f.j z.2)
    (fun t => (payoffC_cont d.D d.ht.1 d.Q d.H f.i f.j t).comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    _ B (fun z V => payoffC_bound d.D d.ht.1 d.Q (row_H_nonneg d) f.i f.j z.2 V) hB'
  refine hcont.congr fun z => ?_
  unfold route pairRoute oldClip
  rw [pairTest_eq_payoffC]
  rfl

public theorem ExteriorExtend : SKSharp.Long.Exterior.ExtendStatement := by
  intro d f
  refine ⟨regular d f, ?_, fun _ _ => rfl⟩
  apply Continuous.continuousOn
  unfold regular
  exact continuous_list_sum f.rest fun r hr => route_cont d f r (List.mem_filter.mp hr).1

end Main

end SKSharp.Long.Proofs
