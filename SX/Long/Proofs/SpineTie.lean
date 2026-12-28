module
public import SX.Long.Statements.SpineRoutes
import HeatNamedContinuity
import HeatPairTrialMarginal
import HeatCubicEndpointFamily
import ShortMixedSlotFree
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace SKSharp.Long.Proofs

open Filter MeasureTheory ProbabilityTheory Set
open SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.Sites Heat.Placement Heat.CompactShape Heat.MarkedNames
open UpperFlank Thermal SKSharp.Long.Spine
open scoped Classical ENNReal Topology

noncomputable section

set_option maxHeartbeats 600000

private theorem overlap_cont (D : Trial) : Continuous (expectedSelfOverlap D) :=
  continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private def pairTest (D : Trial) (H : ℝ) (q : Level) (a : Path.PairSpin D) : ℝ :=
  SKUpper.clip H (overlap D.N a.1 a.2 - expectedSelfOverlap D q)

private theorem pairTest_cont (D : Trial) (H : ℝ) (a : Path.PairSpin D) :
    Continuous (fun q => pairTest D H q a) :=
  (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.clip_cont H).comp
    (continuous_const.sub (overlap_cont D))

private theorem clipMean_replica (D : Trial) (H : ℝ) (q : Level) :
    clipMeanAt D H q = ∫ ω, pairTest D H q ω.2 ∂replicaLaw D q := by
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsMarkovKernel (terminalKernel D q) := by unfold terminalKernel; infer_instance
  let _ : IsProbabilityMeasure (replicaLaw D q) := by unfold replicaLaw; infer_instance
  let F := pairTest D H q
  have hi : Integrable (fun ω : ForkSample D => F ω.2) (replicaLaw D q) :=
    (Integrable.of_finite : Integrable F ((replicaLaw D q).map Prod.snd)).comp_measurable
      measurable_snd
  have hcomp := Measure.integral_compProd (μ := physicalLaw D)
    (κ := terminalKernel D q ×ₖ terminalKernel D q) hi
  change (∫ ω, F ω.2 ∂replicaLaw D q) = _ at hcomp
  change _ = ∫ ω, F ω.2 ∂replicaLaw D q
  rw [hcomp]
  unfold clipMeanAt
  apply integral_congr_ae
  filter_upwards [vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q] with z hz
  change pairClipAt D H q z = ∫ a, F a ∂((terminalKernel D q ×ₖ terminalKernel D q) z)
  rw [Kernel.prod_apply, integral_fintype (Integrable.of_finite (f := F)), Fintype.sum_prod_type]
  unfold pairClipAt
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  have hw (σ : Configuration D.N) :
      jointSpinWeight D q z σ = (terminalKernel D q z).real {σ} :=
    (congrArg (fun m : Measure (Configuration D.N) => m.real {σ}) hz).symm
  rw [← singleton_prod_singleton, measureReal_prod_prod, hw σ, hw τ]
  rfl

private theorem clipMean_cont (D : Trial) (ht : 0 < D.ρ) (H : ℝ) :
    Continuous (clipMeanAt D H) := by
  let M : Finset Bool := {false, true}
  let T (q : Level) := Heat.Spine.pairSlot q false true
  let S := (shapeOf (T 0)).1
  let c (q : Level) : clocks S := (q, ((), ((), ())))
  let F (q : Level) (a : Assignment (Configuration D.N) M) :=
    pairTest D H q (readAssignment a false, readAssignment a true)
  have hc : Continuous c := continuous_id.prodMk continuous_const
  have he := Heat.Spine.namedTrialEndpoint_continuous D ht M S c hc F
    (fun a => pairTest_cont D H (readAssignment a false, readAssignment a true))
  refine he.congr fun q => ?_
  change Heat.Spine.namedTrialEndpoint D ht M (F q) (T q) = clipMeanAt D H q
  rw [clipMean_replica]
  exact Heat.Spine.trialNamedEndpoint_pairFork D ht q Bool.false_ne_true M
    (by simp [M]) (by simp [M]) (pairTest D H q)

private theorem args_cont (d : Row) : Continuous (args d.D d.H) := by
  have htime : Continuous (fun z : LongList => ((fun _ : Fin 1 => z.2), z.1)) :=
    (continuous_pi fun _ => continuous_snd).prodMk continuous_fst
  refine htime.prodMk (continuous_pi fun w => ?_)
  exact (pairTest_cont d.D d.H (w (some 0, false), w (some 0, true))).comp continuous_snd
    |>.sub ((clipMean_cont d.D d.ht.1 d.H).comp continuous_snd)

private theorem args_test_bound (d : Row) (hH : 0 ≤ d.H) (z : LongList) (w : JointName 1 → Configuration d.D.N) :
    ‖(args d.D d.H z).2 w‖ ≤ 2 * d.H := by
  let _ : IsProbabilityMeasure (physicalLaw d.D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hMean : ‖clipMeanAt d.D d.H z.2‖ ≤ d.H := by
    exact (norm_integral_le_of_norm_le_const (.of_forall fun a => by
      rw [Real.norm_eq_abs]
      exact pairClipAt_abs_le d.D hH z.2 a)).trans_eq (by rw [probReal_univ, mul_one])
  change ‖SKUpper.clip d.H _ - clipMeanAt d.D d.H z.2‖ ≤ 2 * d.H
  have hclip (x : ℝ) : ‖SKUpper.clip d.H x‖ ≤ d.H := by
    rw [Real.norm_eq_abs]
    exact clip_abs_bound hH
  calc
    _ ≤ ‖SKUpper.clip d.H _‖ + ‖clipMeanAt d.D d.H z.2‖ := norm_sub_le _ _
    _ ≤ d.H + d.H := add_le_add (hclip _) hMean
    _ = 2 * d.H := by ring

private def restoredTest (d : Row) (z : LongList) : EndpointObservable d.D.N N :=
  fun S c => jointPhysicalTest d.D (args d.D d.H z).2 {0, 1} S (CompactShape.clip 0 S c)

private theorem raw_actual_eq (d : Row) (z : LongList) (T : Tree) :
    raw d true z T = endpointValue (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      id (restoredTest d z) T := by
  let S := (shapeOf T).1
  let c := (shapeOf T).2
  rw [← show CompactShape.realize S c = T from realize_shapeOf T]
  change productMoment d.D d.ht.1 (args d.D d.H z).2 {0, 1}
    (Rearranged.restore id 0 (CompactShape.realize S c)) = _
  simp only [productMoment, Rearranged.restore_realize, mapClocks_id,
    CompactTree.namedEval_realize, endpointValue_realize, restoredTest]
  exact (integral_congr_ae (.of_forall
    (jointPhysicalTest_realize d.D _ _ S (CompactShape.clip 0 S c)))).symm

private theorem raw_cont (d : Row) (S : CompactShape N) :
    Continuous (fun v : LongList × clocks S =>
      raw d true v.1 (CompactShape.realize S v.2)) := by
  let _ := clockSecondCountable S
  simp only [raw_actual_eq]
  apply continuous_iff_continuousAt.mpr
  intro v
  apply endpointValue_tendsto (trialCompleted d.D d.ht.1) d.D.s tendsto_const_nhds
    monotone_id rfl continuous_id (fun w => restoredTest d w.1) (restoredTest d v.1) S
    ((clockTendsto_iff S _ _).mpr continuous_snd.continuousAt.tendsto)
  intro σ
  let w := old (readName S σ)
  have htest : Continuous (fun p : LongList × clocks S => (args d.D d.H p.1).2 w) :=
    (continuous_apply w).comp (args_cont d).snd |>.comp continuous_fst
  have hc : Continuous (fun p : LongList × clocks S => CompactShape.clip 0 S p.2) :=
    (continuous_clip S).comp (continuous_const.prodMk continuous_snd)
  have hm := (jointPhysicalTest_continuous d.D (fun _ : O → Configuration d.D.N => 1)
    {0, 1} S σ).comp hc
  have hlim := (htest.continuousAt.tendsto (x := v)).mul (hm.continuousAt.tendsto (x := v))
  simpa only [restoredTest, jointPhysicalTest, one_mul, w, Function.comp_apply] using hlim

private theorem raw_bound (d : Row) (hH : 0 ≤ d.H) (z : LongList) (T : Tree) :
    ‖raw d true z T‖ ≤ 2 * d.H * 2 ^ ({0, 1} : Finset ℕ).card := by
  let S := (shapeOf T).1
  let c := (shapeOf T).2
  rw [raw_actual_eq, ← show CompactShape.realize S c = T from realize_shapeOf T,
    endpointValue_realize, mapClocks_id]
  let _ := spinLaw_probability (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s S
    (CompactShape.clip 0 S c)
  refine (norm_integral_le_of_norm_le_const (.of_forall ?_)).trans_eq (by rw [probReal_univ, mul_one])
  exact jointPhysicalTest_bound d.D _ (by positivity) (args_test_bound d hH z) _ _ _

private def treeCharge (d : Row) (z : LongList) (T : Tree) : ℝ :=
  coef d true * projectedScalarFactor d.D left right 0 1 T * raw d true z T

private theorem treeCharge_cont (d : Row) (S : CompactShape N) :
    Continuous (fun v : LongList × clocks S => treeCharge d v.1 (CompactShape.realize S v.2)) :=
  (continuous_const.mul ((projectedScalarFactor_cont d.D d.hc left right 0 1 S).comp
    continuous_snd)).mul (raw_cont d S)

private theorem treeCharge_bound (d : Row) (hH : 0 ≤ d.H) (z : LongList) (T : Tree) :
    ‖treeCharge d z T‖ ≤ ‖coef d true‖ * 6 * (2 * d.H * 2 ^ ({0, 1} : Finset ℕ).card) := by
  rw [treeCharge, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (projectedScalarFactor_bound d.D left right 0 1 T)
    (norm_nonneg _)) (raw_bound d hH z T) (norm_nonneg _) (by positivity)

private theorem stamp_eq {i j : Fin 6} : stamp i = stamp j ↔ i = j := by
  constructor
  · intro h
    have h' : ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 := congrArg Subtype.val h
    have he : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast he)
  · rintro rfl
    rfl

private theorem stamp_ne_zero (i : Fin 6) : stamp i ≠ 0 := by
  intro h
  have h' : ((i.val : ℝ) + 1) / 8 = 0 := congrArg Subtype.val h
  have hp : (0 : ℝ) < ((i.val : ℝ) + 1) / 8 := by positivity
  linarith

private theorem initial_forks (x : Level) (hx : x ∈ Spine.initial.forkNodes) :
    x = stamp 0 ∨ x = stamp 1 := by
  simpa [Spine.initial, jointTree, jointPast, combTree, comb, Heat.Spine.pairChart,
    Scalar.scalarPairTree, Heat.Spine.plug, CompactTree.forkNodes, CompactTree.forestForkNodes,
    CompactForest.append, CompactTree.twig, List.ofFn_succ, List.ofFn_zero] using hx

private theorem unused_initial : Unused (0 : Level) Spine.initial insertions := by
  refine ⟨by simp [insertions, stamp_eq], fun x hx => ?_⟩
  simp only [insertions, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    refine ⟨stamp_ne_zero _, fun hf => ?_⟩ <;>
    rcases initial_forks _ hf with h | h <;>
    exact absurd (stamp_eq.mp h) (by decide)

private theorem free_ne_stamps (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial)
    {x : Level} (hx : x ∈ r.freeSlots) : x ≠ stamp 0 ∧ x ≠ stamp 1 := by
  have hs := (freeSlots_sub hr).subset hx
  exact ⟨fun he => by simp [he, insertions, stamp_eq] at hs,
    fun he => by simp [he, insertions, stamp_eq] at hs⟩

private instance freeFinite (d : Row) : IsFiniteMeasure (freeMeasure d.D) :=
  parisiFreeMeasure_finite d.D.profile.val d.D.s

private theorem free_atomless (d : Row) (hnorm : NormalizeStatement) (q : Level) :
    freeMeasure d.D {q} = 0 :=
  (hnorm.1 d.D d.m d.hm d.size d.ht d.hc d.geo.mass).2.2.1 q

private def innerLaw (d : Row) (r : Rte) : Measure Level :=
  if old r then Measure.dirac 0 else freeMeasure d.D

private instance innerLaw_finite (d : Row) (r : Rte) : IsFiniteMeasure (innerLaw d r) := by
  unfold innerLaw
  split <;> infer_instance

private instance auxLaw_finite (d : Row) (r : Rte) : IsFiniteMeasure (auxLaw d r) := by
  unfold auxLaw
  infer_instance

private abbrev SlotIndex (r : Rte) := Option ↥(outerSlots r)

private def slotLaws (d : Row) (r : Rte) : SlotIndex r → Measure Level
  | none => innerLaw d r
  | some _ => freeMeasure d.D

private instance slotLaws_finite (d : Row) (r : Rte) (i : SlotIndex r) :
    IsFiniteMeasure (slotLaws d r i) := by
  cases i <;> unfold slotLaws <;> infer_instance

private def clockSource (r : Rte) (z : LongList) (x : Level) : Level ⊕ SlotIndex r :=
  if x = stamp 0 then .inl z.2 else if x = stamp 1 then .inl z.1
  else if x = split r then .inr none
  else if hx : x ∈ outerSlots r then .inr (some ⟨x, hx⟩) else .inl x

private def slotClocks (r : Rte) (z : LongList) (f : SlotIndex r → Level) : Times :=
  fun x => Sum.elim id f (clockSource r z x)

private theorem slotClocks_assign (d : Row) (r : Rte) (z : LongList) (f : SlotIndex r → Level) :
    slotClocks r z f = assign d true 0 r (fun i => f (some i)) z (f none) := by
  funext x
  simp only [slotClocks, clockSource, assign, clockAt]
  split_ifs <;> rfl

private theorem source_index (r : Rte) (z : LongList) {x : Level} {i : SlotIndex r}
    (h : clockSource r z x = .inr i) : x = i.elim (split r) Subtype.val := by
  unfold clockSource at h
  split_ifs at h <;> cases h <;> first | assumption | rfl

private theorem fresh_source (d : Row) (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial)
    (hν : ∀ p, freeMeasure d.D {p} = 0) (z : LongList) {x : Level} (hx : x ∈ r.freeSlots) :
    ∃ i, clockSource r z x = .inr i ∧ ∀ p, slotLaws d r i {p} = 0 := by
  obtain ⟨h0, h1⟩ := free_ne_stamps r hr hx
  by_cases hs : x = split r
  · have ho : ¬old r := fun h => h0 (hs.trans h)
    exact ⟨none, by simp only [clockSource, ite_eq_right h0, ite_eq_right h1, ite_eq_left hs],
      by simpa [slotLaws, innerLaw, ho] using hν⟩
  · have hm : x ∈ outerSlots r := Finset.mem_erase.mpr ⟨hs, List.mem_toFinset.mpr hx⟩
    exact ⟨some ⟨x, hm⟩, by simp [clockSource, h0, h1, hs, hm], hν⟩

private theorem ae_slots_ne {ι : Type} [Fintype ι] (μ : ι → Measure Level)
    [∀ i, SigmaFinite (μ i)] {i j : ι} (hij : i ≠ j) (hμ : ∀ p, μ i {p} = 0) :
    ∀ᵐ f ∂Measure.pi μ, f i ≠ f j := by
  let p : ι → Prop := fun k => k = j
  let _ : DecidablePred p := fun k => Classical.propDecidable (p k)
  let i' : {k // ¬p k} := ⟨i, hij⟩
  let j' : Subtype p := ⟨j, rfl⟩
  have hm₁ : Measurable (fun w : (Subtype p → Level) × ({k // ¬p k} → Level) => w.1 j') :=
    (measurable_pi_apply j').comp measurable_fst
  have hm₂ : Measurable (fun w : (Subtype p → Level) × ({k // ¬p k} → Level) => w.2 i') :=
    (measurable_pi_apply i').comp measurable_snd
  have hE := (measurePreserving_piEquivPiSubtypeProd μ p).quasiMeasurePreserving
  refine hE.ae (p := fun w => w.2 i' ≠ w.1 j') ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hm₂ hm₁).compl).2
  refine .of_forall fun a => ?_
  change ∀ᵐ g ∂Measure.pi (fun k : {k // ¬p k} => μ k.val), g i' ≠ a j'
  exact (Measure.tendsto_eval_ae_ae (μ := fun k : {k // ¬p k} => μ k.val) (i := i')).eventually
    (ae_time_ne hμ (a j'))

private theorem ae_source_ne_const (d : Row) (r : Rte) (z : LongList) {x : Level}
    {i : SlotIndex r} (hi : clockSource r z x = .inr i) (hμ : ∀ p, slotLaws d r i {p} = 0)
    (c : Level) : ∀ᵐ f ∂Measure.pi (slotLaws d r), slotClocks r z f x ≠ c := by
  simpa only [slotClocks, hi, Sum.elim_inr] using
    (Measure.tendsto_eval_ae_ae (i := i)).eventually (ae_time_ne hμ c)

private theorem ae_source_ne_source (d : Row) (r : Rte) (z : LongList) {x y : Level}
    {i : SlotIndex r} (hi : clockSource r z x = .inr i) (hμ : ∀ p, slotLaws d r i {p} = 0)
    (hxy : x ≠ y) : ∀ᵐ f ∂Measure.pi (slotLaws d r), slotClocks r z f x ≠ slotClocks r z f y := by
  cases hy : clockSource r z y with
  | inl c =>
    have h (f : SlotIndex r → Level) : slotClocks r z f y = c := by simp [slotClocks, hy]
    simpa only [h] using ae_source_ne_const d r z hi hμ c
  | inr j =>
    have hij : i ≠ j := by
      rintro rfl
      exact hxy ((source_index r z hi).trans (source_index r z hy).symm)
    simpa only [slotClocks, hi, hy, Sum.elim_inr] using ae_slots_ne (slotLaws d r) hij hμ

private theorem route_separated (d : Row) (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial)
    (hν : ∀ p, freeMeasure d.D {p} = 0) (z : LongList) :
    ∀ᵐ w : Slots r × Level ∂(auxLaw d r).prod (innerLaw d r),
      ∀ e ∈ r.draws, e.Separated (assign d true 0 r w.1 z w.2) := by
  have hc := Route.clean_draws unused_initial r hr
  have hdraw (e : Draw) (he : e ∈ r.draws) :
      ∀ᵐ f ∂Measure.pi (slotLaws d r), e.Separated (slotClocks r z f) := by
    cases e with
    | stay | join => exact .of_forall (fun _ => trivial)
    | birth x a b =>
      have hx : x ∈ r.freeSlots := List.mem_flatMap.mpr ⟨.birth x a b, he, by simp [Draw.fresh]⟩
      obtain ⟨i, hi, hμ⟩ := fresh_source d r hr hν z hx
      obtain ⟨ha, hb⟩ := hc _ he
      have hLeft := ae_source_ne_source d r z hi hμ ha.symm
      cases b with
      | none => exact hLeft.and (ae_source_ne_const d r z hi hμ 1)
      | some q => exact hLeft.and (ae_source_ne_source d r z hi hμ (hb q (by simp)).symm)
  have hall : ∀ᵐ f ∂Measure.pi (slotLaws d r), ∀ e ∈ r.draws, e.Separated (slotClocks r z f) := by
    simpa only [List.mem_toFinset] using
      (eventually_all_finset r.draws.toFinset).2 (fun e he => hdraw e (List.mem_toFinset.mp he))
  let E := (MeasurableEquiv.piOptionEquivProd (fun _ : SlotIndex r => Level)).symm
  have hE : MeasurePreserving E ((auxLaw d r).prod (innerLaw d r)) (Measure.pi (slotLaws d r)) :=
    ⟨E.measurable, Measure.pi_map_piOptionEquivProd (slotLaws d r)⟩
  filter_upwards [hE.quasiMeasurePreserving.ae hall] with w hw
  rw [slotClocks_assign d] at hw
  exact hw

private def weights (d : Row) : CompactWeights := .ofFree d.D.s (freeMeasure d.D)

private def routeCharge (d : Row) (r : Rte) (z : LongList) (σ : Times) : ℝ :=
  r.factor (weights d) σ * treeCharge d z (r.tree.retimeClocks σ)

private theorem integrand_eq_charge (d : Row) (r : Rte) (u : Slots r) (z : LongList) (y : Level) :
    integrand d true 0 r u .actual z y = routeCharge d r z (assign d true 0 r u z y) := by
  simp only [integrand, scalar, payoff, routeCharge, treeCharge, weights]
  ring

private theorem assign_meas (d : Row) (r : Rte) (z : LongList) :
    Measurable (fun w : Slots r × Level => assign d true 0 r w.1 z w.2) := by
  apply Measurable.of_eval
  intro x
  unfold assign
  split_ifs <;> first | exact measurable_const | exact measurable_snd |
    exact (measurable_pi_apply _).comp measurable_fst

private theorem assign_tendsto (d : Row) (r : Rte) (w : Slots r × Level) {Z : ℕ → LongList}
    {z : LongList} (hz : Tendsto Z atTop (𝓝 z)) (x : Level) :
    Tendsto (fun n => assign d true 0 r w.1 (Z n) w.2 x) atTop (𝓝 (assign d true 0 r w.1 z w.2 x)) := by
  simp only [assign, clockAt]
  split_ifs <;> first | exact continuous_snd.continuousAt.tendsto.comp hz |
    exact continuous_fst.continuousAt.tendsto.comp hz | exact tendsto_const_nhds

private theorem assign_old (d : Row) (r : Rte) (ho : old r) (u : Slots r) (z : LongList) (y y' : Level) :
    assign d true 0 r u z y = assign d true 0 r u z y' := by
  have hs : split r = stamp 0 := ho
  funext x
  simp only [assign, hs]
  split_ifs <;> rfl

private theorem integrand_meas (d : Row) (r : Rte) (z : LongList)
    (hν : ∀ p, freeMeasure d.D {p} = 0) :
    Measurable (fun w : Slots r × Level => integrand d true 0 r w.1 .actual z w.2) := by
  have hC : TreeTestMeasurable (fun _ : Unit => treeCharge d z) := fun S => by
    let _ := clockBorel S
    exact ((treeCharge_cont d S).comp (continuous_const.prodMk continuous_snd)).measurable
  have hW := ofFree_continuous d.D.s hν
  have hr : Measurable (routeCharge d r z) :=
    (r.factor_measurable hW.1.measurable hW.2.measurable).mul (times_eval _ hC r.tree)
  simpa only [integrand_eq_charge, Function.comp_def] using hr.comp (assign_meas d r z)

private theorem uniform_bound (d : Row) (hH : 0 ≤ d.H) (r : Rte)
    (hr : r ∈ routes 0 insertions Spine.initial) :
    ∃ B : ℝ, ∀ (z : LongList) (w : Slots r × Level), ‖integrand d true 0 r w.1 .actual z w.2‖ ≤ B := by
  let A := ‖d.D.s‖ + (freeMeasure d.D).real univ
  let C := (1 + (1 + ((Spine.initial.size + 2 * insertions.length : ℕ) : ℝ)) * A) ^ insertions.length
  have hC : 0 ≤ C := by dsimp [C, A]; positivity
  have hFactor (σ : Times) : ‖r.factor (weights d) σ‖ ≤ C := by
    rw [Route.factor_eq]
    split
    · exact route_coeff_bound (CompactWeights.ofFree_bounded d.D.s (freeMeasure d.D)) hr σ
    · rwa [norm_zero]
  refine ⟨C * (‖coef d true‖ * 6 * (2 * d.H * 2 ^ ({0, 1} : Finset ℕ).card)), fun z w => ?_⟩
  rw [integrand_eq_charge, routeCharge, norm_mul]
  exact mul_le_mul (hFactor _) (treeCharge_bound d hH z _) (norm_nonneg _) hC

private theorem treeCharge_shape_tendsto (d : Row) (S : CompactShape N) (c : clocks S)
    {Z : ℕ → LongList} {z : LongList} (hz : Tendsto Z atTop (𝓝 z))
    (σs : ℕ → Times) (σ : Times) (hσ : ∀ x, Tendsto (fun n => σs n x) atTop (𝓝 (σ x))) :
    Tendsto (fun n => treeCharge d (Z n) ((CompactShape.realize S c).retimeClocks (σs n))) atTop
      (𝓝 (treeCharge d z ((CompactShape.realize S c).retimeClocks σ))) := by
  let q (n : ℕ) := mapClocks (σs n) S c
  let p := mapClocks σ S c
  have hClock : Tendsto q atTop (𝓝 p) :=
    (clockTendsto_iff S _ _).mp (treeClockTendsto_retime S c (f := σs) (F := σ) hσ)
  have hBoth : Tendsto (fun n => (Z n, q n)) atTop (𝓝 (z, p)) := hz.prodMk_nhds hClock
  let F (w : LongList × clocks S) := treeCharge d w.1 (CompactShape.realize S w.2)
  have hF : Continuous F := treeCharge_cont d S
  have hl : Tendsto (fun n => F (Z n, q n)) atTop (𝓝 (F (z, p))) := (hF.tendsto (z, p)).comp hBoth
  simpa only [F, q, p, realize_mapClocks_retime] using hl

private theorem treeCharge_retime_tendsto (d : Row) (T : Tree)
    {Z : ℕ → LongList} {z : LongList} (hz : Tendsto Z atTop (𝓝 z))
    (σs : ℕ → Times) (σ : Times) (hσ : ∀ x, Tendsto (fun n => σs n x) atTop (𝓝 (σ x))) :
    Tendsto (fun n => treeCharge d (Z n) (T.retimeClocks (σs n))) atTop
      (𝓝 (treeCharge d z (T.retimeClocks σ))) := by
  obtain ⟨S, c, rfl⟩ : ∃ (S : CompactShape N) (c : clocks S), T = CompactShape.realize S c :=
    ⟨(shapeOf T).1, (shapeOf T).2, (realize_shapeOf T).symm⟩
  exact treeCharge_shape_tendsto d S c hz σs σ hσ

private theorem integrand_tendsto (d : Row) (r : Rte) (hν : ∀ p, freeMeasure d.D {p} = 0)
    {Z : ℕ → LongList} {z : LongList} (hz : Tendsto Z atTop (𝓝 z)) (w : Slots r × Level)
    (hsep : ∀ e ∈ r.draws, e.Separated (assign d true 0 r w.1 z w.2)) :
    Tendsto (fun n => integrand d true 0 r w.1 .actual (Z n) w.2) atTop
      (𝓝 (integrand d true 0 r w.1 .actual z w.2)) := by
  let σs (n : ℕ) := assign d true 0 r w.1 (Z n) w.2
  let σ := assign d true 0 r w.1 z w.2
  have hσ : ∀ x, Tendsto (fun n => σs n x) atTop (𝓝 (σ x)) := assign_tendsto d r w hz
  have hW : Continuous (weights d).left ∧ Continuous (weights d).right := ofFree_continuous d.D.s hν
  have hFactor := r.factor_tendsto hW.1 hW.2 σs σ hσ hsep
  simp only [integrand_eq_charge, routeCharge]
  exact hFactor.mul (treeCharge_retime_tendsto d r.tree hz σs σ hσ)

private theorem piece_eq_product (d : Row) (r : Rte) (z : LongList)
    (hi : Integrable (fun w : Slots r × Level => integrand d true 0 r w.1 .actual z w.2)
      ((auxLaw d r).prod (innerLaw d r))) :
    piece d true 0 r .actual z =
      ∫ w : Slots r × Level, integrand d true 0 r w.1 .actual z w.2 ∂(auxLaw d r).prod (innerLaw d r) := by
  let _ : IsFiniteMeasure (auxLaw d r) := auxLaw_finite d r
  let _ : IsFiniteMeasure (innerLaw d r) := innerLaw_finite d r
  let _ : SigmaFinite (auxLaw d r) := IsFiniteMeasure.toSigmaFinite _
  let _ : SigmaFinite (innerLaw d r) := IsFiniteMeasure.toSigmaFinite _
  let _ : SFinite (auxLaw d r) := inferInstance
  let _ : SFinite (innerLaw d r) := inferInstance
  have hFubini := integral_prod (α := Slots r) (β := Level) (μ := auxLaw d r) (ν := innerLaw d r)
    (fun w : Slots r × Level => integrand d true 0 r w.1 .actual z w.2) hi
  rw [hFubini]
  unfold piece
  apply integral_congr_ae (.of_forall fun u => ?_)
  unfold slice
  by_cases ho : old r
  · rw [ite_eq_left ho, innerLaw, ite_eq_left ho, integral_dirac]
    simp only [integrand_eq_charge, assign_old d r ho u z z.2 0]
  · simp only [innerLaw, ite_eq_right ho]

private theorem piece_tendsto (d : Row) (hH : 0 ≤ d.H) (r : Rte) (hr : r ∈ routes 0 insertions Spine.initial)
    (hν : ∀ p, freeMeasure d.D {p} = 0) {Z : ℕ → LongList} {z : LongList} (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => piece d true 0 r .actual (Z n)) atTop (𝓝 (piece d true 0 r .actual z)) := by
  let μ := (auxLaw d r).prod (innerLaw d r)
  obtain ⟨B, hB⟩ := uniform_bound d hH r hr
  have hmeas (v : LongList) : AEStronglyMeasurable
      (fun w : Slots r × Level => integrand d true 0 r w.1 .actual v w.2) μ :=
    (integrand_meas d r v hν).aestronglyMeasurable
  have hi (v : LongList) : Integrable
      (fun w : Slots r × Level => integrand d true 0 r w.1 .actual v w.2) μ :=
    Integrable.of_bound (hmeas v) B (.of_forall (hB v))
  simp only [piece_eq_product d r _ (hi _)]
  apply tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => hmeas (Z n))
    (integrable_const B) (fun n => .of_forall (hB (Z n)))
  exact (route_separated d r hr hν z).mono (integrand_tendsto d r hν hz)

private theorem total_tendsto (d : Row) (hd : Spine.Data d) (hnorm : NormalizeStatement)
    {Z : ℕ → LongList} {z : LongList} (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => total d true 0 .actual (Z n)) atTop (𝓝 (total d true 0 .actual z)) := by
  have h (rs : List Rte) (hs : ∀ r ∈ rs, r ∈ panels) :
      Tendsto (fun n => (rs.map fun r => piece d true 0 r .actual (Z n)).sum) atTop
        (𝓝 ((rs.map fun r => piece d true 0 r .actual z).sum)) := by
    induction rs with
    | nil => exact tendsto_const_nhds
    | cons r rs ih =>
      have hr : r ∈ routes 0 insertions Spine.initial := (List.mem_filter.mp (hs r (by simp))).1
      exact (piece_tendsto d hd.pos.1.le r hr (free_atomless d hnorm) hz).add
        (ih (fun s h => hs s (List.mem_cons_of_mem _ h)))
  exact h panels (fun _ h => h)

public theorem SpineTie : SKSharp.Long.Spine.TieStatement := by
  intro hnorm hex d hd hstrict z hz
  have hc := (hex.2.2.2.2 d.D d.m d.hm d.size d.ht d.hc d.geo.mass 1 3
    (Finset.range 4) (by norm_num) (by simp)).1
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hc hz.1)
  let Z (n : ℕ) : LongList := ((u n).2, (u n).1 0)
  have hZ : Tendsto Z atTop (𝓝 z) :=
    (continuous_snd.prodMk ((continuous_apply 0).comp continuous_fst)).continuousAt.tendsto.comp hlim
  have hcharts (n : ℕ) : (args d.D d.H (Z n)).1 = u n := by
    refine Prod.ext (funext fun j => ?_) rfl
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  have hstrictZ (n : ℕ) : Strict d (Z n) := by
    unfold Strict
    rw [hcharts]
    exact hu n
  have hweakZ (n : ℕ) : (args d.D d.H (Z n)).1 ∈ jointDomain d.D 1 (· ≤ ·) := by
    rw [hcharts]
    exact ⟨(hu n).1.imp (fun h => h.le), (hu n).2⟩
  let V := jointDomain d.D 1 (· ≤ ·) ×ˢ (Set.univ : Set (JointTest 1 d.D.N))
  have ha : Tendsto (fun n => args d.D d.H (Z n)) atTop (𝓝[V] (args d.D d.H z)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(args_cont d).continuousAt.tendsto.comp hZ,
      .of_forall fun n => ⟨hweakZ n, mem_univ _⟩⟩
  have ht : ContinuousOn (fun x : JointTimes 1 × JointTest 1 d.D.N => d.T x 4) V :=
    (continuous_apply 4).comp_continuousOn d.cont
  have hterm : Tendsto (fun n => d.term 4 (Z n)) atTop (𝓝 (d.term 4 z)) :=
    (ht _ ⟨hz.1, mem_univ _⟩).tendsto.comp ha
  exact tendsto_nhds_unique hterm ((total_tendsto d hd hnorm hZ).congr
    (fun n => (hstrict _ (hstrictZ n)).symm))

end
end SKSharp.Long.Proofs
