module
public import SX.Short.Statements.OrderedFresh
public import HeatCubicSlotFubini
public import HeatCubicSlotSum
public import HeatCubicSlotCharge
public import HeatCubicPanelIntegrate
public import HeatCubicTrialFamily
public import HeatCubicEndpointFamily
public import HeatCubicFrozen
public import HeatCubicSitePayoff
public import PlacementInnerSlots
public import ShortMixedStampedRun
public import HeatFarFubini

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology BigOperators
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

private theorem so_chi_order {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    ∀ᵐ z ∂d.χ, z.2 ≤ z.1 := by
  exact (d.pair.actual.pair.mono fun z hz => hz.1.le).filter_mono
    (ae_mono d.pair.history.dominated)

private theorem so_pivot_mem {a : ℕ} (c : ShortOrderedChart a) :
    c.p ∈ (jointTree (![c.q], c.p)).forkNodes := by
  change c.p ∈ (Heat.Sites.historyTree (none, false) (none, true) c.p
    (jointPast (![c.q]))).forkNodes
  exact Heat.Sites.history_pivot

private theorem so_active {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (hall : c.allFresh R) : c.active R (Finset.range a) := by
  intro i hi
  have hLive := hall.2.2.1 i hi
  have hFresh := hall.2.2.2 i hi
  have hDis := Heat.Placement.freeSlots_disjoint c.panel.fresh hall.2.1 hFresh
  have hNe : R.tree.sharedLevel (mark i false) (mark i true) ≠ c.p := by
    intro he
    apply hDis
    rw [he]
    exact Finset.mem_insert_of_mem (so_pivot_mem c)
  exact ⟨hLive, hNe⟩

private theorem so_slotsAE_integrate_mono {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (l : List ClockLevel)
    (F G : Times → ℝ) (hF : Heat.Placement.Regular F) (hG : Heat.Placement.Regular G)
    (σ : Times) (h : Heat.Placement.SlotsAE ν (fun τ => F τ ≤ G τ) l σ) :
    Heat.Placement.integrateSlots ν F l σ ≤ Heat.Placement.integrateSlots ν G l σ := by
  induction l generalizing σ with
  | nil => exact h
  | cons u l ih =>
    change ∀ᵐ r ∂ν, Heat.Placement.SlotsAE ν (fun τ => F τ ≤ G τ) l
      (Function.update σ u r) at h
    have hle : ∀ᵐ r ∂ν,
        Heat.Placement.integrateSlots ν F l (Function.update σ u r) ≤
          Heat.Placement.integrateSlots ν G l (Function.update σ u r) :=
      h.mono fun r hr => ih (Function.update σ u r) hr
    change (∫ r, Heat.Placement.integrateSlots ν F l (Function.update σ u r) ∂ν) ≤ _
    exact integral_mono_ae
      ((hF.integrateSlots ν l).integrable σ u)
      ((hG.integrateSlots ν l).integrable σ u) hle

private theorem so_between {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    d.between Prod.fst := by
  refine ⟨measurable_fst, (so_chi_order d).mono fun z hz => ?_⟩
  exact ⟨hz, le_rfl⟩

private theorem so_clip_cont (b : ℝ) : Continuous (SKUpper.clip b) := by
  unfold SKUpper.clip
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem so_tie_meas {s : ShortScope} {n : ℕ}
    (d : ShortOrderedData s n) (H : ℝ) (w : JointName 1 → Configuration d.D.N) :
    Measurable (fun q : Level => shortTieClip d.D H q w) := by
  unfold shortTieClip UpperFlank.centeredPairClipAt
  have hm : Measurable (fun q : Level => expectedSelfOverlap d.D q) :=
    (continuous_vectorMeanOverlap d.D.profile.val d.D.β (oldTime d.D) d.D.s
      (oldTimeBound d.D)).measurable
  exact ((so_clip_cont H).measurable.comp (measurable_const.sub hm)).sub
    (UpperFlank.clipMeanAt_measurable d.D d.f.ht.1 H)

private theorem so_set_measurable {a : ℕ} (c : ShortOrderedChart a)
    (q p : ShortOrderedZ × Times → Level) (hq : Measurable q) (hp : Measurable p) :
    Measurable (fun y : ShortOrderedZ × Times => c.set (q y) (p y) y.2) := by
  have h0 : Measurable (fun y : ShortOrderedZ × Times => Function.update y.2 0 0) :=
    (measurable_update' (a := (0 : Level))).comp (measurable_snd.prodMk measurable_const)
  have h1 : Measurable (fun y : ShortOrderedZ × Times => Function.update
      (Function.update y.2 0 0) 1 1) :=
    (measurable_update' (a := (1 : Level))).comp (h0.prodMk measurable_const)
  have h2 : Measurable (fun y : ShortOrderedZ × Times => Function.update
      (Function.update (Function.update y.2 0 0) 1 1) c.q (q y)) :=
    (measurable_update' (a := c.q)).comp (h1.prodMk hq)
  have h3 : Measurable (fun y : ShortOrderedZ × Times => Function.update
      (Function.update (Function.update (Function.update y.2 0 0) 1 1) c.q (q y)) c.p (p y)) :=
    (measurable_update' (a := c.p)).comp (h2.prodMk hp)
  simpa [ShortOrderedChart.set] using h3

private theorem so_draw_allows_meas
    (d : Heat.Placement.Draw) (τ : ShortOrderedZ × Times → Times) (hτ : Measurable τ) :
    MeasurableSet {y : ShortOrderedZ × Times | d.Allows (τ y)} := by
  cases d with
  | stay => simp [Heat.Placement.Draw.Allows]
  | join => simp [Heat.Placement.Draw.Allows]
  | birth u l r =>
    have hu : Measurable (fun y : ShortOrderedZ × Times => τ y u) :=
      (measurable_pi_apply u).comp hτ
    exact (Heat.Placement.Draw.measurableDomain l r).preimage (hτ.prodMk hu)

private theorem so_legal_meas {a : ℕ} (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (q p : ShortOrderedZ × Times → Level) (hq : Measurable q) (hp : Measurable p) :
    MeasurableSet {y : ShortOrderedZ × Times | c.legal R (q y) (p y) y.2} := by
  let τ : ShortOrderedZ × Times → Times := fun y => c.set (q y) (p y) y.2
  have hτ : Measurable τ := so_set_measurable c q p hq hp
  have he : {y : ShortOrderedZ × Times | c.legal R (q y) (p y) y.2} =
      ⋂ d ∈ R.draws.toFinset, {y : ShortOrderedZ × Times | d.Allows (τ y)} := by
    ext y
    simp [ShortOrderedChart.legal, τ, List.mem_toFinset]
  rw [he]
  exact Finset.measurableSet_biInter _ fun d hd => so_draw_allows_meas d τ hτ

private theorem so_hit_meas (R : ShortOrderedRoute) :
    MeasurableSet {y : ShortOrderedZ × Times | ShortOrderedChart.hit R y.1 y.2} := by
  have he : {y : ShortOrderedZ × Times | ShortOrderedChart.hit R y.1 y.2} =
      ⋃ t ∈ R.freeSlots.toFinset,
        {y : ShortOrderedZ × Times | (y.1.2 : ℝ) ≤ (y.2 t : ℝ) ∧ (y.2 t : ℝ) ≤ (y.1.1 : ℝ)} := by
    ext y
    simp only [ShortOrderedChart.hit, Set.mem_ofPred_eq, Set.mem_iUnion, List.mem_toFinset,
      Set.mem_Icc, exists_prop, Subtype.coe_le_coe]
  rw [he]
  refine Finset.measurableSet_biUnion _ fun t _ => ?_
  have hlow : Measurable (fun y : ShortOrderedZ × Times => (y.1.2 : ℝ)) :=
    continuous_subtype_val.measurable.comp measurable_fst.snd
  have hmid : Measurable (fun y : ShortOrderedZ × Times => (y.2 t : ℝ)) :=
    continuous_subtype_val.measurable.comp ((measurable_pi_apply t).comp measurable_snd)
  have hhigh : Measurable (fun y : ShortOrderedZ × Times => (y.1.1 : ℝ)) :=
    continuous_subtype_val.measurable.comp measurable_fst.fst
  exact (measurableSet_le hlow hmid).inter (measurableSet_le hmid hhigh)

private theorem so_clipIns_meas {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (j : ℕ) :
    Measurable (d.clipIns j) := by
  by_cases h : j ≤ 2
  · have he : d.clipIns j = id := by simp only [ShortOrderedData.clipIns, h, ↓reduceIte]
    rw [he]
    exact measurable_id
  · have he : d.clipIns j = SKUpper.clip d.cut := by
      simp only [ShortOrderedData.clipIns, h, ↓reduceIte]
    rw [he]
    exact (so_clip_cont _).measurable

private theorem so_fam_meas {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (I : Labels) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    TreeTestMeasurable (fun (q : Level) =>
      endpointProductMoment d.D d.f.ht.1 φ (shortTieClip d.D d.H q) I) :=
  Heat.Sites.endpointProductMoment_measurable d.D d.f.ht.1 φ hφ
    (fun q => shortTieClip d.D d.H q) (fun w => so_tie_meas d d.H w) I

private theorem so_eval_meas {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
    (R : ShortOrderedRoute) (I : Labels) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    Measurable (fun x : Level × Times =>
      endpointProductMoment d.D d.f.ht.1 φ (shortTieClip d.D d.H x.1) I
        (R.tree.retimeClocks x.2)) :=
  Heat.Placement.times_family_eval _ (so_fam_meas d I φ hφ) R.tree

private theorem so_phys_meas {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (I : Labels)
    (φ : ℝ → ℝ) (hφ : Measurable φ)
    (q p : ShortOrderedZ × Times → Level) (hq : Measurable q) (hp : Measurable p) :
    Measurable (fun y : ShortOrderedZ × Times => d.phys c R I φ (q y) (p y) y.2) := by
  have he : (fun y : ShortOrderedZ × Times => d.phys c R I φ (q y) (p y) y.2) =
      (fun x : Level × Times =>
        endpointProductMoment d.D d.f.ht.1 φ (shortTieClip d.D d.H x.1) I
          (R.tree.retimeClocks x.2)) ∘
        (fun y : ShortOrderedZ × Times => (q y, c.set (q y) (p y) y.2)) := by
    funext y
    rw [Function.comp_apply]
    unfold ShortOrderedData.phys
    rfl
  rw [he]
  exact (so_eval_meas d R I φ hφ).comp (hq.prodMk (so_set_measurable c q p hq hp))

set_option maxHeartbeats 1000000 in
private theorem so_coeff_meas {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (q p : ShortOrderedZ × Times → Level) (hq : Measurable q) (hp : Measurable p) :
    Measurable (fun y : ShortOrderedZ × Times => d.coeff c R (q y) (p y) y.2) := by
  let _ : IsFiniteMeasure d.ν := by
    unfold ShortOrderedData.ν freeMeasure
    infer_instance
  have hτ := so_set_measurable c q p hq hp
  have hL := CompactWeights.ofFree_left_measurable d.D.s d.ν
  have hR := CompactWeights.ofFree_right_measurable d.D.s d.ν
  have hf : Measurable (fun y : ShortOrderedZ × Times =>
      R.factor d.weights (c.set (q y) (p y) y.2)) :=
    (R.factor_measurable hL hR).comp hτ
  have hAd := Heat.Sites.scalar_admissible d.Q d.D.profile.val
    (pair ((none, false) : JointName 1) (none, true)) (fun z => (pair_abs _ _ z).le) (Finset.range a)
  have hTree : TreeTestMeasurable (fun (_ : Unit) (T : CompactTree (Name (JointName 1))) =>
      scalarFactor d.Q d.D.profile.val (pair ((none, false) : JointName 1) (none, true))
        (Finset.range a) T) := by
    intro t
    exact (hAd.meas t).comp measurable_snd
  have hs : Measurable (fun x : Unit × Times =>
      scalarFactor d.Q d.D.profile.val (pair ((none, false) : JointName 1) (none, true))
        (Finset.range a) (R.tree.retimeClocks x.2)) :=
    Heat.Placement.times_family_eval _ hTree R.tree
  have hs' : Measurable (fun y : ShortOrderedZ × Times =>
      scalarFactor d.Q d.D.profile.val (pair ((none, false) : JointName 1) (none, true))
        (Finset.range a) (R.tree.retimeClocks (c.set (q y) (p y) y.2))) :=
    hs.comp ((measurable_const (a := ())).prodMk hτ)
  unfold ShortOrderedData.coeff
  exact hf.mul hs'

private theorem so_delta_meas {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (I : Labels) :
    Measurable (fun y : ShortOrderedZ × Times =>
      d.delta c R I Prod.fst y.1 y.2) := by
  have hq : Measurable (fun y : ShortOrderedZ × Times => y.1.2) := measurable_fst.snd
  have hp : Measurable (fun y : ShortOrderedZ × Times => y.1.1) := measurable_fst.fst
  have hφ := so_clipIns_meas d I.card
  have hcoeff := so_coeff_meas d c R _ _ hq hp
  have hphys00 := so_phys_meas d c R I _ hφ _ _ hq hq
  have hphys01 := so_phys_meas d c R I _ hφ _ _ hq hp
  have hgate : MeasurableSet {y : ShortOrderedZ × Times |
      ¬ShortOrderedChart.hit R y.1 y.2 ∧ c.legal R y.1.2 y.1.2 y.2 ∧
        c.legal R y.1.2 y.1.1 y.2} :=
    (so_hit_meas R).compl.inter ((so_legal_meas c R _ _ hq hq).inter (so_legal_meas c R _ _ hq hp))
  unfold ShortOrderedData.delta
  exact Measurable.ite hgate (hcoeff.mul (hphys00.sub hphys01)) measurable_const

private theorem so_H_nonneg {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) :
    0 ≤ d.H := by
  have hr : 0 < d.x.r := radius_pos d.D.positiveSize
  have hA : 0 ≤ d.x.A := le_trans (by norm_num) d.x.one
  exact mul_nonneg hr.le (Real.rpow_nonneg hA _)

private theorem so_delta_bound {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (hR : R ∈ c.panels) (I : Labels) :
    ∃ C, 0 ≤ C ∧ ∀ y : ShortOrderedZ × Times,
      ‖d.delta c R I Prod.fst y.1 y.2‖ ≤ C := by
  let _ : IsFiniteMeasure d.ν := by
    unfold ShortOrderedData.ν freeMeasure
    infer_instance
  have hr : 0 < d.x.r := radius_pos d.D.positiveSize
  have hH := so_H_nonneg d
  have hcut : 0 ≤ d.cut := Real.rpow_nonneg hr.le _
  set K : ℝ := (1+(1+(((jointTree (![c.q],c.p)).size+2*c.slots.length : ℕ):ℝ))*
    (‖d.D.s‖+d.ν.real univ))^c.slots.length with hK
  have hK0 : 0 ≤ K := by
    rw [hK]
    have : 0 ≤ ‖d.D.s‖+d.ν.real univ := add_nonneg (norm_nonneg _) measureReal_nonneg
    positivity
  have hw := CompactWeights.ofFree_bounded d.D.s d.ν
  have hFact : ∀ σ, |R.factor d.weights σ| ≤ K := by
    intro σ
    rw [R.factor_eq d.weights σ]
    split_ifs
    · have hM := Heat.Placement.route_coeff_bound hw hR σ
      rw [Real.norm_eq_abs] at hM
      rw [hK]
      exact hM
    · simpa using hK0
  set B : ℝ := K * cumulantBound (Finset.range a) with hB
  have hB0 : 0 ≤ B := by positivity
  have hCoeff : ∀ q p σ, |d.coeff c R q p σ| ≤ B := by
    intro q p σ
    have hSc := abs_scalarFactor d.Q d.D.profile.val (pair ((none, false) : JointName 1) (none, true))
      (fun z => (pair_abs _ _ z).le) (Finset.range a)
      (R.tree.retimeClocks (c.set q p σ))
    unfold ShortOrderedData.coeff
    rw [abs_mul]
    exact mul_le_mul (hFact _) hSc (abs_nonneg _) hK0
  have hφ : ∀ x : ℝ, |x| ≤ 2 → |d.clipIns I.card x| ≤ 2 := by
    intro x hx
    unfold ShortOrderedData.clipIns
    split_ifs
    · exact hx
    · exact (clip_abs_le_input hcut).trans hx
  have hG : ∀ (q : Level) (w : JointName 1 → Configuration d.D.N),
      |shortTieClip d.D d.H q w| ≤ 2*d.H := by
    intro q w
    unfold shortTieClip
    exact UpperFlank.centeredPairClipAt_bound d.D hH q _ _
  have hphys : ∀ q p σ, |d.phys c R I (d.clipIns I.card) q p σ| ≤ 2*d.H*2^I.card := by
    intro q p σ
    have := Heat.Sites.endpointProductMoment_bound d.D d.f.ht.1 (d.clipIns I.card)
      (by norm_num) (by positivity) hφ (shortTieClip d.D d.H q) (hG q) I
      (R.tree.retimeClocks (c.set q p σ))
    rw [Real.norm_eq_abs] at this
    exact this
  refine ⟨B * (2*d.H*2^I.card + 2*d.H*2^I.card), by positivity, ?_⟩
  intro y
  rw [Real.norm_eq_abs]
  unfold ShortOrderedData.delta
  split_ifs
  · rw [abs_mul]
    refine mul_le_mul (hCoeff _ _ _) ?_ (abs_nonneg _) hB0
    exact (abs_sub _ _).trans (add_le_add (hphys _ _ _) (hphys _ _ _))
  · simp only [abs_zero]
    positivity

private theorem so_rep_regular {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n) (t : ClockLevel) :
    Heat.Placement.Regular (fun σ : Times => replicaMoment d.D (σ t) 1 2) := by
  have he : ∀ q, replicaMoment d.D q 1 2 = Heat.Sites.evenReplicaCharge d.D 1 q :=
    fun q => Heat.Sites.replicaMoment_even_eq d.D 1 q
  simp only [he]
  refine ⟨(Heat.Sites.evenReplicaCharge_measurable d.D d.f.ht.1 1).comp (measurable_pi_apply t),
    4, by norm_num, fun σ => ?_⟩
  have := Heat.Sites.evenReplicaCharge_bound d.D 1 (σ t)
  norm_num at this ⊢
  exact this

private theorem so_envelope_eq {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (hall : c.allFresh R) (σ : Times) :
    d.envelope R (Finset.range a) 0 σ =
      ∑ i ∈ Finset.range a, d.cut^(a-2) *
        replicaMoment d.D (σ (R.tree.sharedLevel (mark i false) (mark i true))) 1 2 := by
  have ha := hall.1
  have hcard : (Finset.range a).card = a := Finset.card_range a
  have hbig : a ≠ 1 := by simp only [Finset.mem_Icc] at ha; omega
  unfold ShortOrderedData.envelope
  rw [hcard]
  apply Finset.sum_congr rfl
  intro i hi
  have hfresh := hall.2.2.2 i hi
  simp only [hbig, hfresh, ↓reduceIte]

private theorem so_envelope_slots {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (hGood : d.Good k)
    (c : ShortOrderedChart a) (R : ShortOrderedRoute) (hall : c.allFresh R) :
    Heat.Placement.integrateSlots d.ν (fun σ => d.envelope R (Finset.range a) 0 σ)
      R.freeSlots id ≤ (4:ℝ) * (d.cut^(a-2) * d.D₂) := by
  let _ : IsFiniteMeasure d.ν := by
    unfold ShortOrderedData.ν freeMeasure
    infer_instance
  have ha := hall.1
  have hr : 0 < d.x.r := radius_pos d.D.positiveSize
  have hcut : 0 ≤ d.cut := Real.rpow_nonneg hr.le _
  let t (i : ℕ) := R.tree.sharedLevel (mark i false) (mark i true)
  let F (i : ℕ) (σ : Times) := d.cut^(a-2) * replicaMoment d.D (σ (t i)) 1 2
  have hcp : 0 ≤ d.cut^(a-2) := pow_nonneg hcut _
  have hnn : ∀ q, 0 ≤ replicaMoment d.D q 1 2 := fun q => by
    rw [Heat.Sites.replicaMoment_even_eq d.D 1 q]
    exact Heat.Sites.evenReplicaCharge_nonneg d.D 1 q
  have hD₂ : 0 ≤ d.D₂ := integral_nonneg hnn
  have hmass : d.ν.real univ ≤ 1 := Heat.Spine.freeReal_mass d.D le_rfl
  have hnodup : R.freeSlots.Nodup :=
    Heat.Placement.freeSlots_unique c.panel.fresh hall.2.1
  have hF : ∀ i ∈ Finset.range a, Heat.Placement.Regular (F i) := fun i _ =>
    regular_mul (regular_const _) (so_rep_regular d (t i))
  have heq : (fun σ => d.envelope R (Finset.range a) 0 σ) = (fun σ => ∑ i ∈ Finset.range a, F i σ) := by
    funext σ
    exact so_envelope_eq d c R hall σ
  rw [heq, Heat.Placement.integrateSlots_finsetSum d.ν R.freeSlots (Finset.range a) F hF id]
  have hterm : ∀ i ∈ Finset.range a,
      Heat.Placement.integrateSlots d.ν (F i) R.freeSlots id ≤ d.cut^(a-2) * d.D₂ := by
    intro i hi
    have hti : t i ∈ R.freeSlots := hall.2.2.2 i hi
    have hpay := Heat.Placement.integrateSlots_pay_slot d.ν hmass R.freeSlots hnodup
      (t i) hti (fun q => replicaMoment d.D q 1 2) hnn hGood.bounds.replica.1 id
    have hfac := Heat.Placement.integrateSlots_factor d.ν R.freeSlots (fun _ => d.cut^(a-2))
      (fun σ => replicaMoment d.D (σ (t i)) 1 2) (by intros; rfl) id
    calc Heat.Placement.integrateSlots d.ν (F i) R.freeSlots id
        = d.cut^(a-2) * Heat.Placement.integrateSlots d.ν
            (fun σ => replicaMoment d.D (σ (t i)) 1 2) R.freeSlots id := hfac
      _ ≤ d.cut^(a-2) * d.D₂ := mul_le_mul_of_nonneg_left hpay hcp
  calc ∑ i ∈ Finset.range a, Heat.Placement.integrateSlots d.ν (F i) R.freeSlots id
      ≤ ∑ i ∈ Finset.range a, d.cut^(a-2) * d.D₂ := Finset.sum_le_sum hterm
    _ = (a:ℝ) * (d.cut^(a-2) * d.D₂) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (d.cut^(a-2) * d.D₂) := by
      have ha4 : (a:ℝ) ≤ 4 := by
        simp only [Finset.mem_Icc] at ha
        exact_mod_cast ha.2
      exact mul_le_mul_of_nonneg_right ha4 (mul_nonneg hcp hD₂)

private theorem so_listAbs_add {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {f g : T → ℝ} (hf : Integrable f χ) (hg : Integrable g χ) :
    UpperFlank.listAbs χ (fun z => f z + g z) ≤
      UpperFlank.listAbs χ f + UpperFlank.listAbs χ g := by
  unfold UpperFlank.listAbs
  rw [← integral_add hf.abs hg.abs]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (hf.abs.add hg.abs) (.of_forall fun z => abs_add_le (f z) (g z))

private theorem so_price {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (hGood : d.Good k) (ha : a ∈ Finset.Icc 3 4) :
    (k:ℝ)^3*d.H^2*(4*(d.cut^(a-2)*d.D₂)) ≤ d.price k a := by
  have hr : 0 < d.x.r := radius_pos d.D.positiveSize
  have hcut : 0 ≤ d.cut := Real.rpow_nonneg hr.le _
  have hnn : ∀ q, 0 ≤ replicaMoment d.D q 1 2 := fun q => by
    rw [Heat.Sites.replicaMoment_even_eq d.D 1 q]
    exact Heat.Sites.evenReplicaCharge_nonneg d.D 1 q
  have hD₂ : 0 ≤ d.D₂ := integral_nonneg hnn
  have hk : (100000:ℝ) ≤ k := by exact_mod_cast hGood.geom.large
  have hK0 : 0 ≤ (k:ℝ) := by linarith
  have hL : 1 ≤ d.L := by
    have := Real.log_nonneg d.x.one
    show 1 ≤ 1 + Real.log d.x.A
    linarith
  have hKW : (k:ℝ) ≤ d.W k := by
    show (k:ℝ) ≤ k * d.L
    nlinarith
  have hk5 : 4*(k:ℝ)^3 ≤ (k:ℝ)^5 := by
    have h3 : 0 ≤ (k:ℝ)^3 := by positivity
    have : (4:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    nlinarith
  have hcoef : 4*(k:ℝ)^3 ≤ (d.W k)^5 := hk5.trans (pow_le_pow_left₀ hK0 hKW 5)
  have ha1 : a ≠ 1 := by simp only [Finset.mem_Icc] at ha; omega
  unfold ShortOrderedData.price
  simp only [ha1, ↓reduceIte]
  have hX : 0 ≤ d.H^2*(d.cut^(a-2)*d.D₂) := by positivity
  calc (k:ℝ)^3*d.H^2*(4*(d.cut^(a-2)*d.D₂)) = (4*(k:ℝ)^3)*(d.H^2*(d.cut^(a-2)*d.D₂)) := by ring
    _ ≤ (d.W k)^5*(d.H^2*(d.cut^(a-2)*d.D₂)) := mul_le_mul_of_nonneg_right hcoef hX
    _ = (d.W k)^5*d.H^2*(d.cut^(a-2)*d.D₂) := by ring

private theorem so_change_cost {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
    (k : ℕ) (hGood : d.Good k) (c : ShortOrderedChart a) (R : ShortOrderedRoute)
    (hall : c.allFresh R) (hFixed : d.FixedCost k) :
    UpperFlank.listAbs d.χ (d.change c R (Finset.range a) Prod.fst) ≤ d.price k a := by
  let _ : IsFiniteMeasure d.χ := hGood.geom.finite
  let _ : IsFiniteMeasure d.ν := by
    unfold ShortOrderedData.ν freeMeasure
    infer_instance
  let I := Finset.range a
  let F : ShortOrderedZ × Times → ℝ := fun y => d.delta c R I Prod.fst y.1 y.2
  have hMeas : Measurable F := so_delta_meas d c R I
  obtain ⟨C0, hC0, hBound⟩ := so_delta_bound d c R hall.2.1 I
  let g : Times → ℝ := fun σ => ∫ z, |F (z, σ)| ∂d.χ
  let K : ℝ := (k:ℝ)^3 * d.H^2
  let b : Times → ℝ := fun σ => K * d.envelope R I 0 σ
  have hRegG : Heat.Placement.Regular g := by
    have hB' : ∀ y, ‖|F y|‖ ≤ C0 := fun y => by
      rw [Real.norm_eq_abs, abs_abs]; exact (Real.norm_eq_abs _).symm ▸ hBound y
    exact Heat.Placement.regular_integrate_family d.χ (fun y => |F y|) hMeas.abs hC0 hB'
  have hRegEnv : Heat.Placement.Regular (fun σ => d.envelope R I 0 σ) := by
    have heq : (fun σ => d.envelope R I 0 σ) = (fun σ => ∑ i ∈ Finset.range a,
        d.cut^(a-2) * replicaMoment d.D (σ (R.tree.sharedLevel (mark i false) (mark i true))) 1 2) := by
      funext σ
      exact so_envelope_eq d c R hall σ
    rw [heq]
    exact regular_finsetSum _ _ fun i _ => regular_mul (regular_const _) (so_rep_regular d _)
  have hRegB : Heat.Placement.Regular b := regular_mul (regular_const K) hRegEnv
  have hAE : Heat.Placement.SlotsAE d.ν (fun σ => g σ ≤ b σ) R.freeSlots id :=
    Heat.Placement.SlotsAE.mono R.freeSlots id (hFixed c R hall) fun σ hσ => hσ.2
  have hFub := Heat.Placement.integrateSlots_abs_fubini (ν := d.ν) d.χ
    R.freeSlots F hMeas hC0 hBound id
  have hSlot := so_slotsAE_integrate_mono R.freeSlots g b hRegG hRegB id hAE
  have hFactor := Heat.Placement.integrateSlots_factor d.ν R.freeSlots
    (fun _ => K) (fun σ => d.envelope R I 0 σ) (by intros; rfl) id
  have hEnv := so_envelope_slots d k hGood c R hall
  have hK : 0 ≤ K := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg _
    positivity
  have hMain : UpperFlank.listAbs d.χ (d.change c R I Prod.fst) ≤
      K * (4 * (d.cut^(a-2) * d.D₂)) := by
    calc UpperFlank.listAbs d.χ (d.change c R I Prod.fst)
        ≤ Heat.Placement.integrateSlots d.ν g R.freeSlots id := hFub
      _ ≤ Heat.Placement.integrateSlots d.ν b R.freeSlots id := hSlot
      _ = K * Heat.Placement.integrateSlots d.ν (fun σ => d.envelope R I 0 σ)
          R.freeSlots id := hFactor
      _ ≤ K * (4 * (d.cut^(a-2) * d.D₂)) := mul_le_mul_of_nonneg_left hEnv hK
  exact hMain.trans (so_price d k hGood hall.1)

public theorem ShortOrderedFreshSum : SKSharp.ShortOrderedFreshSumStatement := by
  intro s n d k hGood hPanels hFixed a c R hall
  have ha := hall.1
  have hIcard : (Finset.range a).card = a := Finset.card_range a
  have hIso : ShortOrderedData.isolates (Finset.range a).card (Finset.range a) c R := by
    simp only [Finset.mem_Icc] at ha
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, ha.2⟩, hall.2.1, subset_rfl,
      ⟨0, Finset.mem_range.mpr (by omega)⟩, rfl, so_active c R hall, fun _ => hall.2.2.2⟩
  have hP := hPanels c R (Finset.range a) hIso Prod.fst (so_between d)
  rw [hIcard] at hP
  obtain ⟨_, hChInt, hOmInt, hOm⟩ := hP
  have hCh := so_change_cost d k hGood c R hall hFixed
  have hEq : d.diff c R (Finset.range a) Prod.fst =
      (fun z => d.omitted c R (Finset.range a) Prod.fst z +
        d.change c R (Finset.range a) Prod.fst z) := by
    funext z
    unfold ShortOrderedData.omitted
    ring
  have hExc : 0 ≤ (d.W k)^5*d.H*d.x.r^10 := by
    have hr : 0 < d.x.r := radius_pos d.D.positiveSize
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have hL : 0 ≤ d.L := by
      have := Real.log_nonneg d.x.one
      show 0 ≤ 1 + Real.log d.x.A
      linarith
    have hW : 0 ≤ d.W k := mul_nonneg hk hL
    have := so_H_nonneg d
    positivity
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact hOmInt.add hChInt
  · rw [hEq]
    calc UpperFlank.listAbs d.χ (fun z => d.omitted c R (Finset.range a) Prod.fst z +
          d.change c R (Finset.range a) Prod.fst z)
        ≤ UpperFlank.listAbs d.χ (d.omitted c R (Finset.range a) Prod.fst) +
            UpperFlank.listAbs d.χ (d.change c R (Finset.range a) Prod.fst) :=
          so_listAbs_add hOmInt hChInt
      _ ≤ d.err k a + d.price k a := add_le_add hOm hCh
      _ ≤ 2 * d.err k a := by
          show _ ≤ 2 * (d.price k a + (d.W k)^5*d.H*d.x.r^10)
          linarith

end SKSharp.Short.Proofs
