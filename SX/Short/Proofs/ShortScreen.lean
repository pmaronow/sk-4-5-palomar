module
public import SX.Short.Statements.Higher
import EnergyTrimNamed
import HeatPairTrialMarginal
import HeatCubicTrialFamily
import HeatCubicFluctuationLaw
import ShortMixedStampedLinear
import HeatCubicSlotCharge

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.Placement Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Sites
open Cavity History Thermal SKSharp.Path BudgetScale UpperFlank
open scoped Classical

noncomputable section

set_option maxHeartbeats 850000

mutual
  private theorem weak_step {X : Type} (σ : Times) (x : X) (u a : ClockLevel)
      (T : CompactTree X) {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (ha : s.draw.Allows σ) :
      Deletion.Ordered (σ a) (s.result.retimeClocks σ) := by
    cases T with
    | leaf M =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · exact ⟨ha.1.le, trivial, trivial, trivial⟩
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
        or_false] at hs
      rcases hs with ⟨s, hs, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, weak_forest_step σ x u p cs hs hT.2 ha⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · exact ⟨ha.1.le, ⟨ha.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem weak_forest_step {X : Type} (σ : Times) (x : X) (u a : ClockLevel)
      (cs : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a cs)
      (hT : Deletion.OrderedForest (σ a) (cs.retimeClocks σ)) (ha : s.draw.Allows σ) :
      Deletion.OrderedForest (σ a) (s.result.retimeClocks σ) := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨weak_step σ x u a T hs hT.1 ha, hT.2⟩
      · exact ⟨hT.1, weak_forest_step σ x u a cs hs hT.2 ha⟩
  termination_by structural cs
end

private theorem weak_route {X : Type} (σ : Times) {a : ClockLevel}
    {l : List (X × ClockLevel)} {T : CompactTree X} {R : Route X} (hR : R ∈ routes a l T)
    (hT : Deletion.Ordered (σ a) (T.retimeClocks σ)) (ha : R.allowed σ) :
    Deletion.Ordered (σ a) (R.tree.retimeClocks σ) := by
  induction l generalizing T R with
  | nil =>
    obtain rfl : R = ⟨[],T⟩ := by simpa only [routes, List.mem_singleton] using hR
    exact hT
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [routes] at hR
    obtain ⟨s,hs,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hR
    exact ih (R := r) hr (weak_step σ x u a T hs hT (ha _ (List.mem_cons_self ..)))
      (fun d hd => ha d (List.mem_cons_of_mem _ hd))

private theorem run_weak_congr {X : Type} (w : CompactWeights) (a : ClockLevel)
    (l : List X) (T : CompactTree X) (hT : Deletion.Ordered a T) {f g : CompactTree X → ℝ}
    (he : ∀ U, Deletion.Ordered a U → f U = g U) : T.run w a l f = T.run w a l g := by
  induction l generalizing T with
  | nil => exact he T hT
  | cons x l ih =>
    rw [CompactTree.run, CompactTree.run]
    exact Deletion.choice_order w x a T hT _ _ (fun U hU => ih U hU)

private def avoidsObserved {O : Type} (A : Labels) (ps : List Level)
    (U : CompactTree (Name O)) : Prop :=
  ∀ i ∈ A, U.sharedLevel (mark i false) (mark i true) ∉ ps

private theorem avoids_measurable {O : Type} (A : Labels) (ps : List Level)
    (S : CompactShape (Name O)) :
    MeasurableSet {p : Unit × clocks S | avoidsObserved A ps (CompactShape.realize S p.2)} := by
  let _ := clockBorel S
  have he : {p : Unit × clocks S | avoidsObserved A ps (CompactShape.realize S p.2)} =
      ⋂ i ∈ A, ((fun p : Unit × clocks S =>
        (CompactShape.realize S p.2).sharedLevel (mark i false) (mark i true)) ⁻¹'
        (↑ps.toFinset : Set Level))ᶜ := by
    ext p
    simp only [avoidsObserved, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_preimage,
      Finset.mem_coe, List.mem_toFinset]
  rw [he]
  exact Finset.measurableSet_biInter _ fun i _ =>
    (ps.toFinset.finite_toSet.measurableSet.preimage
      ((continuous_sharedLevel (mark i false) (mark i true) S).measurable.comp measurable_snd)).compl

private theorem free_atomless {D : Trial} (hG : VarianceClockGeometry D)
    (hmass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  obtain ⟨_, _, _, ⟨e, he⟩, hmono, _⟩ := hG
  have hm : Measurable (varianceMap D) := by
    rw [← funext he]
    exact e.continuous.measurable
  have ha := hmass.2.2.2.2.2.1 (varianceMap D q)
  rw [imageFreeMeasure, Measure.map_apply hm (measurableSet_singleton _)] at ha
  have hs : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, hmono.injective.eq_iff]
  rwa [hs] at ha

private theorem fold_stamp_unchanged {I : Type} (v t : I → Level) (l : List I) (σ : Times)
    {q : Level} (hq : ∀ i ∈ l, q ≠ v i) :
    (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) q = σ q := by
  induction l generalizing σ with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj)),
      Function.update_of_ne (hq i (List.mem_cons_self ..))]

private theorem fold_stamp_written {I : Type} (v t : I → Level) (hv : Function.Injective v)
    (l : List I) (σ : Times) (hn : l.Nodup) {i : I} (hi : i ∈ l) :
    (l.foldl (fun τ j => Function.update τ (v j) (t j)) σ) (v i) = t i := by
  induction l generalizing σ with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hi with rfl | hi
    · have hh (k : I) (hk : k ∈ l) : v i ≠ v k := by
        intro he
        exact hj ((hv he).symm ▸ hk)
      rw [List.foldl_cons, fold_stamp_unchanged v t l _ hh, Function.update_self]
    · exact ih _ hl hi

private theorem fold_stamp_update {I : Type} (v t : I → Level) (l : List I) (σ : Times)
    {q : Level} (r : Level) (hq : ∀ i ∈ l, q ≠ v i) :
    l.foldl (fun τ i => Function.update τ (v i) (t i)) (Function.update σ q r) =
      Function.update (l.foldl (fun τ i => Function.update τ (v i) (t i)) σ) q r := by
  induction l generalizing σ with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    rw [Function.update_comm (hq i (List.mem_cons_self ..)),
      ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj))]

private theorem panel_v_interior {h a : ℕ} (c : ShortPanel h a) (i : Fin h) :
    c.v i ∈ Ioo (0:Level) 1 :=
  c.interior _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

private theorem panel_p_interior {h a : ℕ} (c : ShortPanel h a) : c.p ∈ Ioo (0:Level) 1 :=
  c.interior _ (by simp)

private theorem clock_v {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) (i : Fin h) :
    c.clock t σ (c.v i) = t.1 i := by
  have hlt := List.pairwise_append.mp c.ordered
  have hv : Function.Injective c.v := by
    intro j k hjk
    rcases lt_trichotomy j k with h | rfl | h
    · exact False.elim ((List.pairwise_ofFn.mp hlt.1 h).ne hjk)
    · rfl
    · exact False.elim ((List.pairwise_ofFn.mp hlt.1 h).ne hjk.symm)
  have hp : c.v i ≠ c.p := (hlt.2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (by simp)).ne
  simp only [ShortPanel.clock, Function.update_of_ne (panel_v_interior c i).2.ne,
    Function.update_of_ne (panel_v_interior c i).1.ne', Function.update_of_ne hp]
  exact fold_stamp_written c.v t.1 hv _ _ (List.nodup_finRange _) (by simp)

private theorem clock_p {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ c.p = t.2 := by
  simp only [ShortPanel.clock, Function.update_of_ne (panel_p_interior c).2.ne,
    Function.update_of_ne (panel_p_interior c).1.ne', Function.update_self]

private theorem clock_zero {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 0 = 0 := by
  simp only [ShortPanel.clock, Function.update_of_ne (show (0:Level) ≠ 1 from zero_ne_one),
    Function.update_self]

private theorem clock_one {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    c.clock t σ 1 = 1 := by simp only [ShortPanel.clock, Function.update_self]

private theorem clock_update {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times)
    {q : Level} (r : Level) (h0 : q ≠ 0) (h1 : q ≠ 1) (hp : q ≠ c.p)
    (hv : ∀ i, q ≠ c.v i) :
    c.clock t (Function.update σ q r) = Function.update (c.clock t σ) q r := by
  simp only [ShortPanel.clock, fold_stamp_update c.v t.1 _ σ r (fun i _ => hv i),
    Function.update_comm (β := fun _ : Level => Level) hp r t.2,
    Function.update_comm (β := fun _ : Level => Level) h0 r 0,
    Function.update_comm (β := fun _ : Level => Level) h1 r 1]

private theorem comb_retime {X : Type} (γ : Times) (x y : X) (p : Level) (B : Observations X) :
    (combTree x y p B).retimeClocks γ = combTree x y (γ p) (B.map fun z => (γ z.1,z.2)) := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q,x',y'⟩ := z
    simp only [comb_cons, List.map_cons, CompactTree.retimeClocks, CompactForest.retimeClocks,
      retimeTwig, ih]

private theorem initial_retime {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (jointTree (c.v,c.p)).retimeClocks (c.clock t σ) = jointTree t := by
  unfold jointTree
  rw [comb_retime, clock_p]
  congr 1
  simp only [jointPast, List.map_ofFn, Function.comp_def, clock_v]

private theorem comb_weak {X : Type} (x y : X) (p a : Level) (B : Observations X)
    (h : (a :: (B.map Prod.fst ++ [p])).Pairwise (· ≤ ·)) :
    Deletion.Ordered a (combTree x y p B) := by
  induction B generalizing a with
  | nil =>
    exact ⟨(List.pairwise_cons.mp h).1 p (by simp), trivial, trivial, trivial⟩
  | cons z B ih =>
    obtain ⟨q,b,d⟩ := z
    rw [comb_cons]
    simp only [List.map_cons, List.cons_append] at h
    exact ⟨(List.pairwise_cons.mp h).1 q (List.mem_cons_self ..), trivial, trivial,
      ih q (List.pairwise_cons.mp h).2, trivial⟩

private theorem joint_weak {D : Trial} {h : ℕ} {t : JointTimes h}
    (ht : t ∈ jointDomain D h (· ≤ ·)) : Deletion.Ordered 0 (jointTree t) := by
  apply comb_weak
  have hp : (jointPast t.1).map Prod.fst = List.ofFn t.1 := by
    rw [jointPast, List.map_ofFn]
    rfl
  rw [hp, List.pairwise_cons]
  exact ⟨fun q _ => q.property.1, ht.1⟩

private theorem joint_forks {h : ℕ} (t : JointTimes h) (q : Level) :
    q ∈ (jointTree t).forkNodes ↔ q ∈ List.ofFn t.1 ++ [t.2] := by
  simp only [jointTree, comb_forks, jointPast, List.map_ofFn, List.mem_append,
    List.mem_singleton]
  rfl

private theorem clock_update_free {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) (t : JointTimes h) {q : Level} (hq : q ∈ R.freeSlots) (σ : Times) (r : Level) :
    c.clock t (Function.update σ q r) = Function.update (c.clock t σ) q r := by
  have hf := freeSlots_disjoint c.valid.fresh hR hq
  have hnot : q ∉ List.ofFn c.v ++ [c.p] := fun h =>
    hf (Finset.mem_insert_of_mem ((joint_forks (c.v,c.p) q).mpr h))
  refine clock_update c t σ r (fun e => hf (Finset.mem_insert.mpr (.inl e)))
    (fun e => c.valid.route_top hR (e ▸ hq)) ?_ ?_
  · intro e
    exact hnot (List.mem_append_right _ (List.mem_singleton.mpr e))
  · intro i e
    exact hnot (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,e.symm⟩))

private theorem integrate_clock (ν : Measure ClockLevel) (F : Times → ℝ) (l : List ClockLevel)
    (γ : Times → Times) (h : ∀ u ∈ l, ∀ σ r, γ (Function.update σ u r) = Function.update (γ σ) u r)
    (σ : Times) : integrateSlots ν F l (γ σ) = integrateSlots ν (F ∘ γ) l σ := by
  induction l generalizing σ with
  | nil => rfl
  | cons u l ih =>
    simp only [integrateSlots]
    apply integral_congr_ae
    exact .of_forall fun r => by
      change integrateSlots ν F l (Function.update (γ σ) u r) =
        integrateSlots ν (F ∘ γ) l (Function.update σ u r)
      rw [← h u (List.mem_cons_self ..), ih (fun v hv => h v (List.mem_cons_of_mem _ hv))]

private theorem panel_trim_old {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times) :
    (c.tree R t σ).trimKeep (fun z => z ∈ emptyNames (JointName h)) = some (jointTree t) := by
  let M := emptyNames (JointName h)
  have hbase : (jointTree (c.v,c.p)).trimKeep (fun z => z ∈ M) =
      some (jointTree (c.v,c.p)) := by
    apply CompactTree.trimKeep_all_reduced _ _ (comb_reduced _ _ _ _)
    intro z hz
    change z ∈ M.val
    change z ∈ (jointTree (c.v,c.p)).labels at hz
    rwa [← c.valid.names]
  have hnew : ∀ z ∈ c.tags, z.1 ∉ M := by
    intro z hz
    apply avoids_old (Finset.range a)
    rw [← c.valid.tags_eq]
    exact List.mem_map_of_mem hz
  have he := (route_prune hnew hR).trans hbase
  change (R.tree.retimeClocks (c.clock t σ)).trimKeep (fun z => z ∈ M) = _
  rw [CompactTree.retime_trim, he, Option.map_some, initial_retime]

private theorem shape_count {X : Type} (T : CompactTree X) (x : X) :
    (shapeLabels (shapeOf T).1).count x = T.labels.count x := by
  rw [← labels_realize _ (shapeOf T).2, realize_shapeOf]

private theorem named_trim_forward {X : Type} {D : Trial} (ht : 0 < D.ρ)
    (T U : CompactTree X) (ho : T.forward 0) (M : Finset X)
    (hn : T.labels.Nodup) (hT : ∀ x ∈ M, x ∈ T.labels) (hU : U.labels = M.val)
    (he : T.trimKeep (fun x => x ∈ M) = some U)
    (F : Assignment (Configuration D.N) M → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun y => F (fun x => y x)) =
      U.namedEval (trialCompleted D ht) D.profile.val D.s (fun y => F (fun x => y x)) := by
  let B := trialCompleted D ht
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let u := (shapeOf U).1
  let r := (shapeOf U).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ := outcomeSingleton (S := Configuration D.N) u
  let _ := kernel_markov B D.profile.val 0 t q
  let _ := kernel_markov B D.profile.val 0 u r
  change (∫ y, F (readNames M t y) ∂spinLaw B D.profile.val D.s t q) =
    ∫ y, F (readNames M u y) ∂spinLaw B D.profile.val D.s u r
  rw [spinLaw, spinLaw, Measure.comp_eq_comp_const_apply, Measure.comp_eq_comp_const_apply,
    Kernel.integral_comp Integrable.of_finite, Kernel.integral_comp Integrable.of_finite]
  exact integral_congr_ae (.of_forall (kernel_named_trim B D.profile.val 0 T U ho M F he
    (fun x hx => (shape_count T x).trans (Multiset.count_eq_one_of_mem hn (hT x hx)))
    (fun x hx => (shape_count U x).trans
      (hU.symm ▸ Multiset.count_eq_one_of_mem M.nodup hx))))

private theorem panel_old_marginal {D : Trial} {h a : ℕ} (ht : 0 < D.ρ)
    (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs) (t : JointTimes h) (σ : Times)
    (ho : (c.tree R t σ).forward 0) (G : JointTest h D.N) :
    jointExpect D ht (c.tree R t σ) G = jointExpect D ht (jointTree t) G := by
  let M := emptyNames (JointName h)
  have hRlabels : (c.tree R t σ).labels = (active (O := JointName h) (Finset.range a)).val :=
    (retime_labels _ _).trans (c.valid.route_labels hR)
  have hOld : (jointTree t).labels = M.val := by
    rw [← initial_retime c t σ, retime_labels]
    exact c.valid.names
  exact named_trim_forward ht _ _ ho M (hRlabels.symm ▸ (active _).nodup)
    (fun z hz => hRlabels.symm ▸ active_mono (Finset.empty_subset _) hz)
    hOld (panel_trim_old c hR t σ)
    (fun v => G (fun o => v ⟨Sum.inl o, active_original ∅ o⟩))

mutual
  private theorem trim_tree_reduced {X : Type} (keep : X → Prop) (T : CompactTree X)
      {U : CompactTree X} (h : T.trimKeep keep = some U) : U.Reduced := by
    cases T with
    | leaf A =>
      change (if A.filter keep = 0 then none else some (CompactTree.leaf (A.filter keep))) = some U at h
      split at h
      · contradiction
      · next hn => cases h; exact hn
    | fork q P =>
      have hP := trim_forest_reduced keep P
      rw [Deletion.trim_fork] at h
      cases he : P.trimKeep keep with
      | nil => rw [he, Deletion.contract] at h; contradiction
      | cons V Q =>
        rw [he] at hP h
        cases Q with
        | nil => cases h; exact hP.1
        | cons W Q => cases h; exact ⟨by simp [CompactForest.length]; omega, hP⟩
  termination_by structural T

  private theorem trim_forest_reduced {X : Type} (keep : X → Prop) (P : CompactForest X) :
      ReducedForest (P.trimKeep keep) := by
    cases P with
    | nil => trivial
    | cons T Q =>
      rw [CompactForest.trimKeep]
      cases he : T.trimKeep keep with
      | none => exact trim_forest_reduced keep Q
      | some U => exact ⟨trim_tree_reduced keep T he, trim_forest_reduced keep Q⟩
  termination_by structural P
end

private theorem filtered_labels {X : Type} (keep : X → Prop) (L : Multiset X) (M : Finset X)
    (hn : L.Nodup) (hm : ∀ z, z ∈ M ↔ z ∈ L ∧ keep z) :
    L.filter keep = M.val := by
  apply le_antisymm
  · exact (Multiset.le_iff_subset (hn.filter _)).mpr
      (fun z hz => (hm z).mpr (Multiset.mem_filter.mp hz))
  · exact (Multiset.le_iff_subset M.nodup).mpr
      (fun z hz => Multiset.mem_filter.mpr ((hm z).mp hz))

private theorem trim_to_twig {X : Type} (keep : X → Prop) (T : CompactTree X)
    (hn : T.labels.Nodup) (x : X) (hx : x ∈ T.labels)
    (hk : ∀ z ∈ T.labels, keep z ↔ z = x) : T.trimKeep keep = some (twig x) := by
  obtain ⟨U,he⟩ := Spine.trim_some_of_mem T keep hx ((hk x hx).mpr rfl)
  have hL := T.trimKeep_labels keep
  rw [he, Option.elim_some] at hL
  have hF : T.labels.filter keep = {x} := filtered_labels keep T.labels {x} hn (by
    intro z
    rw [Finset.mem_singleton]
    exact ⟨fun e => e.symm ▸ ⟨hx, (hk x hx).mpr rfl⟩,
      fun hz => (hk z hz.1).mp hz.2⟩)
  rw [he, reduced_singleton (trim_tree_reduced keep T he) x (hL.trans hF)]

private theorem trim_plug_inside {X : Type} (keep : X → Prop) (S : Spine X) {T U : CompactTree X}
    (hS : ∀ x ∈ S.labels, ¬keep x) (hU : T.trimKeep keep = some U) :
    (S.plug T).trimKeep keep = some U := by
  induction S with
  | hole => exact hU
  | fork p L S R ih =>
    have hL : L.trimKeep keep = .nil :=
      CompactForest.trimKeep_eq_nil_of_none_kept keep L
        (fun x hx => hS x (by simp [Spine.labels, hx]))
    have hR : R.trimKeep keep = .nil :=
      CompactForest.trimKeep_eq_nil_of_none_kept keep R
        (fun x hx => hS x (by simp [Spine.labels, hx]))
    rw [Spine.plug, Deletion.trim_fork, Spine.trim_append, CompactForest.trimKeep, hL, hR,
      ih (fun x hx => hS x (by simp [Spine.labels, hx]))]
    rfl

private theorem trimmed_child {X : Type} (keep : X → Prop) (P : CompactForest X)
    {T U : CompactTree X} (hT : T ∈ P.trees) (he : T.trimKeep keep = some U) :
    U ∈ (P.trimKeep keep).trees := by
  obtain ⟨L,R,rfl⟩ := CompactForest.locate_tree T P hT
  rw [Spine.trim_append, CompactForest.trimKeep, he, Spine.forestTrees_append]
  simp [CompactForest.trees]

private theorem forest_two_of_mem {X : Type} (P : CompactForest X) {U V : CompactTree X}
    (hU : U ∈ P.trees) (hV : V ∈ P.trees) (hne : U ≠ V) (hP : P.length ≤ 2) :
    P = .cons U (.cons V .nil) ∨ P = .cons V (.cons U .nil) := by
  cases P with
  | nil => simp [CompactForest.trees] at hU
  | cons A P =>
    cases P with
    | nil =>
      simp only [CompactForest.trees, List.mem_singleton] at hU hV
      exact (hne (hU.trans hV.symm)).elim
    | cons B P =>
      have hnil : P = .nil := by
        cases P with
        | nil => rfl
        | cons C Q => simp only [CompactForest.length] at hP; omega
      subst P
      simp only [CompactForest.trees, List.mem_cons, List.not_mem_nil, or_false] at hU hV
      rcases hU with rfl | rfl <;> rcases hV with rfl | rfl
      · exact (hne rfl).elim
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (hne rfl).elim

private theorem trim_pair_forward_shape {X : Type} (T : CompactTree X)
    (hn : T.labels.Nodup) {x y : X} (hxy : x ≠ y) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hs : ¬T.shareLeaf x y) :
    ∃ U, T.trimKeep (fun z => z ∈ ({x,y} : Finset X)) = some U ∧
      Rearranged U (Heat.Spine.pairSlot (T.sharedLevel x y) x y) := by
  let M : Finset X := {x,y}
  let keep := fun z => z ∈ M
  obtain ⟨S,p,P,A,B,hT,hA,hB,hAB,hxA,hyB,hp⟩ := T.splitPair_fork hn hx hy hs
  have hxP := (CompactForest.label_mem_trees P x).mpr ⟨A,hA,hxA⟩
  have hyP := (CompactForest.label_mem_trees P y).mpr ⟨B,hB,hyB⟩
  rw [hT, Spine.plug_labels] at hn
  obtain ⟨_,hP,hd⟩ := Multiset.nodup_add.mp hn
  change (forestLabels P).Nodup at hP
  have hS : ∀ z ∈ S.labels, ¬keep z := by
    intro z hz hk
    apply Multiset.disjoint_left.mp hd hz
    change z ∈ forestLabels P
    simp only [keep, M, Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact hxP
    · exact hyP
  have hchild (C : CompactTree X) (hC : C ∈ P.trees) : C.labels.Nodup := by
    obtain ⟨L,R,h⟩ := CompactForest.locate_tree C P hC
    rw [h, Spine.append_labels, forestLabels] at hP
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hP).2.1).1
  have hyA : y ∉ A.labels := fun hz => hAB (CompactForest.unique_label_child hP hA hB hz hyB)
  have hxB : x ∉ B.labels := fun hz => hAB (CompactForest.unique_label_child hP hA hB hxA hz)
  have htA := trim_to_twig keep A (hchild A hA) x hxA (by
    intro z hz
    simp only [keep, M, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.resolve_right (fun e => hyA (e ▸ hz)), Or.inl⟩)
  have htB := trim_to_twig keep B (hchild B hB) y hyB (by
    intro z hz
    simp only [keep, M, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => h.resolve_left (fun e => hxB (e ▸ hz)), Or.inr⟩)
  have hlen := reducedForest_length_le_card (trim_forest_reduced keep P)
  rw [CompactForest.trimKeep_labels] at hlen
  have hfilter := filtered_labels keep (forestLabels P) M hP (by
      intro z
      refine ⟨fun hz => ⟨?_,hz⟩, And.right⟩
      simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hxP
      · exact hyP)
  rw [hfilter] at hlen
  have hlen' : (P.trimKeep keep).length ≤ 2 := by simpa [M, hxy] using hlen
  have hne : twig x ≠ twig y := by
    intro he
    apply hxy
    simpa [twig] using he
  obtain hP' | hP' := forest_two_of_mem _ (trimmed_child keep P hA htA)
    (trimmed_child keep P hB htB) hne hlen'
  · refine ⟨Heat.Spine.pairSlot p x y, ?_, ?_⟩
    · rw [hT]
      apply trim_plug_inside keep S hS
      rw [Deletion.trim_fork, hP']
      rfl
    · rw [hp]
      exact Rearranged.refl _
  · refine ⟨Heat.Spine.pairSlot p y x, ?_, ?_⟩
    · rw [hT]
      apply trim_plug_inside keep S hS
      rw [Deletion.trim_fork, hP']
      rfl
    · rw [hp]
      exact Rearranged.swap p .nil (.cons (twig y) .nil) (.cons (twig x) .nil) .nil

private theorem named_pair_forward {X : Type} {D : Trial} (ht : 0 < D.ρ)
    (T : CompactTree X) (ho : T.forward 0) (hn : T.labels.Nodup)
    {x y : X} (hxy : x ≠ y) (hx : x ∈ T.labels) (hy : y ∈ T.labels)
    (hs : ¬T.shareLeaf x y) (F : PairSpin D → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun z => F (z x, z y)) =
      ∫ z, F z.2 ∂replicaLaw D (T.sharedLevel x y) := by
  let M : Finset X := {x,y}
  let q := T.sharedLevel x y
  let P := Spine.pairSlot q x y
  have hxM : x ∈ M := Finset.mem_insert_self ..
  have hyM : y ∈ M := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hM (z : X) (hz : z ∈ M) : z ∈ T.labels := by
    simp only [M, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hP : P.labels = M.val := by
    change (Scalar.scalarPairTree x y q).labels = M.val
    rw [Scalar.scalarPairTree_labels]
    simp [M, hxy]
  obtain ⟨U,hU,hUP⟩ := trim_pair_forward_shape T hn hxy hx hy hs
  have hUl : U.labels = M.val := hUP.labels.trans hP
  let G (v : Assignment (Configuration D.N) M) := F (v ⟨x,hxM⟩, v ⟨y,hyM⟩)
  refine (named_trim_forward ht T U ho M hn hM hUl hU G).trans ?_
  refine (hUP.namedEval_eq _ _ _ (hUl.symm ▸ M.nodup) _).trans ?_
  have hFork := Spine.trialNamedEndpoint_pairFork D ht q hxy M hxM hyM F
  rw [Spine.namedTrialEndpoint, endpointValue] at hFork
  rw [CompactShape.clip_eq _ _ _
    (Spine.pairSlot_ordered (show (0 : Level) ≤ q from bot_le) x y), mapClocks_id] at hFork
  simpa only [CompactTree.namedEval, P, G, read_mem _ hxM, read_mem _ hyM] using hFork

private theorem panel_ordered {D : Trial} {h a : ℕ} (c : ShortPanel h a)
    {R : ShortRoute h} (hR : R ∈ c.rs) {t : JointTimes h}
    (ht : t ∈ jointDomain D h (· ≤ ·)) (σ : Times) (hL : c.legal R t σ) :
    Deletion.Ordered 0 (c.tree R t σ) := by
  have hb : Deletion.Ordered (c.clock t σ 0)
      ((jointTree (c.v,c.p)).retimeClocks (c.clock t σ)) := by
    rw [clock_zero, initial_retime]
    exact joint_weak ht
  have ho := weak_route (c.clock t σ) hR hb hL
  rwa [clock_zero] at ho

private theorem endpoint_weak {O : Type} (D : Trial) (ht : 0 < D.ρ) (φ : ℝ → ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Labels) (U : CompactTree (Name O))
    (ho : Deletion.Ordered 0 U) :
    endpointProductMoment D ht φ G A U =
      U.namedEval (trialCompleted D ht) D.profile.val D.s
        (fun y => G (old y) * ∏ i ∈ A, φ (markedFluctuation D i U y)) := by
  let S := (shapeOf U).1
  let q := (shapeOf U).2
  have he : CompactShape.realize S q = U := realize_shapeOf U
  have hc : clockOrdered 0 S q := Sites.forward 0 U ho
  conv_lhs => rw [← he, endpointProductMoment, endpointValue_ordered _ _ _ _ _ _ _ hc, mapClocks_id]
  conv_rhs => rw [← he, CompactTree.namedEval_realize]
  rfl

private theorem clip_measurable (b : ℝ) : Measurable (SKUpper.clip b) :=
  measurable_const.max (measurable_const.min measurable_id)

section Panels

variable {s : ShortScope} {n h a : ℕ} {x : ShortCase s n}

private def panelIntegrand (f : ShortFrame x) (c : ShortPanel h a)
    (R : ShortRoute h) (t : JointTimes h) (φ : ℝ → ℝ) (G : JointTest h x.D.N) (σ : Times) :=
  if avoidsObserved (Finset.range a) (List.ofFn t.1 ++ [t.2]) (c.tree R t σ) then
    c.coeff f R t σ *
      endpointProductMoment x.D f.ht.1 φ G (Finset.range a) (c.tree R t σ)
  else 0

private theorem panel_expand (f : ShortFrame x) (c : ShortPanel h a)
    {t : JointTimes h} (ht : t ∈ jointDomain x.D h (· ≤ ·))
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφB : ∀ z, |z| ≤ 2 → |φ z| ≤ 2)
    (G : JointTest h x.D.N) (hν : ∀ p, freeMeasure x.D {p} = 0) :
    (jointTree t).run (.ofFree x.D.s (freeMeasure x.D)) 0 (tags marks (Finset.range a))
      (fun U => if avoidsObserved (Finset.range a) (List.ofFn t.1 ++ [t.2]) U then
        scalarFactor f.Q x.D.profile.val (pair (none,false) (none,true)) (Finset.range a) U *
          U.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
            (fun y => G (old y) * ∏ i ∈ Finset.range a, φ (markedFluctuation x.D i U y))
        else 0) =
      (c.rs.map (fun R => integrateSlots (freeMeasure x.D)
        (panelIntegrand f c R t φ G) R.freeSlots id)).sum := by
  let D := x.D
  let W := CompactWeights.ofFree D.s (freeMeasure D)
  let _ : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure W.free := freeMeasure_finite_reserve D
  let A := Finset.range a
  let L := pair (none,false) (none,true) (O := JointName h)
  let J := endpointCubicTest D f.ht.1 f.Q φ G L A
  let H := fun U => if avoidsObserved A (List.ofFn t.1 ++ [t.2]) U then J U else 0
  let F (U : CompactTree (Name (JointName h))) :=
    if avoidsObserved A (List.ofFn t.1 ++ [t.2]) U then
      scalarFactor f.Q D.profile.val L A U *
        U.namedEval (trialCompleted D f.ht.1) D.profile.val D.s
          (fun y => G (old y) * ∏ i ∈ A, φ (markedFluctuation D i U y))
    else 0
  have hc (U) (ho : Deletion.Ordered 0 U) : F U = H U := by
    simp only [F, H, J, endpointCubicTest, endpoint_weak D f.ht.1 φ G A U ho]
  have hj : TreeTestMeasurable (fun _ : Unit => J) :=
    endpointCubicTest_measurable D f.ht.1 f.Q φ hφ (fun _ : Unit => G)
      (fun _ => measurable_const) L (fun y => (pair_abs _ _ y).le) A
  have hm : TreeTestMeasurable (fun _ : Unit => H) := fun S =>
    (hj S).ite (avoids_measurable A (List.ofFn t.1 ++ [t.2]) S) measurable_const
  obtain ⟨C, hC, hG⟩ := finite_bound G
  let B := cumulantBound A * (C * (2:ℝ)^A.card)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hh (U) : ‖H U‖ ≤ B := by
    unfold H
    split
    · exact endpointCubicTest_bound D f.ht.1 f.Q φ zero_le_two hC hφB G hG L
        (fun y => (pair_abs _ _ y).le) A U
    · simpa only [norm_zero] using hB
  have hw := ofFree_continuous D.s hν
  have he := run_panels (CompactWeights.ofFree_bounded D.s (freeMeasure D))
    hw.1.measurable hw.2.measurable hm hB hh c.valid.fresh (c.clock t id)
  change ((jointTree (c.v,c.p)).retimeClocks (c.clock t id)).run W ((c.clock t id) 0)
    (c.tags.map Prod.fst) H = _ at he
  rw [initial_retime, clock_zero, c.valid.tags_eq] at he
  change (jointTree t).run W 0 (tags marks A) F = _
  rw [run_weak_congr W 0 _ _ (joint_weak ht) hc, he]
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  rw [integrate_clock _ _ _ _ (fun q hq σ r => clock_update_free c hR t hq σ r)]
  congr 1
  funext σ
  simp only [Function.comp_apply, Route.panel, H, J, endpointCubicTest, panelIntegrand,
    ShortPanel.tree, ShortPanel.coeff, A, L, D, mul_assoc]
  split_ifs <;> simp only [mul_zero]

private theorem shared_is_free (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs)
    (t : JointTimes h) (σ : Times)
    (hg : avoidsObserved (Finset.range a) (List.ofFn t.1 ++ [t.2]) (c.tree R t σ))
    {i : ℕ} (hi : i ∈ Finset.range a)
    (hs : ¬(c.tree R t σ).shareLeaf (mark i false) (mark i true)) :
    let q := R.tree.sharedLevel (mark i false) (mark i true)
    q ∈ R.freeSlots ∧ (c.tree R t σ).sharedLevel (mark i false) (mark i true) = σ q := by
  let q := R.tree.sharedLevel (mark i false) (mark i true)
  have he : (c.tree R t σ).sharedLevel (mark i false) (mark i true) = c.clock t σ q :=
    retime_sharedLevel _ (clock_one c t σ) _ _ _
  have hl := c.valid.route_labels hR
  have hm (b : Bool) : mark i b ∈ R.tree.labels := by
    rw [hl, Finset.mem_val]
    exact (active_mark _ _ _).mpr hi
  have hs₀ : ¬R.tree.shareLeaf (mark i false) (mark i true) :=
    fun hh => hs ((retime_shareLeaf _ _ _ _).mpr hh)
  have hf := sharedLevel_mem (hl.symm ▸ (active _).nodup) (hm false) (hm true) hs₀
  have hq : q ∈ R.freeSlots := by
    rcases (route_has_slot hR q).mp hf with hq | hq
    · exact hq
    · exfalso
      apply hg i hi
      rw [he]
      rcases List.mem_append.mp ((joint_forks (c.v,c.p) q).mp hq) with hv | hp
      · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hv
        rw [← hj, clock_v]
        exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
      · rw [List.mem_singleton.mp hp, clock_p]
        exact List.mem_append_right _ (by simp)
  have hdis := freeSlots_disjoint c.valid.fresh hR hq
  have hfresh : q ∉ List.ofFn c.v ++ [c.p] := fun hq' =>
    hdis (Finset.mem_insert_of_mem ((joint_forks (c.v,c.p) q).mpr hq'))
  have hzero : q ≠ 0 := fun e => hdis (Finset.mem_insert.mpr (.inl e))
  have hone : q ≠ 1 := fun e => c.valid.route_top hR (e ▸ hq)
  have hp : q ≠ c.p := fun e => hfresh (List.mem_append_right _ (List.mem_singleton.mpr e))
  refine ⟨hq, he.trans ?_⟩
  simp only [ShortPanel.clock, Function.update_of_ne hone, Function.update_of_ne hzero,
    Function.update_of_ne hp]
  apply fold_stamp_unchanged
  intro j _ hj
  exact hfresh (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, hj.symm⟩))

end Panels

private theorem fluctuation_tail {D : Trial} {O : Type} (ht : 0 < D.ρ)
    (T : CompactTree (Name O)) (ho : T.forward 0)
    {A : Labels} [Fintype O] (hl : T.labels = (active (O := O) A).val) {i : ℕ} (hi : i ∈ A)
    {b : ℝ} (hb : 0 ≤ b) :
    let q := T.sharedLevel (mark i false) (mark i true)
    T.namedEval (trialCompleted D ht) D.profile.val D.s
      (fun y => if b < |markedFluctuation D i T y| then (1:ℝ) else 0) ≤
      (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|} := by
  intro q
  by_cases hs : T.shareLeaf (mark i false) (mark i true)
  · simp only [CompactTree.namedEval, markedFluctuation, ite_eq_left hs, abs_zero, not_lt_of_ge hb,
      ite_false, integral_zero]
    exact measureReal_nonneg
  have hm (v : Bool) : mark i v ∈ T.labels := by
    rw [hl, Finset.mem_val]
    exact (active_mark _ _ _).mpr hi
  let F (v : PairSpin D) := if b < |overlap D.N v.1 v.2 - expectedSelfOverlap D q| then (1:ℝ) else 0
  have he := named_pair_forward ht T ho (hl.symm ▸ (active A).nodup) (mark_distinct i)
    (hm false) (hm true) hs F
  have hL : (fun y => if b < |markedFluctuation D i T y| then (1:ℝ) else 0) =
      (fun y => F (y (mark i false), y (mark i true))) := by
    funext y
    simp only [F, markedFluctuation, ite_eq_right hs, atPair, q]
  rw [hL, he]
  have hMeas : Measurable (centeredOverlap D q) :=
    (measurable_of_finite (fun z : PairSpin D =>
      overlap D.N z.1 z.2 - expectedSelfOverlap D q)).comp measurable_snd
  have hE : MeasurableSet {ω | b < |centeredOverlap D q ω|} :=
    measurableSet_lt measurable_const hMeas.abs
  exact le_of_eq (integral_indicator_one hE)

private theorem clip_history_bound (e : ℕ) {r B g : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hScale : 1 ≤ B^e * r^8) :
    |g - SKUpper.clip B g| ≤ 2 * r^8 * |g|^(e+1) := by
  by_cases h : |g| ≤ B
  · rw [clip_eq_input h, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hr _)) (pow_nonneg (abs_nonneg _) _)
  have hbig : 1 ≤ |g|^e * r^8 :=
    hScale.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB (le_of_not_ge h) e) (by positivity))
  have hpow : |g| ≤ r^8 * |g|^(e+1) := by
    calc
      |g| = 1 * |g| := (one_mul _).symm
      _ ≤ (|g|^e * r^8) * |g| := mul_le_mul_of_nonneg_right hbig (abs_nonneg _)
      _ = r^8 * |g|^(e+1) := by rw [pow_succ |g| e]; ac_rfl
  calc
    |g - SKUpper.clip B g| ≤ |g| + |SKUpper.clip B g| := abs_sub _ _
    _ ≤ |g| + |g| := add_le_add_right (clip_abs_le_input hB) _
    _ ≤ _ := by
      rw [mul_assoc, two_mul]
      exact add_le_add hpow hpow

private theorem product_bound (A : Labels) (v : ℕ → ℝ) (h : ∀ i ∈ A, |v i| ≤ 2) :
    |∏ i ∈ A, v i| ≤ (2:ℝ)^A.card := by
  rw [Finset.abs_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) h

private theorem product_clip_error (A : Labels) (v : ℕ → ℝ) (h : ∀ i ∈ A, |v i| ≤ 2)
    {b : ℝ} (hb : 0 ≤ b) :
    |(∏ i ∈ A, v i) - ∏ i ∈ A, SKUpper.clip b (v i)| ≤
      (2 * (2:ℝ)^A.card) * ∑ i ∈ A, (if b < |v i| then (1:ℝ) else 0) := by
  let E (i : ℕ) := if b < |v i| then (1:ℝ) else 0
  have hE (i : ℕ) : 0 ≤ E i := by unfold E; split <;> norm_num
  by_cases hbad : ∃ i ∈ A, b < |v i|
  · obtain ⟨i, hi, ht⟩ := hbad
    have hone : 1 ≤ ∑ j ∈ A, E j :=
      (ite_eq_left ht : E i = 1) ▸ Finset.single_le_sum (fun j _ => hE j) hi
    have hclip (j) (hj : j ∈ A) : |SKUpper.clip b (v j)| ≤ 2 :=
      (clip_abs_le_input hb).trans (h j hj)
    calc
      _ ≤ |∏ j ∈ A, v j| + |∏ j ∈ A, SKUpper.clip b (v j)| := abs_sub _ _
      _ ≤ (2 * (2:ℝ)^A.card) * 1 := by
        simpa only [mul_one, two_mul] using add_le_add (product_bound A v h) (product_bound A _ hclip)
      _ ≤ _ := mul_le_mul_of_nonneg_left hone (by positivity)
  · have he : (∏ i ∈ A, v i) = ∏ i ∈ A, SKUpper.clip b (v i) :=
      Finset.prod_congr rfl fun i hi => (clip_eq_input (le_of_not_gt fun h => hbad ⟨i,hi,h⟩)).symm
    rw [he, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hE i)

private theorem screened_moment_bound {D : Trial} {O : Type} [Fintype O] (ht : 0 < D.ρ) (e : ℕ)
    (T : CompactTree (Name O)) (ho : Deletion.Ordered 0 T)
    {A : Labels} (hA : A.card ≤ 4) (hl : T.labels = (active (O := O) A).val)
    (G : (O → Configuration D.N) → ℝ) {b B r C : ℝ}
    (hb : 0 ≤ b) (hB : 0 ≤ B) (hr : 0 ≤ r) (hC : 1 ≤ C)
    (hScale : 1 ≤ B^e * r^8) (hScale' : B * r^20 ≤ r^8)
    (hOld : jointExpect D ht T (fun y => |G y|^(e+1)) ≤ C)
    (hTail : ∀ i ∈ A, ¬T.shareLeaf (mark i false) (mark i true) →
      let q := T.sharedLevel (mark i false) (mark i true)
      (replicaLaw D q).real {ω | b < |centeredOverlap D q ω|} ≤ r^20) :
    |endpointProductMoment D ht id G A T -
      endpointProductMoment D ht (SKUpper.clip b) (fun y => SKUpper.clip B (G y)) A T| ≤
      160 * C * r^8 := by
  rw [endpoint_weak D ht id G A T ho, endpoint_weak D ht _ _ A T ho]
  let S := (shapeOf T).1
  let μ := spinLaw (trialCompleted D ht) D.profile.val D.s S (shapeOf T).2
  let _ := outcomeSingleton (S := Configuration D.N) S
  let _ : IsProbabilityMeasure μ := spinLaw_probability _ _ _ _ _
  let g (y : Outcome (Configuration D.N) S) := G (old (readName S y))
  let v (y : Outcome (Configuration D.N) S) (i : ℕ) :=
    markedFluctuation D i T (readName S y)
  let E (i : ℕ) (y : Outcome (Configuration D.N) S) :=
    if b < |v y i| then (1:ℝ) else 0
  let P (y) := ∏ i ∈ A, v y i
  let Q (y) := ∏ i ∈ A, SKUpper.clip b (v y i)
  have hp : (2:ℝ)^A.card ≤ 16 :=
    (pow_le_pow_right₀ (by norm_num) hA).trans_eq (by norm_num)
  have hErr (y) :
      |g y * P y - SKUpper.clip B (g y) * Q y| ≤
        32 * r^8 * |g y|^(e+1) + (32 * B) * ∑ i ∈ A, E i y := by
    have hv (i) (_hi : i ∈ A) : |v y i| ≤ 2 := markedFluctuation_abs_le_two D T i _
    have he : 0 ≤ ∑ i ∈ A, E i y := Finset.sum_nonneg fun i _ => by
      unfold E
      split <;> norm_num
    have hP : |P y| ≤ 16 := (product_bound A _ hv).trans hp
    have hQ : |P y - Q y| ≤ 32 * ∑ i ∈ A, E i y := by
      refine (product_clip_error A _ hv hb).trans (mul_le_mul_of_nonneg_right ?_ he)
      linarith only [hp]
    rw [show g y * P y - SKUpper.clip B (g y) * Q y =
        (g y - SKUpper.clip B (g y)) * P y + SKUpper.clip B (g y) * (P y - Q y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add
      (mul_le_mul (clip_history_bound e hr hB hScale) hP (abs_nonneg _) (by positivity))
      (mul_le_mul (clip_abs_bound hB) hQ (abs_nonneg _) hB)).trans_eq ?_
    ring
  have hE (i : ℕ) (hi : i ∈ A) : (∫ y, E i y ∂μ) ≤ r^20 := by
    by_cases hs : T.shareLeaf (mark i false) (mark i true)
    · simp only [E, v, markedFluctuation, ite_eq_left hs, abs_zero, not_lt_of_ge hb, ite_false,
        integral_zero]
      positivity
    · exact (fluctuation_tail ht T (Sites.forward 0 T ho) hl hi hb).trans (hTail i hi hs)
  have hSum : (∑ i ∈ A, ∫ y, E i y ∂μ) ≤ 4 * r^20 := by
    calc
      _ ≤ ∑ _i ∈ A, r^20 := Finset.sum_le_sum hE
      _ = (A.card : ℝ) * r^20 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)
  change |(∫ y, g y * P y ∂μ) - ∫ y, SKUpper.clip B (g y) * Q y ∂μ| ≤ _
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono Integrable.of_finite Integrable.of_finite hErr).trans ?_)
  rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  calc
    _ ≤ 32 * r^8 * C + (32 * B) * (4 * r^20) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hOld (by positivity))
        (mul_le_mul_of_nonneg_left hSum (by positivity))
    _ = 32 * r^8 * C + 128 * (B * r^20) := by ring
    _ ≤ 32 * r^8 * C + 128 * r^8 := by gcongr
    _ = (32 * C + 128) * r^8 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)

private theorem screen_scales {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let B := r^(-(1/200:ℝ))
    1 ≤ B^3999 * r^8 ∧ B * r^20 ≤ r^8 := by
  intro B
  constructor
  · dsimp only [B]
    rw [← Real.rpow_mul_natCast hr.le, ← Real.rpow_add_natCast hr.ne']
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num)
  · dsimp only [B]
    rw [← Real.rpow_add_natCast hr.ne', ← Real.rpow_natCast r 8]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)

private theorem slot_event {ν : Measure ClockLevel} {P : ClockLevel → Prop}
    (hp : ∀ᵐ v ∂ν, P v) (l : List ClockLevel) (σ : Times) (q : ClockLevel) (hq : q ∈ l) :
    SlotsAE ν (fun τ => P (τ q)) l σ := by
  induction l generalizing σ with
  | nil => cases hq
  | cons u l ih =>
    change ∀ᵐ v ∂ν, SlotsAE ν (fun τ => P (τ q)) l (Function.update σ u v)
    by_cases h : q ∈ l
    · exact .of_forall fun v => ih (Function.update σ u v) h
    · have he : q = u := (List.mem_cons.mp hq).resolve_right h
      subst u
      refine hp.mono fun v hv => SlotsAE.if_invariant l (Function.update σ q v) _
        (by simpa only [Function.update_self]) ?_
      intro j hj τ p ht
      have hne : q ≠ j := fun e => h (e.symm ▸ hj)
      simpa only [Function.update_of_ne hne] using ht

private theorem slots_abs_bound {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hm : ν.real univ ≤ 1) (l : List ClockLevel) (F : Times → ℝ) (σ : Times)
    {B : ℝ} (hB : 0 ≤ B) (h : SlotsAE ν (fun τ => |F τ| ≤ B) l σ) :
    |integrateSlots ν F l σ| ≤ B := by
  induction l generalizing σ with
  | nil => exact h
  | cons q l ih =>
    change ∀ᵐ v ∂ν, SlotsAE ν (fun τ => |F τ| ≤ B) l (Function.update σ q v) at h
    rw [integrateSlots, ← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (h.mono fun v hv => by
      simpa only [Real.norm_eq_abs] using ih (Function.update σ q v) hv)).trans
      (mul_le_of_le_one_right hB hm)

section Panels

variable {s : ShortScope} {n h a : ℕ} {x : ShortCase s n}
variable {Z : Type} [MeasurableSpace Z]

private theorem panel_clock_measurable (c : ShortPanel h a) {t : Z → JointTimes h}
    (ht : Measurable t) :
    Measurable (fun z : Z × Times => c.clock (t z.1) z.2) := by
  have hf (L : List (Fin h)) (γ : Z × Times → Times) (hγ : Measurable γ) :
      Measurable (fun z : Z × Times => L.foldl
        (fun τ i => Function.update τ (c.v i) ((t z.1).1 i)) (γ z)) := by
    induction L generalizing γ with
    | nil => exact hγ
    | cons i L ih =>
      exact ih _ ((measurable_update' (a := c.v i)).comp (hγ.prodMk
        ((measurable_pi_apply i).comp (ht.fst.comp measurable_fst))))
  unfold ShortPanel.clock
  exact (measurable_update' (a := 1)).comp
    (((measurable_update' (a := 0)).comp
      (((measurable_update' (a := c.p)).comp
        ((hf _ Prod.snd measurable_snd).prodMk (ht.snd.comp measurable_fst))).prodMk
        measurable_const)).prodMk measurable_const)

private theorem panel_gate_measurable (c : ShortPanel h a) (R : ShortRoute h)
    {t : Z → JointTimes h} (ht : Measurable t) :
    MeasurableSet {z : Z × Times |
      avoidsObserved (Finset.range a) (List.ofFn (t z.1).1 ++ [(t z.1).2]) (c.tree R (t z.1) z.2)} := by
  let q (i : ℕ) (z : Z × Times) :=
    (c.tree R (t z.1) z.2).sharedLevel (mark i false) (mark i true)
  have hq (i : ℕ) : Measurable (q i) := by
    have he : q i = fun z : Z × Times =>
        c.clock (t z.1) z.2 (R.tree.sharedLevel (mark i false) (mark i true)) :=
      funext fun z => retime_sharedLevel _ (clock_one c (t z.1) z.2) _ _ _
    rw [he]
    exact (measurable_pi_apply _).comp (panel_clock_measurable c ht)
  have he : {z : Z × Times |
      avoidsObserved (Finset.range a) (List.ofFn (t z.1).1 ++ [(t z.1).2]) (c.tree R (t z.1) z.2)} =
      ⋂ i ∈ Finset.range a, ({z | q i z ≠ (t z.1).2} ∩ ⋂ j : Fin h, {z | (t z.1).1 j ≠ q i z}) := by
    ext z
    simp only [avoidsObserved, List.mem_append, List.mem_ofFn, List.mem_singleton, not_or,
      not_exists, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff, q]
    exact forall_congr' fun i => forall_congr' fun _ => and_comm
  rw [he]
  exact Finset.measurableSet_biInter _ fun i _ =>
    (measurableSet_eq_fun (hq i) (ht.snd.comp measurable_fst)).compl.inter
      (MeasurableSet.iInter fun j =>
        (measurableSet_eq_fun ((measurable_pi_apply j).comp (ht.fst.comp measurable_fst)) (hq i)).compl)

private theorem panel_integrand_measurable (f : ShortFrame x) (c : ShortPanel h a) (R : ShortRoute h)
    {t : Z → JointTimes h} (ht : Measurable t) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (G : Z → JointTest h x.D.N) (hG : ∀ y, Measurable (fun z => G z y))
    (hν : ∀ p, freeMeasure x.D {p} = 0) :
    Measurable (fun z : Z × Times => panelIntegrand f c R (t z.1) φ (G z.1) z.2) := by
  let _ := freeMeasure_finite_reserve x.D
  let W := CompactWeights.ofFree x.D.s (freeMeasure x.D)
  let L := pair (none,false) (none,true) (O := JointName h)
  let J := fun z => endpointCubicTest x.D f.ht.1 f.Q φ (G z) L (Finset.range a)
  have hJ : TreeTestMeasurable J :=
    endpointCubicTest_measurable x.D f.ht.1 f.Q φ hφ G hG L (fun y => (pair_abs _ _ y).le) _
  have hW := ofFree_continuous x.D.s hν
  have hM := (R.panel_family_measurable (w := W) hW.1.measurable hW.2.measurable J hJ).comp
    (measurable_fst.prodMk (panel_clock_measurable c ht))
  have h : Measurable (fun z : Z × Times =>
      if avoidsObserved (Finset.range a) (List.ofFn (t z.1).1 ++ [(t z.1).2]) (c.tree R (t z.1) z.2)
      then R.panel W (J z.1) (c.clock (t z.1) z.2) else 0) :=
    hM.ite (panel_gate_measurable c R ht) measurable_const
  simpa only [panelIntegrand, ShortPanel.coeff, ShortPanel.tree, Route.panel, W, J, L,
    endpointCubicTest, Function.comp_apply, mul_assoc] using h

private theorem panel_integrand_regular (f : ShortFrame x) (c : ShortPanel h a) (R : ShortRoute h)
    (t : JointTimes h) {φ : ℝ → ℝ} (hφ : Measurable φ) (hφB : ∀ y, |y| ≤ 2 → |φ y| ≤ 2)
    (G : JointTest h x.D.N) (hν : ∀ p, freeMeasure x.D {p} = 0) {K : ℝ}
    (hK : 0 ≤ K) (hcoeff : ∀ σ, |c.coeff f R t σ| ≤ K) :
    Regular (panelIntegrand f c R t φ G) := by
  have hm := (panel_integrand_measurable f c R
    (t := fun _ : Unit => t) measurable_const hφ (fun _ => G) (fun _ => measurable_const) hν).comp
    ((measurable_const : Measurable (fun _ : Times => ())).prodMk measurable_id)
  obtain ⟨C, hC, hG⟩ := finite_bound G
  refine ⟨hm, K * (C * 2^a), by positivity, fun σ => ?_⟩
  rw [Real.norm_eq_abs]
  unfold panelIntegrand
  split
  · rw [abs_mul, ← Real.norm_eq_abs (endpointProductMoment ..)]
    exact mul_le_mul (hcoeff σ) (by
      simpa only [Finset.card_range] using
        endpointProductMoment_bound x.D f.ht.1 φ zero_le_two hC hφB G hG (Finset.range a) (c.tree R t σ))
      (norm_nonneg _) hK
  · rw [abs_zero]
    positivity

private def panelError (f : ShortFrame x) (c : ShortPanel h a) (t : JointTimes h)
    (G : JointTest h x.D.N) (R : ShortRoute h) : ℝ :=
  integrateSlots (freeMeasure x.D) (panelIntegrand f c R t id G) R.freeSlots id -
    integrateSlots (freeMeasure x.D)
      (panelIntegrand f c R t (SKUpper.clip x.newClip) (fun y => SKUpper.clip x.oldClip (G y)))
      R.freeSlots id

private theorem panel_error_measurable (f : ShortFrame x) (c : ShortPanel h a) (R : ShortRoute h)
    {t : Z → JointTimes h} (ht : Measurable t)
    (G : Z → JointTest h x.D.N) (hG : ∀ y, Measurable (fun z => G z y))
    (hν : ∀ p, freeMeasure x.D {p} = 0) :
    Measurable (fun z => panelError f c (t z) (G z) R) := by
  let _ := freeMeasure_finite_reserve x.D
  have hF := panel_integrand_measurable f c R ht measurable_id G hG hν
  have hG' := panel_integrand_measurable f c R ht (clip_measurable x.newClip)
    (fun z y => SKUpper.clip x.oldClip (G z y)) (fun y => (clip_measurable _).comp (hG y)) hν
  have hm : Measurable (fun z : Z => (z, (id : Times))) := measurable_id.prodMk measurable_const
  exact ((measurable_integrateSlots_family (freeMeasure x.D) R.freeSlots _ hF).comp hm).sub
    ((measurable_integrateSlots_family (freeMeasure x.D) R.freeSlots _ hG').comp hm)

private theorem panel_integrand_error (f : ShortFrame x) (c : ShortPanel h a) (ha : a ≤ 4)
    {R : ShortRoute h} (hR : R ∈ c.rs) {t : JointTimes h} (ht : t ∈ jointDomain x.D h (· ≤ ·))
    (G : JointTest h x.D.N) (σ : Times) {C K : ℝ} (hC : 1 ≤ C) (hK : 0 ≤ K)
    (hcoeff : |c.coeff f R t σ| ≤ K)
    (hOld : jointExpect x.D f.ht.1 (jointTree t) (fun y => |G y|^4000) ≤ C)
    (hTail : ∀ q ∈ R.freeSlots, (replicaLaw x.D (σ q)).real
      {ω | x.newClip < |centeredOverlap x.D (σ q) ω|} ≤ x.r^20) :
    |panelIntegrand f c R t id G σ -
      panelIntegrand f c R t (SKUpper.clip x.newClip) (fun y => SKUpper.clip x.oldClip (G y)) σ| ≤
      K * (160 * C * x.r^8) := by
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hb : 0 ≤ x.newClip := Real.rpow_nonneg hr.le _
  have hB : 0 ≤ x.oldClip := Real.rpow_nonneg hr.le _
  have hScales := screen_scales hr (radius_le x.D.positiveSize)
  let T := c.tree R t σ
  by_cases hg : avoidsObserved (Finset.range a) (List.ofFn t.1 ++ [t.2]) T
  · simp only [panelIntegrand, T, ite_eq_left hg, ← mul_sub, abs_mul]
    by_cases hL : c.legal R t σ
    · have ho := panel_ordered c hR ht σ hL
      have hl : T.labels = (active (O := JointName h) (Finset.range a)).val :=
        (retime_labels _ _).trans (c.valid.route_labels hR)
      have hMoment : jointExpect x.D f.ht.1 T (fun y => |G y|^4000) ≤ C :=
        (panel_old_marginal f.ht.1 c hR t σ (Sites.forward 0 T ho) _).trans_le hOld
      have hT (i : ℕ) (hi : i ∈ Finset.range a) (hs : ¬T.shareLeaf (mark i false) (mark i true)) :
          let q := T.sharedLevel (mark i false) (mark i true)
          (replicaLaw x.D q).real {ω | x.newClip < |centeredOverlap x.D q ω|} ≤ x.r^20 := by
        obtain ⟨hq, he⟩ := shared_is_free c hR t σ hg hi hs
        dsimp only
        rw [show T.sharedLevel (mark i false) (mark i true) = _ from he]
        exact hTail _ hq
      have hm := screened_moment_bound f.ht.1 3999 T ho ((Finset.card_range a).trans_le ha)
        hl G hb hB hr.le hC hScales.1 hScales.2 hMoment hT
      exact mul_le_mul hcoeff hm (abs_nonneg _) hK
    · have hzero : c.coeff f R t σ = 0 := by
        unfold ShortPanel.coeff
        have hL' : ¬R.allowed (c.clock t σ) := hL
        rw [Route.factor_eq, ite_eq_right hL', zero_mul]
      rw [hzero, abs_zero, zero_mul]
      positivity
  · simp only [panelIntegrand, T, ite_eq_right hg, sub_self, abs_zero]
    positivity

private theorem panel_error_bound (f : ShortFrame x) (c : ShortPanel h a) (ha : a ≤ 4)
    {R : ShortRoute h} (hR : R ∈ c.rs) {t : JointTimes h} (ht : t ∈ jointDomain x.D h (· ≤ ·))
    (G : JointTest h x.D.N) {C K : ℝ} (hC : 1 ≤ C) (hK : 0 ≤ K)
    (hcoeff : ∀ σ, |c.coeff f R t σ| ≤ K)
    (hOld : jointExpect x.D f.ht.1 (jointTree t) (fun y => |G y|^4000) ≤ C)
    (hTail : ∀ᵐ q ∂freeMeasure x.D, (replicaLaw x.D q).real
      {ω | x.newClip < |centeredOverlap x.D q ω|} ≤ x.r^20)
    (hν : ∀ q, freeMeasure x.D {q} = 0) :
    |panelError f c t G R| ≤ K * (160 * C * x.r^8) := by
  let _ := freeMeasure_finite_reserve x.D
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hb : 0 ≤ x.newClip := Real.rpow_nonneg hr.le _
  have hF := panel_integrand_regular f c R t measurable_id (fun _ h => h) G hν hK hcoeff
  have hG := panel_integrand_regular f c R t (clip_measurable x.newClip)
    (fun _ h => (clip_abs_le_input hb).trans h) (fun y => SKUpper.clip x.oldClip (G y)) hν hK hcoeff
  unfold panelError
  rw [← integrateSlots_sub _ _ _ _ hF hG]
  apply slots_abs_bound (Moving.subprob (D := x.D) le_rfl) _ _ _ (by positivity)
  have h := SlotsAE.forall_list R.freeSlots R.freeSlots id _ (fun q hq =>
    slot_event hTail R.freeSlots id q hq)
  exact h.mono _ _ fun σ hgood => panel_integrand_error f c ha hR ht G σ hC hK (hcoeff σ) hOld hgood

end Panels

private theorem list_sum_sub {I : Type} (l : List I) (F G : I → ℝ) :
    (l.map F).sum - (l.map G).sum = (l.map fun i => F i - G i).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    ring

private theorem fresh_difference {s : ShortScope} {n h a : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (c : ShortPanel h a) {t : JointTimes h} (ht : t ∈ jointDomain x.D h (· ≤ ·))
    (G : JointTest h x.D.N) (hν : ∀ p, freeMeasure x.D {p} = 0) :
    shortFreshTerm x.D f.ht.1 f.Q t G a -
      shortClippedFresh x.D f.ht.1 f.Q t (fun y => SKUpper.clip x.oldClip (G y)) a x.newClip =
      ((f.Q.alpha/2)^a / (a.factorial : ℝ)) * (c.rs.map (panelError f c t G)).sum := by
  let kap := (f.Q.alpha/2)^a / (a.factorial : ℝ)
  have hRaw : shortFreshTerm x.D f.ht.1 f.Q t G a = kap *
      (c.rs.map (fun R => integrateSlots (freeMeasure x.D)
        (panelIntegrand f c R t id G) R.freeSlots id)).sum := by
    unfold shortFreshTerm
    dsimp only
    apply congrArg (kap * ·)
    refine Eq.trans ?_ (panel_expand f c ht id measurable_id (fun _ hg => hg) G hν)
    congr 1
    funext U
    apply ite_cond_congr
    rfl
  have hb : 0 ≤ x.newClip := Real.rpow_nonneg (radius_pos x.D.positiveSize).le _
  have hClip : shortClippedFresh x.D f.ht.1 f.Q t (fun y => SKUpper.clip x.oldClip (G y)) a x.newClip =
      kap * (c.rs.map (fun R => integrateSlots (freeMeasure x.D)
        (panelIntegrand f c R t (SKUpper.clip x.newClip) (fun y => SKUpper.clip x.oldClip (G y)))
        R.freeSlots id)).sum := by
    unfold shortClippedFresh
    dsimp only
    apply congrArg (kap * ·)
    refine Eq.trans ?_ (panel_expand f c ht (SKUpper.clip x.newClip) (clip_measurable x.newClip)
      (fun _ hg => (clip_abs_le_input hb).trans hg) (fun y => SKUpper.clip x.oldClip (G y)) hν)
    congr 1
    funext U
    apply ite_cond_congr
    rfl
  rw [hRaw, hClip, ← mul_sub, list_sum_sub]
  rfl

private theorem measurable_sum {Z I : Type} [MeasurableSpace Z] (l : List I) (F : I → Z → ℝ)
    (hF : ∀ i ∈ l, Measurable (F i)) :
    Measurable (fun z => (l.map (fun i => F i z)).sum) := by
  induction l with
  | nil => exact measurable_const
  | cons i l ih =>
    exact (hF i (List.mem_cons_self ..)).add (ih fun j hj => hF j (List.mem_cons_of_mem _ hj))

private theorem list_abs_bound {I : Type} (l : List I) (F : I → ℝ) {C : ℝ}
    (hF : ∀ i ∈ l, |F i| ≤ C) : |(l.map F).sum| ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine (abs_add_le _ _).trans
      ((add_le_add (hF i (List.mem_cons_self ..)) (ih fun j hj => hF j (List.mem_cons_of_mem _ hj))).trans_eq ?_)
    ring

private theorem taylor_coeff_bound {s : ShortScope} {n a : ℕ} {x : ShortCase s n}
    (f : ShortFrame x) (ha : a ≤ 4) :
    |(f.Q.alpha/2)^a / (a.factorial : ℝ)| ≤ s.β^8 := by
  have hβ : 1 < s.β := s.beta
  have hβQ : f.Q.beta = s.β := x.time.2.1
  have hα : f.Q.alpha ≤ s.β^2 := hβQ ▸ Heat.Sites.alpha_le f.Q
  have hhalf0 : 0 ≤ f.Q.alpha/2 := by positivity [Heat.CompactRow.alpha_pos f.Q]
  have hhalfβ : f.Q.alpha/2 ≤ s.β^2 := by linarith
  have hfac : (1:ℝ) ≤ (a.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos a
  rw [abs_of_nonneg (div_nonneg (pow_nonneg hhalf0 _) (Nat.cast_nonneg _))]
  calc
    _ ≤ (f.Q.alpha/2)^a := div_le_self (pow_nonneg hhalf0 _) hfac
    _ ≤ (s.β^2)^a := pow_le_pow_left₀ hhalf0 hhalfβ _
    _ ≤ (s.β^2)^4 := pow_le_pow_right₀ (one_le_pow₀ hβ.le) ha
    _ = s.β^8 := by ring

private theorem screen_price (m h K j k C : ℕ) (hh : h ≤ m+2) (hk : 18*K+j+C ≤ k)
    {B : ℝ} (hB : B ≤ (2:ℝ)^C) :
    B * ((2:ℝ)^(K*(h+1)^2))^2 * Sides.price m j ≤ Sides.price m k := by
  let E := (m+1)^2
  have hE : 1 ≤ E := by dsimp [E]; exact Nat.one_le_pow 2 (m+1) (by omega)
  have hs : (h+1)^2 ≤ 9*E :=
    (Nat.pow_le_pow_left (by omega : h+1 ≤ 3*(m+1)) 2).trans_eq (by dsimp [E]; ring)
  have h₁ : C ≤ C*E := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C hE
  have h₂ := Nat.mul_le_mul_left K hs
  calc
    _ ≤ (2:ℝ)^C * ((2:ℝ)^(K*(h+1)^2))^2 * Sides.price m j := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity))
        (Sides.price_pos _ _).le
    _ = (2:ℝ)^(C + K*(h+1)^2*2 + j*E) := by
      simp only [Sides.price, E, pow_add, pow_mul]
    _ ≤ Sides.price m k := by
      unfold Sides.price
      apply pow_le_pow_right₀ (by norm_num)
      calc
        C + K*(h+1)^2*2 + j*E ≤ C*E + K*(9*E)*2 + j*E := by omega
        _ = (18*K+j+C)*E := by ring
        _ ≤ k*E := Nat.mul_le_mul_right E hk

private theorem run_measure_mass {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (hu : u.Valid) :
    u.χ.real univ ≤ 1 := by
  obtain ⟨_, hc⟩ := hu.caps
  have h₀ : x.η₀ ≤ freeMeasure x.D := x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self
  have h := Moving.subprob (D := x.D) (hu.growth.markDom.trans (hc.sub.trans h₀))
  simpa only [measureReal_def, Measure.map_apply hu.growth.markMeas MeasurableSet.univ,
    preimage_univ] using h

private theorem screen_cost {s : ShortScope} {n : ℕ} {x : ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z) (hu : u.Valid)
    (f : ShortFrame x) (w : Word) {j k K Cβ : ℕ} (hk : 18*K+j+Cβ ≤ k)
    (hβ : 160*s.β^8 ≤ (2:ℝ)^Cβ) (hLocal : u.Local f w j) (hTails : u.HighTail f w j)
    {a : ℕ} (ha : a ≤ 4) (c : ShortPanel (u.len w) a)
    (hcount : c.rs.length ≤ 2^(K*(u.len w+1)^2))
    (hcoeff : ∀ R ∈ c.rs, ∀ t σ, |c.coeff f R t σ| ≤ (2:ℝ)^(K*(u.len w+1)^2))
    (b : Bool) :
    u.Cost (fun z => u.fresh f w b z a - u.boundedFresh f w a b z)
      (Sides.price w.length k * x.r^8) := by
  let _ : IsFiniteMeasure u.χ := hu.listFinite
  let P : ℝ := (2:ℝ)^(K*(u.len w+1)^2)
  let C := Sides.price w.length j
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hC : 1 ≤ C := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hl : u.len w ≤ w.length+2 := by
    unfold ShortRun.len ShortRun.seed
    split <;> omega
  have hprice := screen_price w.length (u.len w) K j k Cβ hl hk hβ
  have hν := free_atomless x.geometry.2.1 x.geometry.2.2.1
  obtain ⟨hMarks, hStage, _, hCenter, _, _⟩ := hLocal
  obtain ⟨_, _, hPast, _, _⟩ := hMarks
  obtain ⟨hUpper, _, hDom⟩ := hStage
  have ht : Measurable (u.upper w b) := (measurable_pi_iff.mpr hPast).prodMk (hUpper b).1
  let G : Z → JointTest (u.len w) x.D.N := fun z y => (hCenter y).mk _ z
  have hG (y) : Measurable (fun z => G z y) := (hCenter y).stronglyMeasurable_mk.measurable
  have hGae : ∀ᵐ z ∂u.χ, G z = u.centered f w z := by
    have h : ∀ᵐ z ∂u.χ, ∀ y, u.centered f w z y = G z y :=
      ae_all_iff.mpr fun y => (hCenter y).ae_eq_mk
    exact h.mono fun z hz => (funext hz).symm
  let kap := (f.Q.alpha/2)^a / (a.factorial : ℝ)
  let F (z : Z) := kap * (c.rs.map (panelError f c (u.upper w b z) (G z))).sum
  have hM : Measurable F := measurable_const.mul
    (measurable_sum c.rs _ (fun R _ => panel_error_measurable f c R ht G hG hν))
  let F₀ (z : Z) := u.fresh f w b z a - u.boundedFresh f w a b z
  let Bnd := Sides.price w.length k * x.r^8
  have hBnd : 0 ≤ Bnd := mul_nonneg (Sides.price_pos _ _).le (by positivity)
  have hRcount : (c.rs.length:ℝ) ≤ P := by
    dsimp only [P]
    exact_mod_cast hcount
  have hAE : ∀ᵐ z ∂u.χ, F₀ z = F z ∧ |F z| ≤ Bnd := by
    filter_upwards [hDom, hGae, hTails.1 b] with z hz hg hOld
    obtain ⟨_, _, _, _, _, _, _, hz⟩ := hz
    have hd := hz b
    have hEq : F₀ z = F z := by
      have hs : u.screened f w z = (fun y => SKUpper.clip x.oldClip (G z y)) := by
        rw [hg]
        rfl
      change shortFreshTerm x.D f.ht.1 f.Q (u.upper w b z) (u.centered f w z) a -
        shortClippedFresh x.D f.ht.1 f.Q (u.upper w b z) (u.screened f w z) a x.newClip = F z
      rw [← hg, hs]
      exact fresh_difference f c hd (G z) hν
    refine ⟨hEq, ?_⟩
    have hR (R) (hR : R ∈ c.rs) :
        |panelError f c (u.upper w b z) (G z) R| ≤ P * (160 * C * x.r^8) := by
      rw [hg]
      exact panel_error_bound f c ha hR hd _ hC hP (hcoeff R hR _) hOld hTails.2 hν
    dsimp only [F]
    rw [abs_mul]
    calc
      _ ≤ s.β^8 * ((c.rs.length : ℝ) * (P * (160 * C * x.r^8))) :=
        mul_le_mul (taylor_coeff_bound f ha) (list_abs_bound c.rs _ hR) (abs_nonneg _) (by positivity)
      _ ≤ s.β^8 * (P * (P * (160 * C * x.r^8))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRcount
          (by positivity)) (by positivity)
      _ = ((160 * s.β^8) * P^2 * C) * x.r^8 := by ring
      _ ≤ Bnd := mul_le_mul_of_nonneg_right hprice (by positivity)
  have hEq : F₀ =ᵐ[u.χ] F := hAE.mono fun _ hz => hz.1
  refine ⟨(Integrable.of_bound hM.aestronglyMeasurable Bnd
    (hAE.mono fun _ hz => by simpa only [Real.norm_eq_abs] using hz.2)).congr hEq.symm, ?_⟩
  change (∫ z, |F₀ z| ∂u.χ) ≤ Bnd
  calc
    _ = ∫ z, |F z| ∂u.χ := integral_congr_ae (hEq.mono fun _ hz => congrArg abs hz)
    _ ≤ ∫ _z, Bnd ∂u.χ := integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (integrable_const Bnd) (hAE.mono fun _ hz => hz.2)
    _ ≤ Bnd := by
      rw [integral_const, smul_eq_mul]
      exact mul_le_of_le_one_left hBnd (run_measure_mass u hu)

public theorem ShortScreen : SKSharp.ShortScreenStatement := by
  intro hCount hExist _hLabels
  obtain ⟨K, hK⟩ := hCount
  intro Z _ s j
  let Cβ := Nat.ceil (160*s.β^8)
  have hβ : 160*s.β^8 ≤ (2:ℝ)^Cβ :=
    (Nat.le_ceil _).trans (BudgetScale.nat_le_two_pow Cβ)
  filter_upwards [Filter.eventually_ge_atTop (18*K+j+Cβ)] with k hk
  exact Filter.Eventually.of_forall fun n => by
    intro x _ u hu f w _ h
    obtain ⟨hLocal, hTails⟩ := h
    intro a ha b
    have ha' := Finset.mem_Icc.mp ha
    have ha24 : a ∈ Finset.Icc 2 4 := Finset.mem_Icc.mpr ⟨by omega, ha'.2⟩
    let c := Classical.choice (hExist (u.len w) a ha24)
    exact screen_cost u hu f w hk hβ hLocal hTails ha'.2 c
      (hK c ha24).1 ((hK c ha24).2 f) b

end
end SKSharp.Short.Proofs
