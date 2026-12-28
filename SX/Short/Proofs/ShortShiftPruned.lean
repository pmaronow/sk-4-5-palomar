module
public import SX.Short.Statements.ShiftArms
import HeatCombPrefix
import PlacementMultiplicity
import UQExteriorCovariance

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Heat Heat.CompactShape Heat.CompactTree Heat.Spine Heat.Placement Heat.Sites
open Heat.MarkedNames Heat.Cubic Thermal Scalar Cavity UpperFlank History SKSharp.Path
open scoped Classical InnerProductSpace

noncomputable section

set_option maxHeartbeats 600000

mutual
  private theorem weakStep {X : Type} (γ : Times) (x : X) (u q : Level) (T : CompactTree X)
      {e : Step (CompactTree X)} (he : e ∈ steps x u q T)
      (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.Ordered (γ q) (e.result.retimeClocks γ) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · have hu : γ q < γ u := hE.1
        exact ⟨hu.le, trivial, trivial, trivial⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with ⟨e, he, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, weakForest γ x u p P he hT.2 hE⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have hu : γ q < γ u ∧ γ u < γ p := hE
        exact ⟨hu.1.le, ⟨hu.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem weakForest {X : Type} (γ : Times) (x : X) (u q : Level) (P : CompactForest X)
      {e : Step (CompactForest X)} (he : e ∈ forestSteps x u q P)
      (hP : Deletion.OrderedForest (γ q) (P.retimeClocks γ)) (hE : e.draw.Allows γ) :
      Deletion.OrderedForest (γ q) (e.result.retimeClocks γ) := by
    cases P with
    | nil => simp [forestSteps] at he
    | cons T P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at he
      rcases he with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨weakStep γ x u q T he hP.1 hE, hP.2⟩
      · exact ⟨hP.1, weakForest γ x u q P he hP.2 hE⟩
  termination_by structural P
end

private theorem weakRoute {X : Type} (γ : Times) {q : Level} {L : List (X × Level)}
    {T : CompactTree X} {R : Route X} (hR : R ∈ routes q L T)
    (hT : Deletion.Ordered (γ q) (T.retimeClocks γ)) (hA : R.allowed γ) :
    Deletion.Ordered (γ q) (R.tree.retimeClocks γ) := by
  induction L generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hR
    subst R
    exact hT
  | cons z L ih =>
    obtain ⟨x,v⟩ := z
    rw [routes] at hR
    obtain ⟨e,he,hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨S,hS,rfl⟩ := List.mem_map.mp hR
    exact ih (R := S) hS (weakStep γ x v q T he hT (hA _ List.mem_cons_self))
      (fun d hd => hA d (List.mem_cons_of_mem _ hd))

private theorem jointPastLevels {h : ℕ} (v : Fin h → Level) :
    (jointPast v).map Prod.fst = List.ofFn v := by
  rw [jointPast, List.map_ofFn]
  rfl

private theorem retimeComb {X : Type} (g : Times) (B : Observations X) :
    (comb B).retimeClocks g = comb (B.map fun z => (g z.1, z.2)) := by
  induction B with
  | nil => rfl
  | cons z B ih =>
    obtain ⟨q,a,b⟩ := z
    simp only [comb, Spine.retimeClocks, CompactForest.retimeClocks, retimeTwig, ih, List.map_cons]

private theorem combOrdered {X : Type} (x y : X) (p : Level) (B : Observations X) (q : Level)
    (h : List.Pairwise (· ≤ ·) (q :: (B.map Prod.fst ++ [p]))) :
    Deletion.Ordered q (combTree x y p B) := by
  induction B generalizing q with
  | nil => simpa [comb_empty, Scalar.scalarPairTree, twig, Deletion.Ordered, Deletion.OrderedForest] using h
  | cons z B ih =>
    obtain ⟨r,a,b⟩ := z
    rw [comb_cons]
    exact ⟨(List.pairwise_cons.mp h).1 r (by simp), trivial, trivial,
      ih r (List.pairwise_cons.mp h).2, trivial⟩

private theorem foldClockFixed {h : ℕ} (v t : Fin h → Level)
    (L : List (Fin h)) (σ : Times) (q : Level) (hq : ∀ i ∈ L, v i ≠ q) :
    (L.foldl (fun τ i => Function.update τ (v i) (t i)) σ) q = σ q := by
  induction L generalizing σ with
  | nil => rfl
  | cons i L ih =>
    rw [List.foldl_cons, ih _ (fun j hj => hq j (List.mem_cons_of_mem _ hj)),
      Function.update_of_ne (hq _ List.mem_cons_self).symm]

private theorem foldClockRead {h : ℕ} (v t : Fin h → Level)
    (hv : Function.Injective v) (L : List (Fin h)) (σ : Times) (i : Fin h) (hi : i ∈ L) :
    (L.foldl (fun τ j => Function.update τ (v j) (t j)) σ) (v i) = t i := by
  induction L generalizing σ with
  | nil => simp at hi
  | cons j L ih =>
    rw [List.foldl_cons]
    by_cases hi' : i ∈ L
    · exact ih _ hi'
    · obtain rfl := (List.mem_cons.mp hi).resolve_right hi'
      rw [foldClockFixed v t L _ _ (fun j hj he => by
        have hji : j = i := hv he
        exact hi' (hji ▸ hj)), Function.update_self]

private theorem panelFork {h a : ℕ} (c : ShortPanel h a) (q : Level) :
    q ∈ (jointTree (c.v,c.p)).forkNodes ↔ (∃ i, c.v i = q) ∨ q = c.p := by
  unfold jointTree
  rw [comb_forks, jointPastLevels, List.mem_ofFn]

private theorem panelInjective {h a : ℕ} (c : ShortPanel h a) : Function.Injective c.v :=
  List.nodup_ofFn.mp ((List.nodup_append.mp (c.ordered.imp (fun h => ne_of_lt h))).1)

private theorem panelClocks {h a : ℕ} (c : ShortPanel h a) (t : JointTimes h) (σ : Times) :
    (∀ i, c.clock t σ (c.v i) = t.1 i) ∧ c.clock t σ c.p = t.2 ∧ c.clock t σ 0 = 0 := by
  have hlt (i : Fin h) : c.v i < c.p :=
    (List.pairwise_append.mp c.ordered).2.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩) _ (by simp)
  have hvi (i : Fin h) : c.v i ∈ Ioo (0 : Level) 1 :=
    c.interior _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hp : c.p ∈ Ioo (0 : Level) 1 := c.interior _ (by simp)
  refine ⟨fun i => ?_, ?_, ?_⟩
  · simp only [ShortPanel.clock, Function.update_of_ne (hvi i).2.ne,
      Function.update_of_ne (hvi i).1.ne', Function.update_of_ne (hlt i).ne]
    exact foldClockRead c.v t.1 (panelInjective c) _ _ _ (by simp)
  · simp only [ShortPanel.clock, Function.update_of_ne hp.2.ne,
      Function.update_of_ne hp.1.ne', Function.update_self]
  · simp only [ShortPanel.clock, Function.update_of_ne (show (0 : Level) ≠ 1 from zero_ne_one),
      Function.update_self]

private theorem freeClock {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h} (hR : R ∈ c.rs)
    (t : JointTimes h) (σ : Times) {q : Level} (hq : q ∈ R.freeSlots) :
    c.clock t σ q = σ q ∧ ∀ i, c.v i ≠ q := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((freeSlots_sub hR).subset hq)
  obtain ⟨h0,hF⟩ := c.valid.fresh.2 z hz
  have hp : z.2 ≠ c.p := fun he => hF ((panelFork c _).mpr (Or.inr he))
  have hv (i : Fin h) : c.v i ≠ z.2 := fun he => hF ((panelFork c _).mpr (Or.inl ⟨i,he⟩))
  refine ⟨?_,hv⟩
  simp only [ShortPanel.clock, Function.update_of_ne (c.valid.slots_top z hz),
    Function.update_of_ne h0, Function.update_of_ne hp]
  exact foldClockFixed c.v t.1 _ _ _ (fun i _ => hv i)

private theorem retimePast {h : ℕ} (v t : Fin h → Level) (γ : Times)
    (hγ : ∀ i, γ (v i) = t i) :
    (comb (jointPast v)).retimeClocks γ = comb (jointPast t) := by
  rw [retimeComb, jointPast, List.map_ofFn, jointPast]
  apply congrArg comb
  apply congrArg List.ofFn
  funext i
  simp [hγ i]

private theorem panelOrdered {D : Trial} {h a : ℕ} (c : ShortPanel h a) {R : ShortRoute h}
    (hR : R ∈ c.rs) {t : JointTimes h} (ht : t ∈ jointDomain D h (· ≤ ·)) {σ : Times}
    (hL : c.legal R t σ) : Deletion.Ordered 0 (c.tree R t σ) := by
  obtain ⟨hv,hp,h0⟩ := panelClocks c t σ
  have hb : Deletion.Ordered (c.clock t σ 0)
      ((jointTree (c.v,c.p)).retimeClocks (c.clock t σ)) := by
    unfold jointTree combTree
    rw [Spine.pairChart, Spine.retime_plug, retimePast c.v t.1 _ hv, h0]
    change Deletion.Ordered 0 ((comb (jointPast t.1)).plug
      ((scalarPairTree (Sum.inl (none,false)) (Sum.inl (none,true)) c.p).retimeClocks (c.clock t σ)))
    rw [show (scalarPairTree (Sum.inl (none,false)) (Sum.inl (none,true)) c.p :
      CompactTree (Twig.Label h)).retimeClocks (c.clock t σ) =
        scalarPairTree (Sum.inl (none,false)) (Sum.inl (none,true)) t.2 by
      simp only [scalarPairTree, CompactTree.retimeClocks, CompactForest.retimeClocks, retimeTwig, hp]]
    change Deletion.Ordered 0 (combTree _ _ t.2 (jointPast t.1))
    apply combOrdered
    rw [jointPastLevels]
    exact List.pairwise_cons.mpr ⟨fun _ _ => bot_le, ht.1⟩
  have h := weakRoute (c.clock t σ) hR hb hL
  rwa [h0] at h

private theorem sideMem {X : Type} (q : Level) (L R : CompactForest X) (S : Spine X) (x : X) :
    x ∈ (Spine.fork q L S R).labels ↔ (x ∈ forestLabels L ∨ x ∈ forestLabels R) ∨ x ∈ S.labels := by
  simp only [Spine.labels, Multiset.mem_add]
  tauto

private theorem departureFork {X : Type} (S : Spine X) (T : CompactTree X)
    (a : Level) (x : X) (hx : x ∈ S.labels) : exteriorDeparture a S x ∈ (S.plug T).forkNodes := by
  induction S generalizing a with
  | hole => simp [Spine.labels] at hx
  | fork q L S R ih =>
    rw [sideMem] at hx
    rw [exteriorDeparture]
    change (if _ then q else _) ∈ insert q (forestForkNodes (L.append (.cons (S.plug T) R)))
    split_ifs with h
    · exact Finset.mem_insert_self _ _
    · rw [CompactForest.forkNodes_append, forestForkNodes]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_union_left _ (ih q (hx.resolve_left h))))

private theorem departureAvoids {X : Type} (S : Spine X) (J : Set Level) (a : Level)
    (x : X) (hx : x ∈ S.labels) (hS : S.avoidsWindow J) : exteriorDeparture a S x ∉ J := by
  induction S generalizing a with
  | hole => simp [Spine.labels] at hx
  | fork q L S R ih =>
    rw [sideMem] at hx
    rw [exteriorDeparture]
    split_ifs with h
    · exact hS.1
    · exact ih q (hx.resolve_left h) hS.2.2.1

private theorem keptForestMem {X : Type} (keep : X → Prop) (L : CompactForest X) (x : X) :
    x ∈ forestLabels (L.trimKeep keep) ↔ x ∈ forestLabels L ∧ keep x := by
  rw [CompactForest.trimKeep_labels, Multiset.mem_filter]

private theorem departureTrim {X : Type} (keep : X → Prop) (S : Spine X) (a b : Level)
    (x : X) (hx : x ∈ S.labels) (hk : keep x) :
    exteriorDeparture b (S.trimSide keep) x = exteriorDeparture a S x := by
  induction S generalizing a b with
  | hole => simp [Spine.labels] at hx
  | fork q L S R ih =>
    rw [sideMem] at hx
    have hm (P : CompactForest X) : x ∈ forestLabels (P.trimKeep keep) ↔ x ∈ forestLabels P := by
      rw [keptForestMem, and_iff_left hk]
    by_cases he : x ∈ forestLabels L ∨ x ∈ forestLabels R
    · have he' := (or_congr (hm L) (hm R)).mpr he
      have hn : ¬(L.trimKeep keep = .nil ∧ R.trimKeep keep = .nil) := by
        intro h
        simp [h.1,h.2,forestLabels] at he'
      simp only [Spine.trimSide, ite_eq_right hn, exteriorDeparture, ite_eq_left he, ite_eq_left he']
    · have ht := hx.resolve_left he
      have hn := fun h => he ((or_congr (hm L) (hm R)).mp h)
      simp only [Spine.trimSide, exteriorDeparture, ite_eq_right he]
      split_ifs with h
      · exact ih q b ht
      · rw [exteriorDeparture, ite_eq_right hn]
        exact ih q q ht

private theorem departureBase {X : Type} (S : Spine X) (a b : Level) (x : X) (hx : x ∈ S.labels) :
    exteriorDeparture a S x = exteriorDeparture b S x := by
  cases S with
  | hole => simp [Spine.labels] at hx
  | fork => rfl

private theorem tailNodup {X : Type} {q : Level} {L R : CompactForest X} {S : Spine X}
    (hn : (Spine.fork q L S R).labels.Nodup) : S.labels.Nodup ∧
    ∀ x ∈ S.labels, ¬(x ∈ forestLabels L ∨ x ∈ forestLabels R) := by
  simp only [Spine.labels, Multiset.nodup_add] at hn
  refine ⟨hn.1.2.1, fun x hx he => ?_⟩
  rcases he with hl | hr
  · exact Multiset.disjoint_left.mp hn.1.2.2 hl hx
  · exact Multiset.disjoint_left.mp hn.2.2 (Multiset.mem_add.mpr (Or.inr hx)) hr

private theorem trimCut {X : Type} (keep : X → Prop) (S : Spine X) (a b : Level) (hab : a ≤ b)
    (hn : S.labels.Nodup)
    (h : ∀ x ∈ S.labels, keep x → exteriorDeparture a S x ≤ b) : (S.trimSide keep).cut a ≤ b := by
  induction S generalizing a with
  | hole => exact hab
  | fork q L S R ih =>
    have ht (x : X) (hx : x ∈ S.labels) (hk : keep x) : exteriorDeparture q S x ≤ b := by
      simpa only [exteriorDeparture, ite_eq_right ((tailNodup hn).2 x hx)] using
        h x ((sideMem ..).mpr (Or.inr hx)) hk
    rw [Spine.trimSide]
    split_ifs with he
    · exact ih a hab (tailNodup hn).1 (fun x hx hk => (departureBase S a q x hx).le.trans (ht x hx hk))
    · have hq : q ≤ b := by
        by_contra! hq
        apply he
        constructor
        · apply CompactForest.trimKeep_eq_nil_of_none_kept
          exact fun x hx hk => (not_le_of_gt hq) (by
            simpa only [exteriorDeparture, ite_eq_left (Or.inl hx : x ∈ forestLabels L ∨ x ∈ forestLabels R)] using
              h x ((sideMem ..).mpr (Or.inl (Or.inl hx))) hk)
        · apply CompactForest.trimKeep_eq_nil_of_none_kept
          exact fun x hx hk => (not_le_of_gt hq) (by
            simpa only [exteriorDeparture, ite_eq_left (Or.inr hx : x ∈ forestLabels L ∨ x ∈ forestLabels R)] using
              h x ((sideMem ..).mpr (Or.inl (Or.inr hx))) hk)
      exact ih q hq (tailNodup hn).1 ht

private theorem trimOrdered {X : Type} (keep : X → Prop) (S : Spine X) (a : Level)
    (hS : S.ordered a) : (S.trimSide keep).ordered a := by
  induction S generalizing a with
  | hole => trivial
  | fork q L S R ih =>
    rw [Spine.trimSide]
    split_ifs
    · exact Spine.ordered_mono (ih q hS.2) hS.1
    · exact ⟨hS.1, ih q hS.2⟩

private theorem prodShuffle {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Countable A] [Countable B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : (A × B) × (A × B) => ((p.1.1,p.2.1),(p.1.2,p.2.2)))
      ((μ.prod ν).prod (μ.prod ν)) ((μ.prod μ).prod (ν.prod ν)) := by
  let f : (A × B) × (A × B) → (A × A) × (B × B) :=
    fun p => ((p.1.1,p.2.1),(p.1.2,p.2.2))
  have hf : Measurable f := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)
  refine ⟨hf, Measure.ext_of_singleton ?_⟩
  rintro ⟨⟨a,c⟩,b,d⟩
  have he : f ⁻¹' {((a,c),b,d)} = {((a,b),(c,d))} := by
    ext p
    rcases p with ⟨⟨a',b'⟩,c',d'⟩
    simp only [f, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
    tauto
  rw [Measure.map_apply hf (measurableSet_singleton _), he]
  simp only [← Set.singleton_prod_singleton, Measure.prod_prod]
  ac_rfl

private theorem prodMix {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Countable A] [Countable B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : Prop) [Decidable c] {f : B × B → B} (hf : MeasurePreserving f (ν.prod ν) ν) :
    MeasurePreserving (fun p : (A × B) × (A × B) =>
      (if c then p.1.1 else p.2.1, f (p.1.2,p.2.2))) ((μ.prod ν).prod (μ.prod ν)) (μ.prod ν) := by
  let g : A × A → A := fun p => if c then p.1 else p.2
  have hg : MeasurePreserving g (μ.prod μ) μ := by
    by_cases h : c
    · simpa only [g, ite_eq_left h] using (measurePreserving_fst (μ := μ) (ν := μ))
    · simpa only [g, ite_eq_right h] using (measurePreserving_snd (μ := μ) (ν := μ))
  exact (hg.prod hf).comp (prodShuffle μ ν)

private def mixSide {X : Type} (D : Trial) (γ : Times) (q : Level) :
    (S : Spine X) → SideOutcome D.N (S.retimeClocks γ) × SideOutcome D.N (S.retimeClocks γ) →
      SideOutcome D.N (S.retimeClocks γ)
  | .hole, v => v.1
  | .fork p _ S _, v =>
      (if p = q then v.1.1 else v.2.1, if p = q then v.1.2.1 else v.2.2.1,
        mixSide D γ q S (v.1.2.2, v.2.2.2))

private theorem mixSideLaw {X : Type} (D : Trial) (γ : Times) (q : Level) (S : Spine X)
    (ω : Sample D) :
    let μ := (S.retimeClocks γ).trialSideKernel D ω
    MeasurePreserving (mixSide D γ q S) (μ.prod μ) μ := by
  induction S with
  | hole =>
    let _ := ((Spine.hole : Spine X).retimeClocks γ).trialSideKernel_markov D
    exact measurePreserving_fst
  | fork p L S R ih =>
    let P := forestShapeOf (L.retimeClocks γ)
    let Q := forestShapeOf (R.retimeClocks γ)
    let A := trialPathForest D (γ p) P.1 P.2
    let B := trialPathForest D (γ p) Q.1 Q.2
    let J := (S.retimeClocks γ).trialSideKernel D
    let _ := forestOutcomeSingleton (S := Configuration D.N) P.1
    let _ := forestOutcomeSingleton (S := Configuration D.N) Q.1
    let _ := forestOutcomeSingleton (S := Configuration D.N) (S.retimeClocks γ).sideShape
    let _ : IsMarkovKernel A := trialPathForest_markov D _ _ _
    let _ : IsMarkovKernel B := trialPathForest_markov D _ _ _
    let _ : IsMarkovKernel J := (S.retimeClocks γ).trialSideKernel_markov D
    change MeasurePreserving _ (((A ×ₖ (B ×ₖ J)) ω).prod ((A ×ₖ (B ×ₖ J)) ω))
      ((A ×ₖ (B ×ₖ J)) ω)
    simp only [Kernel.prod_apply]
    rw [show mixSide D γ q (.fork p L S R) = fun v =>
      (if p = q then v.1.1 else v.2.1, if p = q then v.1.2.1 else v.2.2.1,
        mixSide D γ q S (v.1.2.2,v.2.2.2)) from funext fun v => by rw [mixSide]]
    exact prodMix (A ω) ((B ω).prod (J ω)) (p = q) (prodMix (B ω) (J ω) (p = q) ih)

private theorem forestShapeLabelsOf {X : Type} (L : CompactForest X) :
    forestShapeLabels (forestShapeOf L).1 = forestLabels L := by
  rw [← labels_realizeForest _ (forestShapeOf L).2, realize_forestShapeOf]

private theorem occursMix {X : Type} (D : Trial) (γ : Times) (q a : Level) (S : Spine X)
    (hn : S.labels.Nodup) (x : X) (c : Configuration D.N)
    (v : SideOutcome D.N (S.retimeClocks γ) × SideOutcome D.N (S.retimeClocks γ))
    (h : occursForest x c (S.retimeClocks γ).sideShape
      (if exteriorDeparture a S x = q then v.1 else v.2)) :
    occursForest x c (S.retimeClocks γ).sideShape (mixSide D γ q S v) := by
  induction S generalizing a with
  | hole => exact h
  | fork p L S R ih =>
    let T : Spine X := .fork p L S R
    let P := (forestShapeOf (L.retimeClocks γ)).1
    let Q := (forestShapeOf (R.retimeClocks γ)).1
    let o : SideOutcome D.N (T.retimeClocks γ) := if exteriorDeparture a T x = q then v.1 else v.2
    change occursForest x c P o.1 ∨ (occursForest x c Q o.2.1 ∨
      occursForest x c (S.retimeClocks γ).sideShape o.2.2) at h
    have hd (hx : x ∈ forestLabels L ∨ x ∈ forestLabels R) : exteriorDeparture a T x = p :=
      ite_eq_left hx
    rcases h with hl | hr | hs
    · have hm := occursForest_mem x c P o.1 hl
      rw [show forestShapeLabels P = forestLabels L by
        rw [forestShapeLabelsOf, CompactForest.retime_labels]] at hm
      have he : o.1 = (mixSide D γ q T v).1 := by
        simp only [o, hd (Or.inl hm), T, mixSide]
        split <;> rfl
      exact Or.inl (he ▸ hl)
    · have hm := occursForest_mem x c Q o.2.1 hr
      rw [show forestShapeLabels Q = forestLabels R by
        rw [forestShapeLabelsOf, CompactForest.retime_labels]] at hm
      have he : o.2.1 = (mixSide D γ q T v).2.1 := by
        simp only [o, hd (Or.inr hm), T, mixSide]
        split <;> rfl
      exact Or.inr (Or.inl (he ▸ hr))
    · have hm := occursForest_mem x c (S.retimeClocks γ).sideShape o.2.2 hs
      rw [Spine.sideShape_labels, Spine.retime_labels] at hm
      have he : o.2.2 = (if exteriorDeparture p S x = q then v.1.2.2 else v.2.2.2) := by
        simp only [o, T, exteriorDeparture, ite_eq_right ((tailNodup hn).2 x hm)]
        split <;> rfl
      exact Or.inr (Or.inr (ih p (tailNodup hn).1 (v.1.2.2,v.2.2.2) (he ▸ hs)))

private theorem readMix {X : Type} (D : Trial) (γ : Times) (q a : Level) (S : Spine X)
    (hn : S.labels.Nodup) (x : X) (hx : x ∈ S.labels)
    (v : SideOutcome D.N (S.retimeClocks γ) × SideOutcome D.N (S.retimeClocks γ)) :
    (S.retimeClocks γ).readSide (mixSide D γ q S v) x =
      (S.retimeClocks γ).readSide (if exteriorDeparture a S x = q then v.1 else v.2) x := by
  let P := (S.retimeClocks γ).sideShape
  have he : forestShapeLabels P = S.labels := by rw [Spine.sideShape_labels, Spine.retime_labels]
  have hc : (shapeLabels (.fork P)).count x ≤ 1 := by
    rw [shapeLabels, he]
    exact Multiset.nodup_iff_count_le_one.mp hn x
  obtain ⟨c,hc'⟩ := occursForest_exists x P _ (he.symm ▸ hx)
  exact (readName_of_occurs _ _ x hc (occursMix D γ q a S hn x c v hc')).trans
    (readName_of_occurs _ _ x hc hc').symm

private theorem mixReadLaw {X A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (D : Trial) (γ : Times) (q : Level) (S : Spine X) (ω : Sample D)
    (F : SideOutcome D.N (S.retimeClocks γ) → A) (G : SideOutcome D.N (S.retimeClocks γ) → B)
    (hF : ∀ v, F (mixSide D γ q S v) = F v.1) (hG : ∀ v, G (mixSide D γ q S v) = G v.2) :
    let μ := (S.retimeClocks γ).trialSideKernel D ω
    μ.map (fun v => (F v,G v)) = (μ.map F).prod (μ.map G) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) (S.retimeClocks γ).sideShape
  let _ := (S.retimeClocks γ).trialSideKernel_markov D
  let μ := (S.retimeClocks γ).trialSideKernel D ω
  have hf : Measurable F := measurable_of_finite _
  have hg : Measurable G := measurable_of_finite _
  have hm := mixSideLaw D γ q S ω
  change μ.map (fun v => (F v,G v)) = (μ.map F).prod (μ.map G)
  calc
    _ = (μ.prod μ).map (fun v => (F (mixSide D γ q S v), G (mixSide D γ q S v))) := by
      exact (congrArg (Measure.map (fun v => (F v,G v))) hm.map_eq.symm).trans
        (Measure.map_map (hf.prodMk hg) hm.measurable)
    _ = (μ.map F).prod (μ.map G) := by
      simp only [hF, hG, Measure.map_prod_map μ μ hf hg]
      rfl

private theorem trimRead {X : Type} (D : Trial) (ht : 0 < D.ρ) (S : Spine X) (hS : S.sideOrdered)
    (M : Finset X) (hM : ∀ x ∈ M, S.labels.count x = 1) (keep : X → Prop) (hK : ∀ x ∈ M, keep x)
    (F : Assignment (Configuration D.N) M → ℝ) :
    ∀ᵐ ω ∂Path.law D,
      (∫ y, F (readNames M (.fork S.sideShape) y) ∂S.trialSideKernel D ω) =
        ∫ y, F (readNames M (.fork (S.trimSide keep).sideShape) y) ∂(S.trimSide keep).trialSideKernel D ω := by
  let read (U : Spine X) (ω : Sample D) :=
    ∫ y, F (readNames M (.fork U.sideShape) y) ∂U.trialSideKernel D ω
  have hm (U : Spine X) : Measurable (read U) := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) U.sideShape
    let _ := U.trialSideKernel_markov D
    have hf : Measurable (fun y : SideOutcome D.N U => F (readNames M (.fork U.sideShape) y)) :=
      measurable_of_finite _
    exact hf.stronglyMeasurable.integral_kernel.measurable
  have he (ω : AnisotropicDisorderBrownianSample D.N × Configuration D.N) :
      read S (standardSKMarkedCompression ω) = read (S.trimSide keep) (standardSKMarkedCompression ω) := by
    unfold read
    rw [← S.trialSideKernel_completed D ht hS ω,
      ← (S.trimSide keep).trialSideKernel_completed D ht (S.trimSide_sideOrdered keep hS) ω]
    exact S.namedSide_integral_trim (trialCompleted D ht) D.profile.val hS M F hM keep hK ω.1
  have h := (ae_map_iff (μ := trialNativeLaw D ht)
    (measurable_standardSKMarkedCompression (n := D.N)).aemeasurable
    (measurableSet_eq_fun (hm S) (hm (S.trimSide keep)))).mpr (.of_forall he)
  rw [trialNativeLaw_compression D ht] at h
  exact h

private theorem trimPush {X A : Type} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    (D : Trial) (ht : 0 < D.ρ) (S : Spine X) (hS : S.sideOrdered) (hn : S.labels.Nodup)
    (M : Finset X) (hM : ∀ x ∈ M, x ∈ S.labels) (keep : X → Prop) (hk : ∀ x ∈ M, keep x)
    (F : (X → Configuration D.N) → A) (hF : ∀ f g, (∀ x ∈ M, f x = g x) → F f = F g) :
    ∀ᵐ ω ∂Path.law D,
      (S.trialSideKernel D ω).map (fun y => F (S.readSide y)) =
        ((S.trimSide keep).trialSideKernel D ω).map (fun y => F ((S.trimSide keep).readSide y)) := by
  let T := S.trimSide keep
  let _ := S.trialSideKernel_markov D
  let _ := T.trialSideKernel_markov D
  have hf (U : Spine X) : Measurable (fun y : SideOutcome D.N U => F (U.readSide y)) := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) U.sideShape
    exact measurable_of_finite _
  let G (a : Assignment (Configuration D.N) M) := F (readAssignment a)
  have hG (U : Spine X) (y : SideOutcome D.N U) : F (U.readSide y) = G (readNames M (.fork U.sideShape) y) := by
    apply hF
    intro x hx
    exact (read_mem (readNames M (.fork U.sideShape) y) hx).symm
  have h (v : A) : ∀ᵐ ω ∂Path.law D,
      ((S.trialSideKernel D ω).map (fun y => F (S.readSide y))).real {v} =
        ((T.trialSideKernel D ω).map (fun y => F (T.readSide y))).real {v} := by
    let I := ({v} : Set A).indicator (1 : A → ℝ)
    have hm : Measurable I := measurable_const.indicator (measurableSet_singleton _)
    have hi (U : Spine X) (ω : Sample D) :
        ((U.trialSideKernel D ω).map (fun y => F (U.readSide y))).real {v} =
          ∫ y, I (G (readNames M (.fork U.sideShape) y)) ∂U.trialSideKernel D ω := by
      rw [← integral_indicator_one (measurableSet_singleton v)]
      change (∫ a, I a ∂(U.trialSideKernel D ω).map (fun y => F (U.readSide y))) = _
      rw [integral_map (hf U).aemeasurable hm.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun y => congrArg I (hG U y))
    filter_upwards [trimRead D ht S hS M (fun x hx => Multiset.count_eq_one_of_mem hn (hM x hx))
      keep hk (fun a => I (G a))] with ω hω
    exact (hi S ω).trans (hω.trans (hi T ω).symm)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  let _ := (Measure.isProbabilityMeasure_map_iff (hf S).aemeasurable (μ := S.trialSideKernel D ω)).mpr inferInstance
  let _ := (Measure.isProbabilityMeasure_map_iff (hf T).aemeasurable (μ := T.trialSideKernel D ω)).mpr inferInstance
  apply Measure.ext_of_singleton
  intro v
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (hω v)

private theorem sideForkApply {X : Type} (D : Trial) (q : Level) (L R : CompactForest X)
    (S : Spine X) (ω : Sample D) :
    (.fork q L S R : Spine X).trialSideKernel D ω =
      (trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω).prod
        ((trialPathForest D q (forestShapeOf R).1 (forestShapeOf R).2 ω).prod (S.trialSideKernel D ω)) := by
  let A := trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2
  let B := trialPathForest D q (forestShapeOf R).1 (forestShapeOf R).2
  let _ : IsMarkovKernel A := trialPathForest_markov D _ _ _
  let _ : IsMarkovKernel B := trialPathForest_markov D _ _ _
  let _ := S.trialSideKernel_markov D
  change (A ×ₖ (B ×ₖ S.trialSideKernel D)) ω = _
  rw [Kernel.prod_apply, Kernel.prod_apply]

private theorem mapProdFst {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure ν] {f : A → C} (hf : Measurable f) :
    (μ.prod ν).map (fun v => f v.1) = μ.map f := by
  change (μ.prod ν).map (f ∘ Prod.fst) = _
  rw [← Measure.map_map hf measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

private theorem mapProdSnd {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : B → C} (hf : Measurable f) : (μ.prod ν).map (fun v => f v.2) = ν.map f := by
  change (μ.prod ν).map (f ∘ Prod.snd) = _
  rw [← Measure.map_map hf measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

private theorem twigPairMap {X : Type} (D : Trial) (q : Level) (a b : X) (ω : Point D) :
    let P := forestShapeOf (.cons (twig a) (.cons (twig b) .nil))
    (trialPathForest D q P.1 P.2 ω).map (fun y => (y.1,y.2.1)) =
      (Path.draw D q ω).prod (Path.draw D q ω) := by
  let A := trialTreeKernel D q (shapeOf (twig a)).1 (shapeOf (twig a)).2
  let B := trialTreeKernel D q (shapeOf (twig b)).1 (shapeOf (twig b)).2
  let _ : IsMarkovKernel A := trialTreeKernel_markov D _ _ _
  let _ : IsMarkovKernel B := trialTreeKernel_markov D _ _ _
  let E : Kernel (VectorState D.N) Unit := Kernel.const _ (Measure.dirac ())
  let v := vectorTrialObservation D q ω.1
  change ((A ×ₖ (B ×ₖ E)) v).map (fun y => (y.1,y.2.1)) = _
  rw [Kernel.prod_apply, Kernel.prod_apply]
  change ((A v).prod ((B v).prod (E v))).map (Prod.map id Prod.fst) = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id,
    Measure.map_fst_prod, measure_univ, one_smul]
  rfl

private theorem combMem {X : Type} (B : Observations X) {q : Level} {a b : X}
    (h : (q,a,b) ∈ B) : a ∈ (comb B).labels ∧ b ∈ (comb B).labels := by
  induction B with
  | nil => simp at h
  | cons z B ih =>
    obtain ⟨r,x,y⟩ := z
    rcases List.mem_cons.mp h with he | ht
    · cases he
      simp [comb, Spine.labels, forestLabels, twig, CompactTree.labels]
    · obtain ⟨ha,hb⟩ := ih ht
      simp [comb, Spine.labels, forestLabels, ha, hb]

private theorem combDeparture {X : Type} (B : Observations X) {q : Level} {a b : X}
    (hn : (comb B).labels.Nodup) (h : (q,a,b) ∈ B) (k : Level) :
    exteriorDeparture k (comb B) a = q ∧ exteriorDeparture k (comb B) b = q := by
  induction B generalizing k with
  | nil => simp at h
  | cons z B ih =>
    obtain ⟨r,x,y⟩ := z
    rcases List.mem_cons.mp h with he | ht
    · cases he
      simp [comb, exteriorDeparture, forestLabels, twig, CompactTree.labels]
    · obtain ⟨ha,hb⟩ := combMem B ht
      have ht' := tailNodup hn
      simpa only [comb, exteriorDeparture, ite_eq_right (ht'.2 a ha), ite_eq_right (ht'.2 b hb)] using
        ih ht'.1 ht r

private theorem combPairMap {X : Type} (D : Trial) (B : Observations X) {q : Level} {a b : X}
    (hn : (comb B).labels.Nodup) (h : (q,a,b) ∈ B) (ω : Sample D) :
    ((comb B).trialSideKernel D ω).map (fun y => ((comb B).readSide y a,(comb B).readSide y b)) =
      (Path.draw D q ω).prod (Path.draw D q ω) := by
  induction B with
  | nil => simp at h
  | cons z B ih =>
    obtain ⟨r,x,y⟩ := z
    let S := comb B
    let L : CompactForest X := .cons (twig x) (.cons (twig y) .nil)
    let H : Spine X := .fork r L S .nil
    let A := trialPathForest D r (forestShapeOf L).1 (forestShapeOf L).2
    let P := forestShapeOf (.nil : CompactForest X)
    let B' := trialPathForest D r P.1 P.2
    let _ := S.trialSideKernel_markov D
    let _ : IsMarkovKernel A := trialPathForest_markov D _ _ _
    let _ : IsMarkovKernel B' := trialPathForest_markov D _ _ _
    have hc (c : X) : (shapeLabels (.fork H.sideShape)).count c ≤ 1 := by
      rw [shapeLabels, Spine.sideShape_labels]
      exact Multiset.nodup_iff_count_le_one.mp hn c
    change (H.trialSideKernel D ω).map (fun v => (H.readSide v a,H.readSide v b)) = _
    rw [show H.trialSideKernel D ω = _ from sideForkApply D r L .nil S ω]
    rcases List.mem_cons.mp h with he | ht
    · obtain ⟨hr,hx,hy⟩ := by simpa only [Prod.mk.injEq] using he
      subst q a b
      have he (v : SideOutcome D.N H) : (H.readSide v x,H.readSide v y) = (v.1.1,v.1.2.1) := by
        apply Prod.ext
        · exact readName_of_occurs _ _ _ (hc x) (Or.inl (Or.inl ⟨by simp,rfl⟩))
        · exact readName_of_occurs _ _ _ (hc y) (Or.inl (Or.inr (Or.inl ⟨by simp,rfl⟩)))
      simp only [he]
      let f (o : ForestOutcome (Configuration D.N) (forestShapeOf L).1) := (o.1,o.2.1)
      have hf : Measurable f := measurable_fst.prodMk measurable_snd.fst
      exact (mapProdFst (A ω) ((B' ω).prod (S.trialSideKernel D ω)) hf).trans (twigPairMap D r x y ω)
    · obtain ⟨ha,hb⟩ := combMem B ht
      have ht' := (tailNodup hn).1
      have he (c : X) (hm : c ∈ S.labels) (v : SideOutcome D.N H) : H.readSide v c = S.readSide v.2.2 c := by
        obtain ⟨w,hw⟩ := occursForest_exists c S.sideShape v.2.2 (S.sideShape_labels.symm ▸ hm)
        have hc' : (shapeLabels (.fork S.sideShape)).count c ≤ 1 := by
          rw [shapeLabels, Spine.sideShape_labels]
          exact Multiset.nodup_iff_count_le_one.mp ht' c
        exact (readName_of_occurs _ _ _ (hc c) (Or.inr (Or.inr hw))).trans
          (readName_of_occurs _ _ _ hc' hw).symm
      let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
      let f : SideOutcome D.N S → Configuration D.N × Configuration D.N :=
        fun v => (S.readSide v a,S.readSide v b)
      have hf : Measurable f := measurable_of_finite _
      simp only [he a ha, he b hb]
      exact (mapProdSnd (A ω) ((B' ω).prod (S.trialSideKernel D ω)) (hf.comp measurable_snd)).trans
        ((mapProdSnd (B' ω) (S.trialSideKernel D ω) hf).trans (ih ht' ht))

private abbrev oldLabel {h : ℕ} (i : Fin h) (b : Bool) : Twig.Label h := .inl (some i,b)

private def oldLabels (h : ℕ) : Finset (Twig.Label h) :=
  (Finset.univ : Finset (Fin h × Bool)).image (fun ib => oldLabel ib.1 ib.2)

private theorem oldLabelMem {h : ℕ} (i : Fin h) (b : Bool) : oldLabel i b ∈ oldLabels h :=
  Finset.mem_image.mpr ⟨(i,b),Finset.mem_univ _,rfl⟩

private theorem oldLabelCases {h : ℕ} {x : Twig.Label h} (hx : x ∈ oldLabels h) :
    ∃ i b, x = oldLabel i b := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨i,b,rfl⟩

private theorem oldSupported {D : Trial} {h : ℕ} {G : JointTest h D.N} (hG : shortTieIgnores D G)
    {v v' : JointName h → Configuration D.N} (hv : ∀ i b, v (some i,b) = v' (some i,b)) : G v = G v' := by
  apply hG
  rintro ⟨i,b⟩ ha hb
  cases i with
  | none => cases b <;> simp_all
  | some i => exact hv i b

private theorem jointPastMem {h : ℕ} (t : Fin h → Level) (i : Fin h) :
    (t i,oldLabel i false,oldLabel i true) ∈ jointPast t := List.mem_ofFn.mpr ⟨i,rfl⟩

private theorem oldPairLaw {h : ℕ} (D : Trial) (hρ : 0 < D.ρ) (S : Spine (Twig.Label h))
    (hS : S.sideOrdered) (hn : S.labels.Nodup) (hOld : ∀ i b, oldLabel i b ∈ S.labels)
    (t : Fin h → Level)
    (hTrim : S.trimSide (fun z => z ∈ emptyNames (JointName h)) = comb (jointPast t)) :
    ∀ᵐ ω ∂Path.law D, ∀ i,
      (S.trialSideKernel D ω).map (fun y => (S.readSide y (oldLabel i false), S.readSide y (oldLabel i true))) =
        (Path.draw D (t i) ω).prod (Path.draw D (t i) ω) := by
  have hn' : (comb (jointPast t)).labels.Nodup := by
    rw [← hTrim, Spine.trimSide_labels]
    exact @Multiset.Nodup.filter _ _ (fun _ => Classical.propDecidable _) _ hn
  refine ae_all_iff.mpr fun i => ?_
  have h := trimPush D hρ S hS hn (oldLabels h)
    (fun z hz => by obtain ⟨j,b,rfl⟩ := oldLabelCases hz; exact hOld j b)
    (fun z => z ∈ emptyNames (JointName h))
    (fun z hz => by obtain ⟨j,b,rfl⟩ := oldLabelCases hz; exact active_original ∅ _)
    (fun v => (v (oldLabel i false), v (oldLabel i true)))
    (fun f g he => Prod.ext (he _ (oldLabelMem i false)) (he _ (oldLabelMem i true)))
  rw [hTrim] at h
  exact h.mono fun ω hw => hw.trans (combPairMap D (jointPast t) hn' (jointPastMem t i) ω)

private def readRecord {h : ℕ} (D : Trial) (j : Twig.Label h)
    (v : Twig.Label h → Configuration D.N) : Twig.Record D h :=
  (fun ib => v (oldLabel ib.1 ib.2), fun _ => v j)

private theorem priorKernel {h : ℕ} (D : Trial) (hρ : 0 < D.ρ) (S₀ : Spine (Twig.Label h))
    (γ : Times) (v t : Fin h → Level) (hinj : Function.Injective v) (hγ : ∀ i, γ (v i) = t i)
    (hn : S₀.labels.Nodup) (hOld : ∀ i b, oldLabel i b ∈ S₀.labels)
    (hDep : ∀ i b, exteriorDeparture 0 S₀ (oldLabel i b) = v i)
    (a : Twig.Arm h) (j : Twig.Label h) (hj : j ∈ S₀.labels)
    (hjDep : exteriorDeparture 0 S₀ j = v a.slot)
    (hOrd : (S₀.retimeClocks γ).ordered 0) (hS : (S₀.retimeClocks γ).sideOrdered)
    (hPairs : ∀ᵐ ω ∂Path.law D, ∀ i, ((S₀.retimeClocks γ).trialSideKernel D ω).map
      (fun y => ((S₀.retimeClocks γ).readSide y (oldLabel i false),
        (S₀.retimeClocks γ).readSide y (oldLabel i true))) = (Path.draw D (t i) ω).prod (Path.draw D (t i) ω)) :
    ∃ K : Twig.Weight D h, Twig.PastLaw D a t K ∧ ∀ᵐ ω : Point D ∂Path.law D,
      K ω = ((S₀.retimeClocks γ).trialSideKernel D ω).map (fun y => readRecord D j ((S₀.retimeClocks γ).readSide y)) := by
  let S := S₀.retimeClocks γ
  let M := insert j (oldLabels h)
  let V := S.trimSide (fun z => z ∈ M)
  let R (U : Spine (Twig.Label h)) (y : SideOutcome D.N U) := readRecord D j (U.readSide y)
  have hm (U : Spine (Twig.Label h)) : Measurable (R U) := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) U.sideShape
    exact measurable_of_finite _
  let K := (exteriorSideKernel D V).map (R V)
  have hMarkov : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ (hm V)
  have happly (ω : Point D) : K ω = (V.trialSideKernel D ω).map (R V) := Kernel.map_apply _ (hm V) ω
  have hnS : S.labels.Nodup := by rw [Spine.retime_labels]; exact hn
  have hM (x : Twig.Label h) (hx : x ∈ M) : x ∈ S.labels := by
    rw [Spine.retime_labels]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hj
    · obtain ⟨i,b,rfl⟩ := oldLabelCases hx'
      exact hOld i b
  have hPush : ∀ᵐ ω : Point D ∂Path.law D, K ω = (S.trialSideKernel D ω).map (R S) := by
    have hRead (f g : Twig.Label h → Configuration D.N) (he : ∀ x ∈ M, f x = g x) :
        readRecord D j f = readRecord D j g := by
      apply Prod.ext
      · funext ib
        exact he _ (Finset.mem_insert_of_mem (oldLabelMem ib.1 ib.2))
      · funext b
        exact he j (Finset.mem_insert_self ..)
    filter_upwards [trimPush D hρ S hS hnS M hM (fun z => z ∈ M) (fun _ hz => hz)
      (readRecord D j) hRead] with ω hω
    exact (happly ω).trans hω.symm
  have hDeparture : exteriorDeparture 0 S j = t a.slot := by
    rw [exteriorDeparture_retime S₀ γ 0 0 j hj, hjDep, hγ]
  have hjS : j ∈ S.labels := hM j (Finset.mem_insert_self ..)
  have hMarg := trialSideKernel_map_exterior D hρ S hS 0 j (@Multiset.count_eq_one_of_mem _ (Classical.decEq _) _ _ hnS hjS)
  rw [hDeparture] at hMarg
  refine ⟨K, ⟨hMarkov, ?_, ?_⟩, hPush⟩
  · intro u hu y
    have hcut : V.cut 0 ≤ u := by
      apply trimCut _ S 0 u bot_le hnS
      intro z hz hkeep
      rcases Finset.mem_insert.mp hkeep with rfl | hz'
      · exact hDeparture ▸ hu a.slot
      · obtain ⟨i,b,rfl⟩ := oldLabelCases hz'
        rw [exteriorDeparture_retime S₀ γ 0 0 _ (hOld i b), hDep, hγ]
        exact hu i
    let E := (R V) ⁻¹' ({y} : Set (Twig.Record D h))
    have hE : MeasurableSet E := hm V (measurableSet_singleton _)
    have he (ω : Point D) : (K ω).real {y} =
        ∫ z, E.indicator (1 : SideOutcome D.N V → ℝ) z ∂V.trialSideKernel D ω := by
      rw [happly ω, measureReal_def, Measure.map_apply (hm V) (measurableSet_singleton _)]
      exact (integral_indicator_one hE).symm
    simp_rw [he]
    exact V.trialSideRead_adapted D u 0 (trimOrdered _ S 0 hOrd) hcut _
  · filter_upwards [hPush, hMarg, hPairs] with ω hω hjω hpω
    have hMap {A : Type} [MeasurableSpace A] (g : Twig.Record D h → A) (hg : Measurable g) :
        (K ω).map g = (S.trialSideKernel D ω).map (g ∘ R S) :=
      (congrArg (Measure.map g) hω).trans (Measure.map_map hg (hm S))
    refine ⟨fun b => ?_, fun i => ?_, fun i hi b => ?_⟩
    · exact (hMap _ (measurable_pi_apply b |>.comp measurable_snd)).trans hjω
    · exact (hMap _ (((measurable_pi_apply (i,false)).comp measurable_fst).prodMk
        ((measurable_pi_apply (i,true)).comp measurable_fst))).trans (hpω i)
    · let F (y : SideOutcome D.N S) := S.readSide y j
      let G (y : SideOutcome D.N S) := (S.readSide y (oldLabel i false),S.readSide y (oldLabel i true))
      have he₁ (y) : F (mixSide D γ (v a.slot) S₀ y) = F y.1 := by
        simpa only [F, hjDep, ite_true] using readMix D γ (v a.slot) 0 S₀ hn j hj y
      have he₂ (y) : G (mixSide D γ (v a.slot) S₀ y) = G y.2 := by
        apply Prod.ext
        · simpa only [G, hDep, ite_eq_right (fun e => hi (hinj e))] using
            readMix D γ (v a.slot) 0 S₀ hn (oldLabel i false) (hOld i false) y
        · simpa only [G, hDep, ite_eq_right (fun e => hi (hinj e))] using
            readMix D γ (v a.slot) 0 S₀ hn (oldLabel i true) (hOld i true) y
      have he := mixReadLaw D γ (v a.slot) S₀ ω F G he₁ he₂
      change (S.trialSideKernel D ω).map (fun y => (F y,G y)) = _ at he
      rw [show (S.trialSideKernel D ω).map F = Path.draw D (t a.slot) ω from hjω,
        show (S.trialSideKernel D ω).map G = (Path.draw D (t i) ω).prod (Path.draw D (t i) ω) from hpω i] at he
      exact (hMap _ (((measurable_pi_apply b).comp measurable_snd).prodMk
        (((measurable_pi_apply (i,false)).comp measurable_fst).prodMk
          ((measurable_pi_apply (i,true)).comp measurable_fst)))).trans he

section Run

variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
  (u : ShortRun x Z) (f : ShortFrame x) (w : Word)

private theorem payPrior (z : Z) (S : u.Net w) (j : Twig.Label (u.len w))
    (a : Twig.Arm (u.len w)) (K : Twig.Weight x.D (u.len w))
    (hK : Twig.PastLaw x.D a (u.past w z) K)
    (hLaw : ∀ᵐ ω : Point x.D ∂Path.law x.D,
      K ω = (S.trialSideKernel x.D ω).map (fun y => readRecord x.D j (S.readSide y)))
    (hG : shortTieIgnores x.D (u.centered f w z)) :
    u.PriorCost f w z (u.dirCost f w z S j) := by
  refine ⟨a,K,hK,false,?_⟩
  unfold ShortRun.dirCost
  let _ := forestOutcomeSingleton (S := Configuration x.D.N) S.sideShape
  let M (y : SideOutcome x.D.N S) := readRecord x.D j (S.readSide y)
  have hm : Measurable M := measurable_of_finite _
  apply integral_congr_ae
  filter_upwards [hLaw] with ω hω
  rw [hω, integral_map hm.aemeasurable (measurable_of_finite _).aestronglyMeasurable]
  apply integral_congr_ae (.of_forall fun y => ?_)
  have he : u.centered f w z (fun o => S.readSide y (.inl o)) = u.centered f w z (Twig.lifted (M y)) :=
    oldSupported hG (fun _ _ => rfl)
  rw [he]
  exact congrArg (fun r : ℝ => |u.centered f w z (Twig.lifted (M y))| * r ^ 2) (real_inner_comm _ _)

private theorem payFree (z : Z) (S₀ : u.Net w) (γ : Times) (q y : Level)
    (hn : S₀.labels.Nodup) (hOld : ∀ i b, oldLabel i b ∈ S₀.labels)
    (hSep : ∀ i b, exteriorDeparture 0 S₀ (oldLabel i b) ≠ q)
    (j : Twig.Label (u.len w)) (hj : j ∈ S₀.labels) (hd : exteriorDeparture 0 S₀ j = q)
    (hS : (S₀.retimeClocks γ).sideOrdered) (hγ : γ q = y) (hy : y ≤ u.lo w z)
    (hG : shortTieIgnores x.D (u.centered f w z)) (hP : u.Prefix f w z (S₀.retimeClocks γ)) :
    u.dirCost f w z (S₀.retimeClocks γ) j = u.early f w y z := by
  let S := S₀.retimeClocks γ
  have hc : @Multiset.count _ (Classical.decEq _) j S.labels = 1 := by
    rw [Spine.retime_labels]
    exact @Multiset.count_eq_one_of_mem _ (Classical.decEq _) _ _ hn hj
  have hMarg := trialSideKernel_map_exterior x.D f.ht.1 S hS 0 j hc
  have he : exteriorDeparture 0 S j = y := by rw [exteriorDeparture_retime S₀ γ 0 0 j hj, hd, hγ]
  rw [he] at hMarg
  let _ := forestOutcomeSingleton (S := Configuration x.D.N) S.sideShape
  let _ := S.trialSideKernel_markov x.D
  let F (v : SideOutcome x.D.N S) := S.readSide v j
  let G (v : SideOutcome x.D.N S) := |u.centered f w z (fun o => S.readSide v (.inl o))|
  have hF (v) : F (mixSide x.D γ q S₀ v) = F v.1 := by
    simpa only [F, hd, ite_true] using readMix x.D γ q 0 S₀ hn j hj v
  have hG' (v) : G (mixSide x.D γ q S₀ v) = G v.2 := by
    apply congrArg abs
    apply oldSupported hG
    intro i b
    simpa only [hSep, ite_false] using readMix x.D γ q 0 S₀ hn (oldLabel i b) (hOld i b) v
  have hf : Measurable F := measurable_of_finite _
  have hg : Measurable G := measurable_of_finite _
  rw [ShortRun.early, ite_eq_left hy, ShortRun.dirCost]
  apply integral_congr_ae
  filter_upwards [hMarg, hP] with ω hω hprefix
  let μ := S.trialSideKernel x.D ω
  let X (a : Configuration x.D.N) := terminalIncrement x.D (u.lo w z) (u.hi w z) (ω,a) ^ 2
  have hX : Measurable X := measurable_of_finite _
  have hLaw : μ.map (fun v => (F v,G v)) = (μ.map F).prod (μ.map G) :=
    mixReadLaw x.D γ q S₀ ω F G hF hG'
  change (∫ v, G v * X (F v) ∂μ) = _
  calc
    _ = ∫ v : Configuration x.D.N × ℝ, X v.1 * v.2 ∂(μ.map F).prod (μ.map G) := by
      have hm : Measurable (fun v : Configuration x.D.N × ℝ => X v.1 * v.2) :=
        (hX.comp measurable_fst).mul measurable_snd
      rw [← hLaw, integral_map (hf.prodMk hg).aemeasurable hm.aestronglyMeasurable]
      exact integral_congr_ae (.of_forall fun v => mul_comm _ _)
    _ = (∫ a, X a ∂μ.map F) * (∫ r, id r ∂μ.map G) := integral_prod_mul X id
    _ = _ := by
      rw [show μ.map F = Path.draw x.D y ω from hω,
        integral_map hg.aemeasurable measurable_id.aestronglyMeasurable]
      change Path.read x.D y (fun t => terminalIncrement x.D (u.lo w z) (u.hi w z) t ^ 2) ω *
        rawPrefixRead x.D S (fun g => |u.centered f w z g|) ω = _
      change rawPrefixRead x.D S (fun g => |u.centered f w z g|) ω = u.side f w z ω at hprefix
      rw [hprefix, mul_comm]

private theorem pruneAt (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w))
    (hR : R ∈ d.c.rs) (e : d.Fork R) (z : Z) (σ : Times)
    (hdom : u.upper w false z ∈ jointDomain x.D (u.len w) (· ≤ ·))
    (hG : shortTieIgnores x.D (u.centered f w z)) (hout : u.outside w d.c R z σ) :
    let S := u.sides w d R e z σ
    u.Prefix f w z S ∧ ∀ i ∈ Finset.range 2, ∀ r j, OutsideOne e.S e.T i r j → u.Retains f w R z σ S j := by
  let γ := d.c.clock (u.upper w false z) σ
  let S := e.S.retimeClocks γ
  obtain ⟨hv,hp,_⟩ := panelClocks d.c (u.upper w false z) σ
  have hOrd : S.ordered 0 ∧ S.sideOrdered ∧ S.cut 0 ≤ u.lo w z := by
    let T := CompactTree.fork (u.lo w z) (indexedForest fun k => (e.T k).retimeClocks γ)
    have he : d.c.tree R (u.upper w false z) σ = S.plug T := by
      unfold ShortPanel.tree
      rw [frame_current_retime e.frame, hp]
      rfl
    have h := (S.clockOrdered_plug 0 T).mp (Sites.forward 0 _ (he ▸ panelOrdered d.c hR hdom (hout.2 false)))
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hn : e.S.labels.Nodup := by
    have h := e.frame.names
    rw [e.frame.plug, Spine.plug_labels, Multiset.nodup_add] at h
    exact h.1
  have hnS : S.labels.Nodup := by rw [Spine.retime_labels]; exact hn
  let keep (l : Twig.Label (u.len w)) := l ∈ emptyNames (JointName (u.len w))
  have hTrim : e.S.trimSide keep = comb (jointPast d.c.v) := (d.c.valid.prune hR e.frame).1
  have hPast := retimePast d.c.v (u.past w z) γ hv
  have hTrimS : S.trimSide keep = comb (jointPast (u.past w z)) := by
    rw [Spine.trimSide_retime, hTrim, hPast]
  have hOld (i : Fin (u.len w)) (b : Bool) : oldLabel i b ∈ e.S.labels := by
    apply e.frame.exterior
    · change oldLabel i b ∈ (historyTree (none,false) (none,true) d.c.p (jointPast d.c.v)).labels
      rw [d.c.valid.names]
      exact active_original ∅ _
    · simp [oldLabel]
    · simp [oldLabel]
  have hnComb : (comb (jointPast d.c.v)).labels.Nodup := by
    rw [← hTrim, Spine.trimSide_labels]
    exact @Multiset.Nodup.filter _ _ (fun _ => Classical.propDecidable _) _ hn
  have hDep (i : Fin (u.len w)) (b : Bool) : exteriorDeparture 0 e.S (oldLabel i b) = d.c.v i := by
    have h := departureTrim keep e.S 0 0 _ (hOld i b) (active_original ∅ _)
    rw [hTrim] at h
    rw [← h]
    cases b with
    | false => exact (combDeparture _ hnComb (jointPastMem d.c.v i) 0).1
    | true => exact (combDeparture _ hnComb (jointPastMem d.c.v i) 0).2
  have hPrefix : u.Prefix f w z S := by
    let U := (Finset.univ : Finset (JointName (u.len w))).filter (fun o => o.1.isSome)
    let G := fun g => |u.centered f w z g|
    have hTest : PriorTest (none,false) (none,true) U G :=
      ⟨by simp [U], by simp [U], fun g g' hg => congrArg abs (oldSupported hG
        (fun i b => hg (some i,b) (by simp [U])))⟩
    have h := d.c.valid.read x.D f.ht.1 hR e.frame hTest hOrd.2.1
    rw [hPast] at h
    exact h
  have hPairs := oldPairLaw x.D f.ht.1 S hOrd.2.1 hnS
    (fun i b => by rw [Spine.retime_labels]; exact hOld i b) (u.past w z) hTrimS
  refine ⟨hPrefix, fun _ _ _ j hj => ?_⟩
  let q := exteriorDeparture 0 e.S j
  have hq : q ∈ R.tree.forkNodes := by
    rw [e.frame.plug]
    exact departureFork e.S _ 0 j hj.exterior
  have hqp : q ≠ d.c.p := departureAvoids e.S {d.c.p} 0 j hj.exterior e.frame.free
  have he : exteriorDeparture 0 S j = γ q := exteriorDeparture_retime e.S γ 0 0 j hj.exterior
  rcases (route_has_slot hR q).mp hq with hFree | hOldTime
  · obtain ⟨hγ,hne⟩ := freeClock d.c hR (u.upper w false z) σ hFree
    change γ q = σ q at hγ
    have hqle : σ q ≤ u.lo w z := by
      rw [← hγ, ← he]
      exact (exteriorDeparture_le_cut S hOrd.1 j).trans hOrd.2.2
    exact Or.inr ⟨q,hFree,he.trans hγ,payFree u f w z e.S γ q _ hn hOld
      (fun i b => (hDep i b).trans_ne (hne i)) j hj.exterior rfl hOrd.2.1 hγ hqle hG hPrefix⟩
  · obtain ⟨i,hi⟩ := ((panelFork d.c q).mp hOldTime).resolve_right hqp
    let a := d.arm (i,false,false,false,false)
    obtain ⟨K,hK,hLaw⟩ := priorKernel x.D f.ht.1 e.S γ d.c.v (u.past w z) (panelInjective d.c)
      hv hn hOld hDep a j hj.exterior hi.symm hOrd.1 hOrd.2.1 hPairs
    exact Or.inl (payPrior u f w z S j a K hK hLaw hG)

end Run

private theorem slotsAEAll {ν : Measure Level} {P : Times → Prop} (h : ∀ σ, P σ) :
    ∀ (us : List Level) (σ : Times), SlotsAE ν P us σ
  | [], σ => h σ
  | q :: us, σ => Filter.Eventually.of_forall fun r => slotsAEAll h us (Function.update σ q r)

public theorem ShortShiftPruned : SKSharp.ShortShiftPrunedStatement := by
  intro Z _ s a
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n => ?_
  intro x _ u _ f w _ hLocal
  obtain ⟨_, ⟨_,_,hStage⟩, hHistory, _⟩ := hLocal
  show u.Pruned f w
  intro d R hReg e
  apply slotsAEAll
  intro σ
  filter_upwards [hStage, hHistory] with z hSz hHz hout
  obtain ⟨_,_,_,_,_,_,_,hdom⟩ := hSz
  exact pruneAt u f w d R hReg.1.1 e z σ (hdom false) (hHz.2 false).1 hout

end
end SKSharp.Short.Proofs
