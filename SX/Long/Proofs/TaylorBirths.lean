module
public import SX.Long.Statements.TaylorCubic

namespace SKSharp.Long.Proofs

open SKSharp.Heat SKSharp.Heat.Placement

variable {X : Type}

private abbrev tbNew (Q : X → Prop) (u : ClockLevel) (T : CompactTree X) : Prop :=
  ∃ (S : Spine X) (V U : CompactTree X),
    T = S.plug (.fork u (.cons V (.cons U .nil))) ∧ ∀ y ∈ U.labels, Q y

private def tbForest (Q : X → Prop) (u : ClockLevel) : CompactForest X → Prop
  | .nil => False
  | .cons T cs => tbNew Q u T ∨ tbForest Q u cs

private theorem tbNew_branch {Q : X → Prop} {u v : ClockLevel} {x : X} {T : CompactTree X}
    (h : tbNew Q u T) : tbNew Q u (CompactTree.branchAt v x T) := by
  obtain ⟨S, V, U, rfl, hU⟩ := h
  exact ⟨.fork v .nil S (.cons (CompactTree.twig x) .nil), V, U, rfl, hU⟩

private theorem tbNew_birth {Q : X → Prop} {u : ClockLevel} {x' : X} (hx : Q x')
    (T : CompactTree X) : tbNew Q u (CompactTree.branchAt u x' T) := by
  refine ⟨Spine.hole, T, CompactTree.twig x', rfl, fun y hy => ?_⟩
  have hyx : y = x' := by simpa [CompactTree.twig, CompactTree.labels] using hy
  rw [hyx]
  exact hx

private theorem tbNew_ne_leaf {Q : X → Prop} {u : ClockLevel} {A : Multiset X}
    (h : tbNew Q u (CompactTree.leaf A)) : False := by
  obtain ⟨S, V, U, hT, -⟩ := h
  cases S <;> simp [Spine.plug] at hT

private theorem tbForest_spine {Q : X → Prop} {u : ClockLevel} :
    ∀ cs : CompactForest X, tbForest Q u cs →
      ∃ (l r : CompactForest X) (T : CompactTree X),
        cs = l.append (.cons T r) ∧ tbNew Q u T
  | .nil, h => False.elim h
  | .cons t cs, h => by
    rcases h with ht | hc
    · exact ⟨.nil, cs, t, rfl, ht⟩
    · obtain ⟨l, r, T, rfl, hT⟩ := tbForest_spine cs hc
      exact ⟨.cons t l, r, T, rfl, hT⟩

private theorem tbForest_of_spine {Q : X → Prop} {u : ClockLevel} (r : CompactForest X)
    (T : CompactTree X) (hT : tbNew Q u T) :
    ∀ l : CompactForest X, tbForest Q u (l.append (.cons T r))
  | .nil => Or.inl hT
  | .cons _ l => Or.inr (tbForest_of_spine r T hT l)

private theorem tbNew_fork_of_forest {Q : X → Prop} {u p : ClockLevel} {cs : CompactForest X}
    (h : tbForest Q u cs) : tbNew Q u (CompactTree.fork p cs) := by
  obtain ⟨l, r, T, rfl, S, V, U, rfl, hU⟩ := tbForest_spine cs h
  exact ⟨Spine.fork p l S r, V, U, rfl, hU⟩

private theorem tbNew_fork_shape {Q : X → Prop} {u p : ClockLevel} {cs : CompactForest X}
    (h : tbNew Q u (CompactTree.fork p cs)) :
    (p = u ∧ ∃ (V U : CompactTree X), cs = .cons V (.cons U .nil) ∧ ∀ y ∈ U.labels, Q y) ∨
      tbForest Q u cs := by
  obtain ⟨S, V, U, hT, hU⟩ := h
  cases S with
  | hole =>
    have h' : CompactTree.fork p cs = CompactTree.fork u (.cons V (.cons U .nil)) := hT
    injection h' with hp hc
    exact Or.inl ⟨hp, V, U, hc, hU⟩
  | fork q l s r =>
    have h' : CompactTree.fork p cs =
        CompactTree.fork q (l.append (.cons (s.plug (CompactTree.fork u (.cons V (.cons U .nil)))) r)) := hT
    injection h' with hp hc
    subst hc
    exact Or.inr (tbForest_of_spine r _ ⟨s, V, U, rfl, hU⟩ l)

private theorem ms_add_single (A : Multiset X) (x : X) : A + {x} = x ::ₘ A := by
  rw [add_comm]
  exact Multiset.singleton_add x A

mutual
  private theorem steps_labels (x : X) (v a : ClockLevel) (T : CompactTree X)
      (s : Step (CompactTree X)) (hs : s ∈ steps x v a T) :
      s.result.labels = x ::ₘ T.labels := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp [CompactTree.labels]
      · simp [CompactTree.branchAt, CompactTree.labels, CompactTree.forestLabels,
          CompactTree.twig, ms_add_single]
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · have h := forestSteps_labels x v p cs d hd
        simp [CompactTree.labels, Step.map, h]
      · simp [CompactTree.labels, CompactTree.forestLabels, CompactTree.twig]
      · simp [CompactTree.branchAt, CompactTree.labels, CompactTree.forestLabels,
          CompactTree.twig, ms_add_single]
  termination_by structural T

  private theorem forestSteps_labels (x : X) (v a : ClockLevel) (cs : CompactForest X)
      (s : Step (CompactForest X)) (hs : s ∈ forestSteps x v a cs) :
      CompactTree.forestLabels s.result = x ::ₘ CompactTree.forestLabels cs := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · have h := steps_labels x v a T d hd
        simp [CompactTree.forestLabels, Step.map, h, Multiset.cons_add]
      · have h := forestSteps_labels x v a cs d hd
        simp [CompactTree.forestLabels, Step.map, h, Multiset.add_cons]
  termination_by structural cs
end

private theorem labels_Q {Q : X → Prop} {x : X} {T R : CompactTree X} (hx : Q x)
    (hT : ∀ y ∈ T.labels, Q y) (h : R.labels = x ::ₘ T.labels) : ∀ y ∈ R.labels, Q y := by
  intro y hy
  rw [h] at hy
  rcases Multiset.mem_cons.mp hy with rfl | hy'
  · exact hx
  · exact hT y hy'

private theorem pair_steps {Q : X → Prop} {x : X} {v a : ClockLevel}
    {V U : CompactTree X} (hx : Q x) (hU : ∀ y ∈ U.labels, Q y)
    (s : Step (CompactForest X))
    (hs : s ∈ forestSteps x v a (.cons V (.cons U .nil))) :
    ∃ (V' U' : CompactTree X), s.result = .cons V' (.cons U' .nil) ∧ ∀ y ∈ U'.labels, Q y := by
  simp only [forestSteps, List.mem_append, List.mem_map, List.map_nil, List.not_mem_nil,
    or_false] at hs
  rcases hs with ⟨d, hd, rfl⟩ | ⟨d, ⟨e, he, rfl⟩, rfl⟩
  · exact ⟨d.result, U, rfl, hU⟩
  · exact ⟨V, e.result, rfl, labels_Q hx hU (steps_labels x v a U e he)⟩

mutual
  private theorem steps_nc {Q : X → Prop} {x : X} {u v a : ClockLevel} (T : CompactTree X)
      (hT : tbNew Q u T) (hx : Q x) (s : Step (CompactTree X))
      (hs : s ∈ steps x v a T) (hnj : ∀ k, s.draw ≠ Draw.join u k) :
      tbNew Q u s.result := by
    cases T with
    | leaf A => exact (tbNew_ne_leaf hT).elim
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · rcases tbNew_fork_shape hT with ⟨rfl, V, U, rfl, hU⟩ | hG
        · obtain ⟨V', U', he, hU'⟩ := pair_steps hx hU d hd
          refine ⟨Spine.hole, V', U', ?_, hU'⟩
          dsimp only [Step.map]
          rw [he]
          rfl
        · exact tbNew_fork_of_forest (forest_steps_nc cs hG hx d hd hnj)
      · rcases tbNew_fork_shape hT with ⟨rfl, V, U, rfl, hU⟩ | hG
        · exact (hnj _ rfl).elim
        · exact tbNew_fork_of_forest (show tbForest Q u (.cons (CompactTree.twig x) cs) from Or.inr hG)
      · exact tbNew_branch hT
  termination_by structural T

  private theorem forest_steps_nc {Q : X → Prop} {x : X} {u v a : ClockLevel}
      (cs : CompactForest X) (hG : tbForest Q u cs) (hx : Q x)
      (s : Step (CompactForest X)) (hs : s ∈ forestSteps x v a cs)
      (hnj : ∀ k, s.draw ≠ Draw.join u k) : tbForest Q u s.result := by
    cases cs with
    | nil => exact False.elim hG
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · rcases hG with hT | hG'
        · exact Or.inl (steps_nc T hT hx d hd hnj)
        · exact Or.inr hG'
      · rcases hG with hT | hG'
        · exact Or.inl hT
        · exact Or.inr (forest_steps_nc cs hG' hx d hd hnj)
  termination_by structural cs
end

mutual
  private theorem steps_fresh_nc {Q : X → Prop} {x : X} {v a w : ClockLevel} (T : CompactTree X)
      (hx : Q x) (s : Step (CompactTree X)) (hs : s ∈ steps x v a T)
      (hw : w ∈ s.draw.fresh) : tbNew Q w s.result := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · simp [Draw.fresh] at hw
      · simp [Draw.fresh] at hw
        subst hw
        exact tbNew_birth hx _
    | fork p cs =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with ⟨d, hd, rfl⟩ | rfl | rfl
      · exact tbNew_fork_of_forest (forest_steps_fresh cs hx d hd hw)
      · simp [Draw.fresh] at hw
      · simp [Draw.fresh] at hw
        subst hw
        exact tbNew_birth hx _
  termination_by structural T

  private theorem forest_steps_fresh {Q : X → Prop} {x : X} {v a w : ClockLevel}
      (cs : CompactForest X) (hx : Q x) (s : Step (CompactForest X))
      (hs : s ∈ forestSteps x v a cs) (hw : w ∈ s.draw.fresh) : tbForest Q w s.result := by
    cases cs with
    | nil => simp [forestSteps] at hs
    | cons T cs =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
      · exact Or.inl (steps_fresh_nc T hx d hd hw)
      · exact Or.inr (forest_steps_fresh cs hx d hd hw)
  termination_by structural cs
end

private theorem persist {Q : X → Prop} (a u : ClockLevel) :
    ∀ (l : List (X × ClockLevel)) (T : CompactTree X) (R : Route X),
      (∀ z ∈ l, Q z.1) → tbNew Q u T → R ∈ routes a l T →
      (∀ k, Draw.join u k ∉ R.draws) → tbNew Q u R.tree
  | [], T, R, _, hT, hR, _ => by
    rw [routes, List.mem_singleton] at hR
    subst hR
    exact hT
  | (x, v) :: l, T, R, hl, hT, hR, hnj => by
    rw [routes] at hR
    obtain ⟨s, hs, hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hR
    have hx : Q x := hl (x, v) (by simp)
    have hs' : ∀ k, s.draw ≠ Draw.join u k := fun k h =>
      hnj k (by
        show Draw.join u k ∈ s.draw :: R'.draws
        rw [h]
        simp)
    exact persist a u l s.result R' (fun z hz => hl z (List.mem_cons_of_mem _ hz))
      (steps_nc T hT hx s hs hs') hR' (fun k h => hnj k (List.mem_cons_of_mem _ h))

private theorem routes_new {Q : X → Prop} (a : ClockLevel) :
    ∀ (l : List (X × ClockLevel)) (T : CompactTree X) (R : Route X),
      (∀ z ∈ l, Q z.1) → R ∈ routes a l T →
      ∀ u ∈ R.freeSlots, (∃ k, Draw.join u k ∈ R.draws) ∨ tbNew Q u R.tree
  | [], T, R, _, hR, u, hu => by
    rw [routes, List.mem_singleton] at hR
    subst hR
    simp [Route.freeSlots] at hu
  | (x, v) :: l, T, R, hl, hR, u, hu => by
    rw [routes] at hR
    obtain ⟨s, hs, hR⟩ := List.mem_flatMap.mp hR
    obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hR
    have hx : Q x := hl (x, v) (by simp)
    have hfs : (Route.cons s.draw R').freeSlots = s.draw.fresh ++ R'.freeSlots := by
      simp [Route.freeSlots, Route.cons]
    rw [hfs, List.mem_append] at hu
    rcases hu with hf | hu'
    · have hN := steps_fresh_nc T hx s hs hf
      by_cases hj : ∃ k, Draw.join u k ∈ R'.draws
      · obtain ⟨k, hk⟩ := hj
        exact Or.inl ⟨k, List.mem_cons_of_mem _ hk⟩
      · have hj' : ∀ k, Draw.join u k ∉ R'.draws := fun k h => hj ⟨k, h⟩
        exact Or.inr (persist a u l s.result R' (fun z hz => hl z (List.mem_cons_of_mem _ hz))
          hN hR' hj')
    · rcases routes_new a l s.result R' (fun z hz => hl z (List.mem_cons_of_mem _ hz)) hR' u hu'
        with ⟨k, hk⟩ | hN
      · exact Or.inl ⟨k, List.mem_cons_of_mem _ hk⟩
      · exact Or.inr hN

private theorem tags_not_inl {O : Type} {I : Finset ℕ} {y : SKSharp.Heat.MarkedNames.Name O}
    (hy : y ∈ SKSharp.Cavity.tags (SKSharp.Heat.MarkedNames.marks (O := O)) I) :
    ∀ o : O, y ≠ Sum.inl o := by
  intro o
  simp only [SKSharp.Cavity.tags, List.mem_flatMap, SKSharp.Heat.MarkedNames.marks,
    List.mem_cons, List.not_mem_nil, or_false] at hy
  obtain ⟨i, _, rfl | rfl⟩ := hy <;> simp [SKSharp.Heat.MarkedNames.mark]

public theorem TaylorBirths : SKSharp.Long.Taylor.BirthsStatement := by
  unfold SKSharp.Long.Taylor.BirthsStatement SKSharp.Long.Taylor.Births
  intro d z _ I _ l hl r hr u hu
  have hQ : ∀ w ∈ l, (fun y : SKSharp.Long.Taylor.X => ∀ o : SKSharp.Long.Taylor.O, y ≠ Sum.inl o) w.1 := by
    intro w hw
    obtain ⟨hc, -⟩ := hl
    have hmem : w.1 ∈ l.map Prod.fst := List.mem_map_of_mem hw
    rw [hc.tags_eq] at hmem
    exact tags_not_inl hmem
  rcases routes_new (Q := fun y : SKSharp.Long.Taylor.X => ∀ o : SKSharp.Long.Taylor.O, y ≠ Sum.inl o)
      0 l (SKSharp.Long.Taylor.oldTree d z) r hQ hr u hu with ⟨k, hk⟩ | hN
  · exact Or.inl ⟨k, hk⟩
  · obtain ⟨S, V, U, hT, hU⟩ := hN
    refine Or.inr ?_
    unfold SKSharp.Long.Taylor.NewChild
    exact ⟨S, V, U, hT, fun o hm => hU _ hm o rfl⟩

end SKSharp.Long.Proofs
