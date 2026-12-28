module
public import SX.EarlyLong.Statements.Cubic

namespace SKSharp.EarlyLong.Proofs

open SKSharp.Heat

variable {X : Type}

mutual
  private def arityTreeOK (P : ClockLevel → Prop) : CompactTree X → Prop
    | .leaf _ => True
    | .fork q cs => (¬ P q → cs.length = 2) ∧ arityForestOK P cs

  private def arityForestOK (P : ClockLevel → Prop) : CompactForest X → Prop
    | .nil => True
    | .cons t ts => arityTreeOK P t ∧ arityForestOK P ts
end

private theorem fork_iff (P : ClockLevel → Prop) (q : ClockLevel) (cs : CompactForest X) :
    arityTreeOK P (.fork q cs) ↔ ((¬ P q → cs.length = 2) ∧ arityForestOK P cs) :=
  Iff.rfl

private theorem leaf_iff (P : ClockLevel → Prop) (A : Multiset X) :
    arityTreeOK P (.leaf A) ↔ True :=
  Iff.rfl

private theorem nil_iff (P : ClockLevel → Prop) :
    arityForestOK P (.nil : CompactForest X) ↔ True :=
  Iff.rfl

private theorem cons_iff (P : ClockLevel → Prop) (t : CompactTree X) (ts : CompactForest X) :
    arityForestOK P (.cons t ts) ↔ (arityTreeOK P t ∧ arityForestOK P ts) :=
  Iff.rfl

mutual
  private theorem treeMono {P Q : ClockLevel → Prop} (h : ∀ q, P q → Q q) :
      (T : CompactTree X) → arityTreeOK P T → arityTreeOK Q T
    | .leaf _, _ => (leaf_iff Q _).mpr trivial
    | .fork q cs, hT =>
      (fork_iff Q q cs).mpr
        ⟨fun hn => ((fork_iff P q cs).mp hT).1 (fun hp => hn (h q hp)),
          forestMono h cs ((fork_iff P q cs).mp hT).2⟩

  private theorem forestMono {P Q : ClockLevel → Prop} (h : ∀ q, P q → Q q) :
      (cs : CompactForest X) → arityForestOK P cs → arityForestOK Q cs
    | .nil, _ => (nil_iff Q).mpr trivial
    | .cons t ts, hT =>
      (cons_iff Q t ts).mpr
        ⟨treeMono h t ((cons_iff P t ts).mp hT).1,
          forestMono h ts ((cons_iff P t ts).mp hT).2⟩
end

private theorem twig_ok (P : ClockLevel → Prop) (x : X) :
    arityTreeOK P (CompactTree.twig x) :=
  (leaf_iff P _).mpr trivial

private theorem branch_ok (P : ClockLevel → Prop) (q : ClockLevel) (x : X)
    (T : CompactTree X) (hT : arityTreeOK P T) :
    arityTreeOK P (CompactTree.branchAt q x T) := by
  refine (fork_iff P q _).mpr ⟨fun _ => ?_, ?_⟩
  · rfl
  · refine (cons_iff P _ _).mpr ⟨hT, ?_⟩
    exact (cons_iff P _ _).mpr ⟨twig_ok P x, (nil_iff P).mpr trivial⟩

private theorem c6ForestStepsLength (x : X) (u a : ClockLevel) :
    (cs : CompactForest X) → (s : SKSharp.Heat.Placement.Step (CompactForest X)) →
    s ∈ SKSharp.Heat.Placement.forestSteps x u a cs → s.result.length = cs.length
  | .nil, s, hs => by
    simp [SKSharp.Heat.Placement.forestSteps] at hs
  | .cons T ts, s, hs => by
    simp only [SKSharp.Heat.Placement.forestSteps] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · obtain ⟨s', _, rfl⟩ := List.mem_map.mp h1
      rfl
    · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp h2
      show 1 + s'.result.length = 1 + ts.length
      rw [c6ForestStepsLength x u a ts s' hs']

mutual
  private theorem stepsOK (x : X) (u a : ClockLevel) (P : ClockLevel → Prop) :
      (T : CompactTree X) → arityTreeOK P T →
      (s : SKSharp.Heat.Placement.Step (CompactTree X)) →
      s ∈ SKSharp.Heat.Placement.steps x u a T →
      arityTreeOK (fun q => P q ∨ ∃ k, s.draw = SKSharp.Heat.Placement.Draw.join q k) s.result
    | .leaf A, hT, s, hs => by
      simp only [SKSharp.Heat.Placement.steps] at hs
      rcases List.mem_cons.mp hs with rfl | h3
      · exact (leaf_iff _ _).mpr trivial
      · rcases List.mem_cons.mp h3 with rfl | h4
        · refine branch_ok _ u x _ ?_
          exact treeMono (fun q hq => Or.inl hq) _ hT
        · exact absurd h4 (by simp)
    | .fork p cs, hT, s, hs => by
      have hT' := (fork_iff P p cs).mp hT
      simp only [SKSharp.Heat.Placement.steps] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp h1
        refine (fork_iff _ p _).mpr ⟨fun hn => ?_, ?_⟩
        · exact (c6ForestStepsLength x u p cs s' hs').trans
            (hT'.1 (fun hp => hn (Or.inl hp)))
        · exact forestStepsOK x u p P cs hT'.2 s' hs'
      · rcases List.mem_cons.mp h2 with rfl | h3
        · refine (fork_iff _ p _).mpr ⟨fun hn => (hn (Or.inr ⟨cs.length, rfl⟩)).elim, ?_⟩
          exact (cons_iff _ _ _).mpr ⟨twig_ok _ x, forestMono (fun q hq => Or.inl hq) cs hT'.2⟩
        · rcases List.mem_cons.mp h3 with rfl | h4
          · refine branch_ok _ u x _ ?_
            exact treeMono (fun q hq => Or.inl hq) _ hT
          · exact absurd h4 (by simp)

  private theorem forestStepsOK (x : X) (u a : ClockLevel) (P : ClockLevel → Prop) :
      (cs : CompactForest X) → arityForestOK P cs →
      (s : SKSharp.Heat.Placement.Step (CompactForest X)) →
      s ∈ SKSharp.Heat.Placement.forestSteps x u a cs →
      arityForestOK (fun q => P q ∨ ∃ k, s.draw = SKSharp.Heat.Placement.Draw.join q k) s.result
    | .nil, _, s, hs => by
      simp [SKSharp.Heat.Placement.forestSteps] at hs
    | .cons T ts, hT, s, hs => by
      have hT1 := (cons_iff P T ts).mp hT
      simp only [SKSharp.Heat.Placement.forestSteps] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp h1
        refine (cons_iff _ _ _).mpr ⟨?_, ?_⟩
        · exact stepsOK x u a P T hT1.1 s' hs'
        · exact forestMono (fun q hq => Or.inl hq) ts hT1.2
      · obtain ⟨s', hs', rfl⟩ := List.mem_map.mp h2
        refine (cons_iff _ _ _).mpr ⟨?_, ?_⟩
        · exact treeMono (fun q hq => Or.inl hq) T hT1.1
        · exact forestStepsOK x u a P ts hT1.2 s' hs'
end

private theorem routesOK (a : ClockLevel) :
    ∀ (l : List (X × ClockLevel)) (P : ClockLevel → Prop) (T : CompactTree X),
      arityTreeOK P T →
      ∀ R : SKSharp.Heat.Placement.Route X, R ∈ SKSharp.Heat.Placement.routes a l T →
      arityTreeOK (fun q => P q ∨ ∃ k, SKSharp.Heat.Placement.Draw.join q k ∈ R.draws) R.tree := by
  intro l
  induction l with
  | nil =>
    intro P T hT R hR
    simp only [SKSharp.Heat.Placement.routes, List.mem_singleton] at hR
    subst hR
    exact treeMono (fun q hq => Or.inl hq) T hT
  | cons xu l ih =>
    intro P T hT R hR
    obtain ⟨x, u⟩ := xu
    simp only [SKSharp.Heat.Placement.routes] at hR
    obtain ⟨s, hs, hR2⟩ := List.mem_flatMap.mp hR
    obtain ⟨R', hR', rfl⟩ := List.mem_map.mp hR2
    have ih' := ih (fun q => P q ∨ ∃ k, s.draw = SKSharp.Heat.Placement.Draw.join q k)
      s.result (stepsOK x u a P T hT s hs) R' hR'
    show arityTreeOK
      (fun q => P q ∨ ∃ k, SKSharp.Heat.Placement.Draw.join q k ∈ s.draw :: R'.draws) R'.tree
    refine treeMono ?_ R'.tree ih'
    intro q hq
    rcases hq with (hp | ⟨k, hk⟩) | ⟨k, hk⟩
    · exact Or.inl hp
    · exact Or.inr ⟨k, List.mem_cons.mpr (Or.inl hk.symm)⟩
    · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk⟩

private theorem c6Init (p : ClockLevel) (P : ClockLevel → Prop) :
    arityTreeOK P (SKSharp.jointTree (SKSharp.EL.emptyTimes p)) := by
  refine (fork_iff P p _).mpr ⟨fun _ => ?_, ?_⟩
  · rfl
  · refine (cons_iff P _ _).mpr ⟨(leaf_iff P _).mpr trivial, ?_⟩
    exact (cons_iff P _ _).mpr ⟨(leaf_iff P _).mpr trivial, (nil_iff P).mpr trivial⟩

private theorem c6Len2 :
    (cs : CompactForest X) → cs.length = 2 →
    ∃ B C : CompactTree X, cs = .cons B (.cons C .nil)
  | .nil, h => by
    simp only [CompactForest.length] at h
    all_goals omega
  | .cons B rest, h => by
    cases rest with
    | nil =>
      simp only [CompactForest.length] at h
      all_goals omega
    | cons C rest' =>
      cases rest' with
      | nil => exact ⟨B, C, rfl⟩
      | cons D r =>
        simp only [CompactForest.length] at h
        all_goals omega

mutual
  private theorem spineTree (z : ClockLevel) :
      (T : CompactTree X) → z ∈ T.forkNodes → arityTreeOK (fun q => q ≠ z) T →
      ∃ (S : SKSharp.Heat.Spine X) (B C : CompactTree X),
        T = S.plug (.fork z (.cons B (.cons C .nil)))
    | .leaf A, h, _ => by
      simp [CompactTree.forkNodes] at h
    | .fork q cs, h, hT => by
      have hT' := (fork_iff _ q cs).mp hT
      by_cases hq : z = q
      · subst hq
        obtain ⟨B, C, rfl⟩ := c6Len2 cs (hT'.1 (fun hn => hn rfl))
        exact ⟨.hole, B, C, rfl⟩
      · have h' : z ∈ insert q (CompactTree.forestForkNodes cs) := h
        rcases Finset.mem_insert.mp h' with h1 | h1
        · exact absurd h1 hq
        · obtain ⟨L, R, S, B, C, rfl⟩ := spineForest z cs h1 hT'.2
          exact ⟨.fork q L S R, B, C, rfl⟩

  private theorem spineForest (z : ClockLevel) :
      (cs : CompactForest X) → z ∈ CompactTree.forestForkNodes cs →
      arityForestOK (fun q => q ≠ z) cs →
      ∃ (L R : CompactForest X) (S : SKSharp.Heat.Spine X) (B C : CompactTree X),
        cs = L.append (.cons (S.plug (.fork z (.cons B (.cons C .nil)))) R)
    | .nil, h, _ => by
      simp [CompactTree.forestForkNodes] at h
    | .cons t ts, h, hT => by
      have hT' := (cons_iff _ t ts).mp hT
      have h' : z ∈ CompactTree.forkNodes t ∪ CompactTree.forestForkNodes ts := h
      rcases Finset.mem_union.mp h' with ht | ht
      · obtain ⟨S, B, C, rfl⟩ := spineTree z t ht hT'.1
        exact ⟨.nil, ts, S, B, C, rfl⟩
      · obtain ⟨L, R, S, B, C, rfl⟩ := spineForest z ts ht hT'.2
        exact ⟨.cons t L, R, S, B, C, rfl⟩
end

private theorem c6RetimeForestLength (σ : ClockLevel → ClockLevel) :
    (cs : CompactForest X) → (cs.retimeClocks σ).length = cs.length
  | .nil => rfl
  | .cons t ts => by
    show 1 + (ts.retimeClocks σ).length = 1 + ts.length
    rw [c6RetimeForestLength σ ts]

mutual
  private theorem retimeTreeOK (σ : ClockLevel → ClockLevel) (Z : ClockLevel → Prop) :
      (T : CompactTree X) → arityTreeOK (fun q => Z (σ q)) T →
      arityTreeOK Z (T.retimeClocks σ)
    | .leaf A, _ => (leaf_iff Z A).mpr trivial
    | .fork q cs, hT => by
      have hT' := (fork_iff _ q cs).mp hT
      show arityTreeOK Z (CompactTree.fork (σ q) (cs.retimeClocks σ))
      refine (fork_iff _ _ _).mpr ⟨fun hn => ?_, ?_⟩
      · rw [c6RetimeForestLength]
        exact hT'.1 hn
      · exact retimeForestOK σ Z cs hT'.2

  private theorem retimeForestOK (σ : ClockLevel → ClockLevel) (Z : ClockLevel → Prop) :
      (cs : CompactForest X) → arityForestOK (fun q => Z (σ q)) cs →
      arityForestOK Z (cs.retimeClocks σ)
    | .nil, _ => (nil_iff Z).mpr trivial
    | .cons t ts, hT => by
      have hT' := (cons_iff _ t ts).mp hT
      show arityForestOK Z (CompactForest.cons (t.retimeClocks σ) (ts.retimeClocks σ))
      exact (cons_iff _ _ _).mpr ⟨retimeTreeOK σ Z t hT'.1, retimeForestOK σ Z ts hT'.2⟩
end

public theorem CubicArity : SKSharp.EL.CubicArityStatement := by
  unfold SKSharp.EL.CubicArityStatement
  intro r σ z _ hz _ hnj
  have h1 := routesOK 0 r.tape (fun _ => False) _ (c6Init r.p (fun _ => False)) r.R r.placed
  have h2 : arityTreeOK (fun z' => z' ≠ z) (r.R.tree.retimeClocks σ) := by
    refine retimeTreeOK σ (fun z' => z' ≠ z) r.R.tree ?_
    refine treeMono ?_ r.R.tree h1
    intro q hq
    rcases hq with hf | ⟨k, hk⟩
    · exact False.elim hf
    · intro heq
      exact hnj (show ∃ u k, SKSharp.Heat.Placement.Draw.join u k ∈ r.R.draws ∧ σ u = z from
        ⟨q, k, hk, heq⟩)
  have hz' : z ∈ (r.R.tree.retimeClocks σ).forkNodes := hz
  obtain ⟨S, B, C, hEq⟩ := spineTree z _ hz' h2
  exact ⟨S, B, C, hEq⟩

end SKSharp.EarlyLong.Proofs
