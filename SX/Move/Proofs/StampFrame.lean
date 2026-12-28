module
public import SX.Move.Statements.Stamps

namespace SKSharp.Move.Proofs

open MeasureTheory Set
open scoped Classical Topology
open SKSharp.Heat SKSharp.Heat.CompactTree SKSharp.Heat.Placement

noncomputable section

private def stampSet : Set SKSharp.Heat.ClockLevel := Set.univ \ {0, 1}

private theorem mem_stampSet (p : SKSharp.Heat.ClockLevel) :
    p ∈ stampSet ↔ p ≠ 0 ∧ p ≠ 1 := by
  simp [stampSet]

private theorem stampSet_infinite : stampSet.Infinite := by
  have hlev : Infinite SKSharp.Heat.ClockLevel :=
    infinite_coe_iff.2 (Icc_infinite (by norm_num : (0:ℝ) < 1))
  have huniv : (Set.univ : Set SKSharp.Heat.ClockLevel).Infinite := Set.infinite_univ
  exact huniv.sdiff (Set.toFinite _)

private def stampCode {j : ℕ} : Option (Fin j) → ℕ
  | none => 0
  | some i => i.val + 1

private theorem stampCode_injective (j : ℕ) :
    Function.Injective (stampCode (j := j)) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · have h' : (0:ℕ) = b.val + 1 := h
    omega
  · have h' : a.val + 1 = 0 := h
    omega
  · have h' : a.val + 1 = b.val + 1 := h
    exact congrArg some (Fin.ext (by omega))

private theorem stampInject (j : ℕ) :
    ∃ e : Option (Fin j) → SKSharp.Heat.ClockLevel,
      Function.Injective e ∧ ∀ o, e o ≠ 0 ∧ e o ≠ 1 := by
  let emb : ℕ ↪ stampSet := stampSet_infinite.natEmbedding
  refine ⟨fun o => (emb (stampCode o) : SKSharp.Heat.ClockLevel), ?_, ?_⟩
  · intro a b h
    apply stampCode_injective j
    apply emb.injective
    exact Subtype.ext h
  · intro o
    exact (mem_stampSet _).mp (emb (stampCode o)).property

private def stampEval {j : ℕ} (x : SKSharp.JointTimes j) :
    Option (Fin j) → SKSharp.Heat.ClockLevel
  | none => x.2
  | some i => x.1 i

private def stampStore {j : ℕ} (e : Option (Fin j) → SKSharp.Heat.ClockLevel)
    (x : SKSharp.JointTimes j) (k : SKSharp.Heat.ClockLevel) : SKSharp.Heat.ClockLevel :=
  if h : ∃ o, e o = k then stampEval x (Classical.choose h) else k

private def stampTree {j : ℕ} (e : Option (Fin j) → SKSharp.Heat.ClockLevel) :=
  SKSharp.jointTree ((fun i => e (some i)), e none)

private theorem stampStore_at {j : ℕ} (e : Option (Fin j) → SKSharp.Heat.ClockLevel)
    (hinj : Function.Injective e) (x : SKSharp.JointTimes j) (o : Option (Fin j)) :
    stampStore e x (e o) = stampEval x o := by
  have h : ∃ o', e o' = e o := ⟨o, rfl⟩
  have hc : Classical.choose h = o := hinj (Classical.choose_spec h)
  simp [stampStore, h, hc]

private theorem stampStore_off {j : ℕ} (e : Option (Fin j) → SKSharp.Heat.ClockLevel)
    {k : SKSharp.Heat.ClockLevel} (hk : ∀ o, e o ≠ k) (x : SKSharp.JointTimes j) :
    stampStore e x k = k := by
  have h : ¬ ∃ o, e o = k := fun ⟨o, ho⟩ => hk o ho
  simp [stampStore, h]

private theorem stampStore_cont {j : ℕ} (e : Option (Fin j) → SKSharp.Heat.ClockLevel)
    (k : SKSharp.Heat.ClockLevel) :
    Continuous (fun x : SKSharp.JointTimes j => stampStore e x k) := by
  unfold stampStore
  split
  · rename_i h
    cases Classical.choose h with
    | none =>
      simpa [stampEval] using continuous_snd
    | some i =>
      change Continuous (fun x : SKSharp.JointTimes j => x.1 i)
      exact (continuous_apply i).comp continuous_fst
  · exact continuous_const

private theorem retime_combTree {X : Type} (x y : X)
    (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel) (p : SKSharp.Heat.ClockLevel)
    (b : SKSharp.Heat.Placement.Observations X) :
    (SKSharp.Heat.Placement.combTree x y p b).retimeClocks g =
      SKSharp.Heat.Placement.combTree x y (g p)
        (b.map fun z => (g z.1, z.2)) := by
  induction b with
  | nil =>
    simp [SKSharp.Heat.Placement.comb_empty, SKSharp.Scalar.scalarPairTree,
      SKSharp.Heat.CompactTree.retimeClocks,
      SKSharp.Heat.CompactForest.retimeClocks, SKSharp.Heat.CompactTree.twig]
  | cons z b ih =>
    obtain ⟨q, c, d⟩ := z
    simp only [SKSharp.Heat.Placement.comb_cons, List.map_cons,
      SKSharp.Heat.CompactTree.retimeClocks, SKSharp.Heat.CompactForest.retimeClocks,
      SKSharp.Heat.CompactTree.twig, ih]

private theorem jointPast_fst {j : ℕ} (u : Fin j → SKSharp.Heat.ClockLevel) :
    (SKSharp.jointPast u).map Prod.fst = List.ofFn u := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  rfl

private theorem jointPast_retime {j : ℕ} (u v : Fin j → SKSharp.Heat.ClockLevel)
    (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel) (hu : ∀ i, g (u i) = v i) :
    (SKSharp.jointPast u).map (fun z => (g z.1, z.2)) = SKSharp.jointPast v := by
  unfold SKSharp.jointPast
  rw [List.map_ofFn]
  congr 1
  funext i
  simp [hu i]

private theorem retime_joint {j : ℕ} (u v : Fin j → SKSharp.Heat.ClockLevel)
    (p q : SKSharp.Heat.ClockLevel) (g : SKSharp.Heat.ClockLevel → SKSharp.Heat.ClockLevel)
    (hu : ∀ i, g (u i) = v i) (hp : g p = q) :
    (SKSharp.jointTree (u, p)).retimeClocks g = SKSharp.jointTree (v, q) := by
  simp only [SKSharp.jointTree]
  rw [retime_combTree, hp, jointPast_retime u v g hu]

private theorem stampFork_iff {j : ℕ} (e : Option (Fin j) → SKSharp.Heat.ClockLevel)
    (q : SKSharp.Heat.ClockLevel) :
    q ∈ (stampTree e).forkNodes ↔ (∃ i, e (some i) = q) ∨ q = e none := by
  unfold stampTree SKSharp.jointTree
  rw [SKSharp.Heat.Placement.comb_forks]
  simp only [jointPast_fst, List.mem_ofFn]

public theorem StampFrame : SKSharp.MoveStampFrameStatement := by
  intro j names
  obtain ⟨e, hinj, hne⟩ := stampInject j
  obtain ⟨slots, hfresh, hnd, hout⟩ :=
    SKSharp.Heat.Sites.exists_slots_outside
      (insert 0 (insert 1 (stampTree e).forkNodes)) names
  have hunused : Unused 0 (stampTree e) slots := by
    refine ⟨hnd, fun z hz => ⟨fun h0 => ?_, fun hF => ?_⟩⟩
    · exact hout z hz (h0.symm ▸ Finset.mem_insert_self _ _)
    · exact hout z hz (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hF))
  have hTop : (1 : SKSharp.Heat.ClockLevel) ∉ slots.map Prod.snd := by
    intro h
    obtain ⟨z, hz, e'⟩ := List.mem_map.mp h
    exact hout z hz (e'.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  refine ⟨⟨stampTree e, slots, e none, fun x => stampStore e x, hfresh, hunused,
    hTop, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (stampFork_iff e (e none)).mpr (Or.inr rfl)
  · exact fun k => stampStore_cont e k
  · exact fun x => stampStore_off e (fun o => (hne o).1) x
  · exact fun x => stampStore_off e (fun o => (hne o).2) x
  · exact fun x => stampStore_at e hinj x none
  · intro x
    show (stampTree e).retimeClocks (stampStore e x) = SKSharp.jointTree x
    exact retime_joint (fun i => e (some i)) x.1 (e none) x.2 (stampStore e x)
      (fun i => stampStore_at e hinj x (some i)) (stampStore_at e hinj x none)
  · intro x hx h1 q hq hqv
    show stampStore e x q ≠ stampStore e x (e none)
    rw [stampStore_at e hinj x none]
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · rw [stampStore_off e (fun o => (hne o).2) x]
      exact fun h => h1 h.symm
    · rcases (stampFork_iff e q).mp hq' with ⟨i, rfl⟩ | rfl
      · rw [stampStore_at e hinj x (some i)]
        intro heq
        have heq' : x.1 i = x.2 := heq
        apply hx
        rw [jointPast_fst, ← heq']
        exact List.mem_ofFn.mpr (Set.mem_range_self i)
      · exact absurd rfl hqv

end

end SKSharp.Move.Proofs
