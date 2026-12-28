module
public import SKUpper.Definitions.MarkedHistory

public section
noncomputable section
namespace SKUpper

open FourPapersCommon
open FieldStep

namespace ProtectedGenealogy

private def fieldPaths {j : ℕ} : FiniteTerminalGenealogy j → List (List FieldStep)
  | .leaf => [[]]
  | .advance T => [] :: (fieldPaths T).map (advance :: ·)
  | .fork T U => [] :: ((fieldPaths T).map (left :: ·) ++ (fieldPaths U).map (right :: ·))
termination_by structural T => T

private theorem mem_fieldPaths {j : ℕ} (T : FiniteTerminalGenealogy j) (p : List FieldStep) :
    p ∈ fieldPaths T ↔ ∃ d, fieldNodeDepth T p = some d := by
  induction T generalizing p with
  | leaf =>
    cases p with
    | nil => simp [fieldPaths, fieldNodeDepth]
    | cons s p => cases s <;> simp [fieldPaths, fieldNodeDepth]
  | advance T ih =>
    cases p with
    | nil => simp [fieldPaths, fieldNodeDepth]
    | cons s p => cases s <;> simp [fieldPaths, fieldNodeDepth, ih]
  | fork T U ihT ihU =>
    cases p with
    | nil => simp [fieldPaths, fieldNodeDepth]
    | cons s p => cases s <;> simp [fieldPaths, fieldNodeDepth, ihT, ihU]

private def nodePath (a : Fin 15) : List FieldStep := (fieldPaths protectedTree)[a.val]'(by
  change a.val < 15
  exact a.isLt)

private theorem nodePath_complete (p : List FieldStep) (d : ℕ)
    (h : fieldNodeDepth protectedTree p = some d) :
    ∃ a : Fin 15, nodePath a = p := by
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp ((mem_fieldPaths protectedTree p).mpr ⟨d, h⟩)
  exact ⟨a, ha⟩

private def nodeDepth (a : Fin 15) : Fin 4 :=
  ⟨min ((fieldNodeDepth protectedTree (nodePath a)).getD 0) 3, by omega⟩

private theorem nodeDepth_spec :
    ∀ a, fieldNodeDepth protectedTree (nodePath a) = some (nodeDepth a).val := by decide

private def isChild (a b : Fin 15) : Prop :=
  ∃ s : Fin 3, nodePath b = nodePath a ++ [![advance, left, right] s]

private def pathPrefix (a b : Fin 15) : Prop :=
  nodePath b = nodePath a ++ (nodePath b).drop (nodePath a).length

private def spinLabels : Fin 4 ≃ SpinAddress protectedTree :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv finOneEquiv))
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv finOneEquiv)))

private def spinNode : Fin 4 → Fin 15 := ![5, 7, 11, 14]

private theorem spinNode_spec :
    ∀ i, nodePath (spinNode i) = terminalNode protectedTree (spinLabels i) := by decide

private structure Plan (n v : ℕ) where
  time : Fin 4 → Fin (n+1)
  height : Fin (v+1) → Fin (n+1)
  parent : Fin (v+1) → Fin (v+1)
  terminal : Fin 4 → Fin (v+1)
  node : Fin 15 → Fin (v+1)
  timeAnti : ∀ i j, i ≤ j → time j ≤ time i
  timeOne : time 0 = Fin.last n
  timeZero : time 3 = 0
  rootLevel : height 0 = 0
  rootParent : parent 0 = 0
  parentEarlier : ∀ i, i ≠ 0 → parent i < i ∧ height (parent i) < height i
  ends : ∀ a, height (terminal a) = Fin.last n
  continues : ∀ i, height i < Fin.last n → ∃ j, j ≠ 0 ∧ parent j = i
  occupied : ∀ i, height i = Fin.last n → ∃ a, terminal a = i
  root : node 0 = 0
  location : ∀ a, time (nodeDepth a) = height (node a) ∨
    height (parent (node a)) < time (nodeDepth a) ∧ time (nodeDepth a) < height (node a)
  onto : ∀ i, ∃ a, node a = i ∧ time (nodeDepth a) = height i
  identity : ∀ a b, isChild a b → time (nodeDepth a) = time (nodeDepth b) → node b = node a
  edge : ∀ a b, isChild a b → time (nodeDepth a) ≠ time (nodeDepth b) →
    time (nodeDepth a) < time (nodeDepth b) ∧
      (node a = node b ∨ time (nodeDepth a) = height (node a) ∧ node b ≠ 0 ∧
        parent (node b) = node a)
  zeroOnly : ∀ a b, node a = node b → time (nodeDepth a) = time (nodeDepth b) →
    ∃ c, pathPrefix c a ∧ pathPrefix c b ∧
      time (nodeDepth c) = time (nodeDepth a) ∧ time (nodeDepth c) = time (nodeDepth b)
  terminals : ∀ i, node (spinNode i) = terminal i

private instance (a b : Fin 15) : Decidable (isChild a b) := by
  unfold isChild
  infer_instance

private instance (a b : Fin 15) : Decidable (pathPrefix a b) := by
  unfold pathPrefix
  infer_instance

set_option maxHeartbeats 2000000 in
private def strictPlan : Plan 3 6 where
  time := ![3, 2, 1, 0]
  height := ![0, 1, 2, 3, 3, 3, 3]
  parent := ![0, 0, 1, 2, 2, 1, 1]
  terminal := ![3, 4, 5, 6]
  node := ![0, 1, 1, 2, 2, 3, 2, 4, 1, 1, 5, 5, 1, 6, 6]
  timeAnti := by decide
  timeOne := rfl
  timeZero := rfl
  rootLevel := rfl
  rootParent := rfl
  parentEarlier := by decide
  ends := by decide
  continues := by decide
  occupied := by decide
  root := rfl
  location := by decide
  onto := by decide
  identity := by decide
  edge := by decide
  zeroOnly := by decide
  terminals := by decide

set_option maxHeartbeats 2000000 in
private def tiedPlan : Plan 2 5 where
  time := ![2, 1, 1, 0]
  height := ![0, 1, 2, 2, 2, 2]
  parent := ![0, 0, 1, 1, 1, 1]
  terminal := ![2, 3, 4, 5]
  node := ![0, 1, 1, 1, 1, 2, 1, 3, 1, 1, 1, 4, 1, 1, 5]
  timeAnti := by decide
  timeOne := rfl
  timeZero := rfl
  rootLevel := rfl
  rootParent := rfl
  parentEarlier := by decide
  ends := by decide
  continues := by decide
  occupied := by decide
  root := rfl
  location := by decide
  onto := by decide
  identity := by decide
  edge := by decide
  zeroOnly := by decide
  terminals := by decide

private def clampDepth (d : ℕ) : Fin 4 := ⟨min d 3, by omega⟩

private theorem clampDepth_mono : Monotone clampDepth := by
  intro a b h
  exact min_le_min_right 3 h

private def Plan.schedule {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level) (d : ℕ) : Level :=
  f (P.time (clampDepth d))

private def Plan.original {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1)
    (labels : Fin 4 ≃ SpinAddress protectedTree) : OriginalTree 4 where
  depth := 3
  tree := protectedTree
  level := P.schedule f
  schedule := ⟨fun _ _ h => hf.monotone (P.timeAnti _ _ (clampDepth_mono h)),
    by rw [Plan.schedule, show clampDepth 0 = 0 from rfl, P.timeOne, h1],
    by rw [Plan.schedule, show clampDepth 3 = 3 from rfl, P.timeZero, h0]⟩
  labels := labels

private def Plan.skeleton {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1)
    (labels : Fin 4 ≃ SpinAddress protectedTree) : MarkedSkeleton v 4 where
  level := f ∘ P.height
  parent := P.parent
  terminal := P.terminal ∘ spinLabels.symm ∘ labels
  rootLevel := (congrArg f P.rootLevel).trans h0
  rootParent := P.rootParent
  parentEarlier := fun i hi =>
    ⟨(P.parentEarlier i hi).1, hf (P.parentEarlier i hi).2⟩
  ends := fun a => (congrArg f (P.ends (spinLabels.symm (labels a)))).trans h1
  continues := by
    intro i hi
    rw [← h1] at hi
    exact P.continues i (hf.lt_iff_lt.mp hi)
  occupied := by
    intro i hi
    rw [← h1] at hi
    obtain ⟨a, ha⟩ := P.occupied i (hf.injective hi)
    exact ⟨labels.symm (spinLabels a), by simp [ha]⟩

private def nodeIndex (p : List FieldStep) : ℕ := (fieldPaths protectedTree).idxOf p

private theorem nodeIndex_path : ∀ a, nodeIndex (nodePath a) = a.val := by decide

private def Plan.point {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (p : List FieldStep) : TreeAddress v :=
  if h : nodeIndex p < 15 then
    let a : Fin 15 := ⟨nodeIndex p, h⟩
    (P.node a, f (P.time (nodeDepth a))) else (0, 0)

private theorem Plan.point_on_node {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (a : Fin 15) :
    P.point f (nodePath a) = (P.node a, f (P.time (nodeDepth a))) := by
  simp [Plan.point, nodeIndex_path, a.isLt]

private theorem Plan.schedule_at_node {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (a : Fin 15) : P.schedule f (nodeDepth a).val = f (P.time (nodeDepth a)) := by
  have h : clampDepth (nodeDepth a).val = nodeDepth a := Fin.ext (Nat.min_eq_left (by omega))
  rw [Plan.schedule, h]

private def Plan.contraction {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1)
    (labels : Fin 4 ≃ SpinAddress protectedTree) :
    FieldContraction (P.skeleton f hf h0 h1 labels) (P.original f hf h0 h1 labels) where
  point := P.point f
  root := by
    change P.point f (nodePath 0) = _
    rw [P.point_on_node, P.root, show nodeDepth 0 = 3 from rfl, P.timeZero, h0]
  location := by
    intro path j hj
    change fieldNodeDepth protectedTree path = some j at hj
    obtain ⟨a, rfl⟩ := nodePath_complete path j hj
    rw [nodeDepth_spec] at hj
    obtain rfl := Option.some.inj hj
    change legalAddress (P.skeleton f hf h0 h1 labels) (P.point f (nodePath a)) ∧
      (P.point f (nodePath a)).2 = P.schedule f (nodeDepth a).val
    rw [P.point_on_node, P.schedule_at_node]
    rcases P.location a with ha | ⟨ha, hb⟩
    · exact ⟨Or.inl (congrArg f ha), rfl⟩
    · exact ⟨Or.inr ⟨hf ha, hf hb⟩, rfl⟩
  onto := by
    intro i
    obtain ⟨a, ha, ht⟩ := P.onto i
    refine ⟨nodePath a, (nodeDepth a).val, nodeDepth_spec a, ?_⟩
    change P.point f (nodePath a) = (i, f (P.height i))
    rw [P.point_on_node, ha, ht]
  edge := by
    intro path s j j' hj hj'
    change fieldNodeDepth protectedTree path = some j at hj
    change fieldNodeDepth protectedTree (path ++ [s]) = some j' at hj'
    obtain ⟨a, ha⟩ := nodePath_complete path j hj
    obtain ⟨b, hb⟩ := nodePath_complete (path ++ [s]) j' hj'
    rw [← ha, nodeDepth_spec] at hj
    rw [← hb, nodeDepth_spec] at hj'
    obtain rfl := Option.some.inj hj
    obtain rfl := Option.some.inj hj'
    change (if P.schedule f (nodeDepth a).val = P.schedule f (nodeDepth b).val then
        P.point f (path ++ [s]) = P.point f path
      else samePositiveSegment (P.skeleton f hf h0 h1 labels) (P.point f path) (P.point f (path ++ [s])))
    have hc : isChild a b := by
      rw [← ha] at hb
      cases s
      · exact ⟨0, hb⟩
      · exact ⟨1, hb⟩
      · exact ⟨2, hb⟩
    rw [← hb, ← ha, P.point_on_node, P.point_on_node, P.schedule_at_node, P.schedule_at_node]
    by_cases he : P.time (nodeDepth a) = P.time (nodeDepth b)
    · rw [he, ite_eq_left rfl, P.identity a b hc he]
    · rw [ite_eq_right (fun h => he (hf.injective h))]
      obtain ⟨h, h' | ⟨ht, hr, hp⟩⟩ := P.edge a b hc he
      · exact ⟨hf h, Or.inl h'⟩
      · exact ⟨hf h, Or.inr ⟨congrArg f ht, hr, hp⟩⟩
  zeroOnly := by
    intro path path' j j' hj hj' h
    change fieldNodeDepth protectedTree path = some j at hj
    change fieldNodeDepth protectedTree path' = some j' at hj'
    obtain ⟨a, rfl⟩ := nodePath_complete path j hj
    obtain ⟨b, rfl⟩ := nodePath_complete path' j' hj'
    rw [nodeDepth_spec] at hj hj'
    obtain rfl := Option.some.inj hj
    obtain rfl := Option.some.inj hj'
    change P.point f (nodePath a) = P.point f (nodePath b) at h
    rw [P.point_on_node, P.point_on_node] at h
    obtain ⟨c, hc, hc', ht, ht'⟩ :=
      P.zeroOnly a b (congrArg Prod.fst h) (hf.injective (congrArg Prod.snd h))
    refine ⟨nodePath c, _, _, (nodeDepth c).val, hc, hc', nodeDepth_spec c, ?_, ?_⟩
    · change P.schedule f (nodeDepth c).val = P.schedule f (nodeDepth a).val
      rw [P.schedule_at_node, P.schedule_at_node, ht]
    · change P.schedule f (nodeDepth c).val = P.schedule f (nodeDepth b).val
      rw [P.schedule_at_node, P.schedule_at_node, ht']
  terminals := by
    intro a
    let i := spinLabels.symm (labels a)
    have hl : spinLabels i = labels a := spinLabels.apply_symm_apply _
    change P.point f (terminalNode protectedTree (labels a)) = (P.terminal i, 1)
    rw [← hl, ← spinNode_spec, P.point_on_node, P.terminals]
    congr 1
    have ht : ∀ j, nodeDepth (spinNode j) = 0 := by decide
    rw [ht, P.timeOne, h1]

private def Plan.history {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1)
    (labels : Fin 4 ≃ SpinAddress protectedTree)
    (key : Fin (v+1) → ℕ) (key_injective : Function.Injective key)
    (early late : Fin (v+1)) : HistoryTree 4 where
  original := P.original f hf h0 h1 labels
  vertices := v
  skeleton := P.skeleton f hf h0 h1 labels
  contraction := P.contraction f hf h0 h1 labels
  vertexKey := key
  vertexKeyInjective := key_injective
  nextMark := 2
  marks := [⟨0, none, early⟩, ⟨1, none, late⟩]
  marksNodup := by simp [HistoryMark.mk.injEq]
  marksBelow := by
    intro M hM
    rcases List.mem_cons.mp hM with rfl | hM
    · change (0 : ℕ) < 2; decide
    · obtain rfl := List.mem_singleton.mp hM
      change (1 : ℕ) < 2; decide
  marksNamed := by
    intro M hM N hN h
    simp at hM hN
    rcases hM with rfl | rfl <;> rcases hN with rfl | rfl <;> simp_all

private def strictLevels (p q : Level) : Fin 4 → Level := ![0, q, p, 1]
private def tiedLevels (q : Level) : Fin 3 → Level := ![0, q, 1]

private theorem strictLevels_mono {p q : Level} (hq : 0 < q) (hs : q < p) (hp : p < 1) :
    StrictMono (strictLevels p q) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [strictLevels] at hab ⊢ <;> order

private theorem tiedLevels_mono {q : Level} (hq : 0 < q) (hqu : q < 1) :
    StrictMono (tiedLevels q) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [tiedLevels] at hab ⊢ <;> order

private theorem strictSchedule_eq (p q : Level) :
    strictPlan.schedule (strictLevels p q) = protectedSchedule p q := by
  funext d
  match d with
  | 0 | 1 | 2 => rfl
  | d+3 =>
    have he : clampDepth (d+3) = 3 := Fin.ext (Nat.min_eq_right (by omega))
    rw [Plan.schedule, he]
    rfl

private theorem tiedSchedule_eq (q : Level) :
    tiedPlan.schedule (tiedLevels q) = protectedSchedule q q := by
  funext d
  match d with
  | 0 | 1 | 2 => rfl
  | d+3 =>
    have he : clampDepth (d+3) = 3 := Fin.ext (Nat.min_eq_right (by omega))
    rw [Plan.schedule, he]
    rfl

private def tiedKey : Fin 6 → ℕ := ![0, 1, 3, 4, 5, 6]

private theorem tiedKey_injective : Function.Injective tiedKey := by
  show ∀ a b : Fin 6, tiedKey a = tiedKey b → a = b
  decide

def labels : Fin 4 ≃ SpinAddress protectedTree := spinLabels

def strictHistory (labels : Fin 4 ≃ SpinAddress protectedTree)
    {p q : Level} (hq : 0 < q) (hs : q < p) (hp : p < 1) : HistoryTree 4 :=
  strictPlan.history (strictLevels p q) (strictLevels_mono hq hs hp) rfl rfl
    labels Fin.val Fin.val_injective 1 2

def tiedHistory (labels : Fin 4 ≃ SpinAddress protectedTree)
    {q : Level} (hq : 0 < q) (hu : q < 1) : HistoryTree 4 :=
  tiedPlan.history (tiedLevels q) (tiedLevels_mono hq hu) rfl rfl
    labels tiedKey tiedKey_injective 1 1

private def fusedVertex : Fin 7 → Fin 6 := ![0, 1, 1, 2, 3, 4, 5]

private theorem fusedVertex_onto : Function.Surjective fusedVertex := by
  show ∀ i, ∃ j, fusedVertex j = i
  decide

private theorem fusedVertex_identifies :
    ∀ i j, fusedVertex i = fusedVertex j →
      i = j ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by decide

private theorem fusedVertex_parent :
    ∀ i, i ≠ 2 → tiedPlan.parent (fusedVertex i) = fusedVertex (strictPlan.parent i) := by decide

private theorem fusedVertex_terminal :
    ∀ i, tiedPlan.terminal i = fusedVertex (strictPlan.terminal i) := by decide

def collapse (labels : Fin 4 ≃ SpinAddress protectedTree)
    {p q : Level} (hq : 0 < q) (hs : q < p) (hp : p < 1) :
    ExteriorCollapse p q (strictHistory labels hq hs hp) (tiedHistory labels hq (hs.trans hp)) where
  early := (1 : Fin 7)
  late := (2 : Fin 7)
  strict := hs
  earlyLevel := rfl
  lateLevel := rfl
  lateParent := rfl
  vertex := fusedVertex
  fuse := rfl
  onto := fusedVertex_onto
  identifies := fusedVertex_identifies
  keepLevel := by
    have h : ∀ i : Fin 7, tiedLevels q (tiedPlan.height (fusedVertex i)) =
        if i = (2 : Fin 7) then q else strictLevels p q (strictPlan.height i) := by
      intro i
      fin_cases i <;> rfl
    exact h
  root := rfl
  parent := fusedVertex_parent
  spin := Equiv.refl _
  terminals := fun i => fusedVertex_terminal (spinLabels.symm (labels i))
  marks := rfl
  nextMark := rfl

theorem collapse_spin (labels : Fin 4 ≃ SpinAddress protectedTree)
    {p q : Level} (hq : 0 < q) (hs : q < p) (hp : p < 1) (i : Fin 4) :
    (collapse labels hq hs hp).spin i = i := by
  unfold collapse
  rfl

theorem strictHistory_original (labels : Fin 4 ≃ SpinAddress protectedTree)
    {p q : Level} (hq : 0 < q) (hs : q < p) (hp : p < 1)
    (h : Antitone (protectedSchedule p q)) :
    (strictHistory labels hq hs hp).original =
      ⟨3, protectedTree, protectedSchedule p q, ⟨h, rfl, rfl⟩, labels⟩ := by
  change OriginalTree.mk 3 protectedTree (strictPlan.schedule (strictLevels p q)) _ labels = _
  congr 1
  exact strictSchedule_eq p q

theorem tiedHistory_original (labels : Fin 4 ≃ SpinAddress protectedTree)
    {q : Level} (hq : 0 < q) (hu : q < 1) (h : Antitone (protectedSchedule q q)) :
    (tiedHistory labels hq hu).original =
      ⟨3, protectedTree, protectedSchedule q q, ⟨h, rfl, rfl⟩, labels⟩ := by
  change OriginalTree.mk 3 protectedTree (tiedPlan.schedule (tiedLevels q)) _ labels = _
  congr 1
  exact tiedSchedule_eq q

theorem strictHistory_early (labels : Fin 4 ≃ SpinAddress protectedTree)
    {p q : Level} (hq : 0 < q) (hs : q < p) (hp : p < 1) :
    (strictHistory labels hq hs hp).contraction.point [advance] =
      ((collapse labels hq hs hp).early, q) := by
  change strictPlan.point (strictLevels p q) (nodePath 1) = ((1 : Fin 7), q)
  rw [Plan.point_on_node]
  rfl

theorem strictHistory_late (labels : Fin 4 ≃ SpinAddress protectedTree)
    {p q : Level} (hq : 0 < q) (hs : q < p) (hp : p < 1) :
    (strictHistory labels hq hs hp).contraction.point [advance, left, advance] =
      ((collapse labels hq hs hp).late, p) := by
  change strictPlan.point (strictLevels p q) (nodePath 3) = ((2 : Fin 7), p)
  rw [Plan.point_on_node]
  rfl

end ProtectedGenealogy

theorem protectedCollapseExistence : ProtectedCollapseExistenceStatement := by
  refine ⟨⟨ProtectedGenealogy.labels⟩, ?_⟩
  intro labels p q hq hs hp
  let H := ProtectedGenealogy.strictHistory labels hq hs hp
  let J := ProtectedGenealogy.tiedHistory labels hq (hs.trans hp)
  have hS := H.original.schedule.1
  have hT := J.original.schedule.1
  change Antitone (ProtectedGenealogy.strictPlan.schedule (ProtectedGenealogy.strictLevels p q)) at hS
  change Antitone (ProtectedGenealogy.tiedPlan.schedule (ProtectedGenealogy.tiedLevels q)) at hT
  rw [ProtectedGenealogy.strictSchedule_eq] at hS
  rw [ProtectedGenealogy.tiedSchedule_eq] at hT
  refine ⟨hS, hT, H, J, ProtectedGenealogy.strictHistory_original labels hq hs hp hS,
    ProtectedGenealogy.tiedHistory_original labels hq (hs.trans hp) hT,
    ProtectedGenealogy.collapse labels hq hs hp, ProtectedGenealogy.collapse_spin labels hq hs hp,
    rfl, ProtectedGenealogy.strictHistory_early labels hq hs hp,
    ProtectedGenealogy.strictHistory_late labels hq hs hp, rfl⟩

end SKUpper
