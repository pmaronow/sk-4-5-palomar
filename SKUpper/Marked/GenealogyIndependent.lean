module
public import SKUpper.Definitions.Grafts

public section
noncomputable section
open Set
namespace SKUpper

open FourPapersCommon FieldStep

namespace IndependentGenealogy

@[expose] def tree : FiniteTerminalGenealogy 2 :=
  .advance (.fork (.advance .leaf) (.advance .leaf))

@[expose] def schedule (q : Level) : ℕ → Level
  | 0 => 1
  | 1 => q
  | _ => 0

@[expose] def labels : Fin 2 ≃ SpinAddress tree :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finOneEquiv finOneEquiv)

private def allPaths : List (List FieldStep) :=
  [[], [advance], [advance,left], [advance,left,advance], [advance,right], [advance,right,advance]]

private def path (i : Fin 6) : List FieldStep := allPaths[i.val]'i.isLt
private def pathIndex (p : List FieldStep) : ℕ := allPaths.idxOf p
private def nodeDepth : Fin 6 → Fin 3 := ![2,1,1,0,1,0]

private theorem pathIndex_path : ∀ i, pathIndex (path i) = i.val := by decide

private theorem nodeDepth_spec : ∀ i, fieldNodeDepth tree (path i) = some (nodeDepth i).val := by decide

private theorem valid_path (p : List FieldStep) {d : ℕ} (h : fieldNodeDepth tree p = some d) :
    ∃ i, path i = p := by
  cases p with
  | nil => exact ⟨0, rfl⟩
  | cons a p =>
    cases a <;> simp only [tree, fieldNodeDepth, reduceCtorEq] at h
    case advance =>
      cases p with
      | nil => exact ⟨1, rfl⟩
      | cons b p =>
        cases b <;> simp only [fieldNodeDepth, reduceCtorEq] at h
        case left =>
          cases p with
          | nil => exact ⟨2, rfl⟩
          | cons c p =>
            cases c <;> simp only [fieldNodeDepth, reduceCtorEq] at h
            case advance =>
              cases p with
              | nil => exact ⟨3,rfl⟩
              | cons d p => simp [fieldNodeDepth] at h
        case right =>
          cases p with
          | nil => exact ⟨4, rfl⟩
          | cons c p =>
            cases c <;> simp only [fieldNodeDepth, reduceCtorEq] at h
            case advance =>
              cases p with
              | nil => exact ⟨5,rfl⟩
              | cons d p => simp [fieldNodeDepth] at h

private def spinNode : Fin 2 → Fin 6 := ![3,5]

private theorem spinNode_spec :
    ∀ i, path (spinNode i) = terminalNode tree (labels i) := by decide

private def child (i j : Fin 6) : Prop :=
  ∃ s : Fin 3, path j = path i ++ [![advance,left,right] s]

private instance (i j : Fin 6) : Decidable (child i j) := by
  unfold child
  infer_instance

private def extendsPath (i j : Fin 6) : Prop :=
  path j = path i ++ (path j).drop (path i).length

private instance (i j : Fin 6) : Decidable (extendsPath i j) := by
  unfold extendsPath
  infer_instance

private def parentAt {v : ℕ} (parent : Fin (v+1) → Fin (v+1)) (i : Fin (v+1)) :
    ℕ → Fin (v+1)
  | 0 => i
  | d+1 => parent (parentAt parent i d)

private def ancestor {v : ℕ} (parent : Fin (v+1) → Fin (v+1))
    (a i : Fin (v+1)) : Prop :=
  ∃ d : Fin (v+1), parentAt parent i d.val = a

private instance {v : ℕ} (parent : Fin (v+1) → Fin (v+1)) (a i : Fin (v+1)) :
    Decidable (ancestor parent a i) := by
  unfold ancestor
  infer_instance

private structure Plan (n v : ℕ) where
  time : Fin 3 → Fin (n+1)
  height : Fin (v+1) → Fin (n+1)
  parent : Fin (v+1) → Fin (v+1)
  terminal : Fin 2 → Fin (v+1)
  node : Fin 6 → Fin (v+1)
  split : Fin (v+1)
  timeAnti : Antitone time
  timeOne : time 0 = Fin.last n
  timeZero : time 2 = 0
  rootLevel : height 0 = 0
  rootParent : parent 0 = 0
  earlier : ∀ i, i ≠ 0 → parent i < i ∧ height (parent i) < height i
  ends : ∀ i, height (terminal i) = Fin.last n
  continues : ∀ i, height i < Fin.last n → ∃ j, j ≠ 0 ∧ parent j = i
  occupied : ∀ i, height i = Fin.last n → ∃ j, terminal j = i
  root : node 0 = 0
  location : ∀ i, time (nodeDepth i) = height (node i)
  onto : ∀ i, ∃ j, node j = i
  identity : ∀ i j, child i j → time (nodeDepth i) = time (nodeDepth j) → node i = node j
  positive : ∀ i j, child i j → time (nodeDepth i) ≠ time (nodeDepth j) →
    time (nodeDepth i) < time (nodeDepth j) ∧ node j ≠ 0 ∧ parent (node j) = node i
  cluster : ∀ i j, node i = node j → ∃ h, extendsPath h i ∧ extendsPath h j ∧ node h = node i
  terminals : ∀ i, node (spinNode i) = terminal i
  splitTime : height split = time 1
  splitNode : node 1 = split
  vertices : ∀ i, i = 0 ∨ i = split ∨ i = terminal 0 ∨ i = terminal 1
  meet : (terminal 0 = terminal 1 ∧ height split = Fin.last n) ∨
    (terminal 0 ≠ terminal 1 ∧ ¬ ancestor parent (terminal 0) (terminal 1) ∧
      ¬ ancestor parent (terminal 1) (terminal 0) ∧
      ancestor parent split (terminal 0) ∧ ancestor parent split (terminal 1) ∧
      ∀ i, ancestor parent i (terminal 0) → ancestor parent i (terminal 1) → height i ≤ height split)

private theorem antitone_of_checked {n : ℕ} (t : Fin 3 → Fin (n+1))
    (h : ∀ a b, a ≤ b → t b ≤ t a) : Antitone t := fun _ _ hab => h _ _ hab

set_option maxHeartbeats 1000000 in
private def rootPlan : Plan 1 2 where
  time := ![1,0,0]
  height := ![0,1,1]
  parent := ![0,0,0]
  terminal := ![1,2]
  node := ![0,0,0,1,0,2]
  split := 0
  timeAnti := antitone_of_checked _ (by decide)
  timeOne := rfl
  timeZero := rfl
  rootLevel := rfl
  rootParent := rfl
  earlier := by decide
  ends := by decide
  continues := by decide
  occupied := by decide
  root := rfl
  location := by decide
  onto := by decide
  identity := by decide
  positive := by decide
  cluster := by decide
  terminals := by decide
  splitTime := rfl
  splitNode := rfl
  vertices := by decide
  meet := by decide

set_option maxHeartbeats 1000000 in
private def interiorPlan : Plan 2 3 where
  time := ![2,1,0]
  height := ![0,1,2,2]
  parent := ![0,0,1,1]
  terminal := ![2,3]
  node := ![0,1,1,2,1,3]
  split := 1
  timeAnti := antitone_of_checked _ (by decide)
  timeOne := rfl
  timeZero := rfl
  rootLevel := rfl
  rootParent := rfl
  earlier := by decide
  ends := by decide
  continues := by decide
  occupied := by decide
  root := rfl
  location := by decide
  onto := by decide
  identity := by decide
  positive := by decide
  cluster := by decide
  terminals := by decide
  splitTime := rfl
  splitNode := rfl
  vertices := by decide
  meet := by decide

set_option maxHeartbeats 1000000 in
private def terminalPlan : Plan 1 1 where
  time := ![1,1,0]
  height := ![0,1]
  parent := ![0,0]
  terminal := ![1,1]
  node := ![0,1,1,1,1,1]
  split := 1
  timeAnti := antitone_of_checked _ (by decide)
  timeOne := rfl
  timeZero := rfl
  rootLevel := rfl
  rootParent := rfl
  earlier := by decide
  ends := by decide
  continues := by decide
  occupied := by decide
  root := rfl
  location := by decide
  onto := by decide
  identity := by decide
  positive := by decide
  cluster := by decide
  terminals := by decide
  splitTime := rfl
  splitNode := rfl
  vertices := by decide
  meet := by decide

private def clampDepth (j : ℕ) : Fin 3 := ⟨min j 2, by omega⟩

private theorem clampDepth_mono : Monotone clampDepth := fun _ _ h => min_le_min_right 2 h

private def Plan.original {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1) : OriginalTree 2 where
  depth := 2
  tree := tree
  level := f ∘ P.time ∘ clampDepth
  schedule := ⟨fun _ _ h => hf.monotone (P.timeAnti (clampDepth_mono h)), by
    dsimp only [Function.comp_apply]
    rw [show clampDepth 0 = 0 from rfl, P.timeOne, h1], by
    dsimp only [Function.comp_apply]
    rw [show clampDepth 2 = 2 from rfl, P.timeZero, h0]⟩
  labels := labels

private def Plan.skeleton {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1) : MarkedSkeleton v 2 where
  level := f ∘ P.height
  parent := P.parent
  terminal := P.terminal
  rootLevel := (congrArg f P.rootLevel).trans h0
  rootParent := P.rootParent
  parentEarlier := fun i hi => ⟨(P.earlier i hi).1, hf (P.earlier i hi).2⟩
  ends := fun i => (congrArg f (P.ends i)).trans h1
  continues := by
    intro i hi
    rw [← h1] at hi
    exact P.continues i (hf.lt_iff_lt.mp hi)
  occupied := by
    intro i hi
    rw [← h1] at hi
    exact P.occupied i (hf.injective hi)

private def Plan.point {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (p : List FieldStep) : TreeAddress v :=
  if h : pathIndex p < 6 then
    let i := P.node ⟨pathIndex p, h⟩
    (i, f (P.height i))
  else (0, 0)

private theorem Plan.point_path {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (i : Fin 6) : P.point f (path i) = (P.node i, f (P.height (P.node i))) := by
  simp [Plan.point, pathIndex_path, i.isLt]

private theorem Plan.level_path {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1) (i : Fin 6) :
    (P.original f hf h0 h1).level (nodeDepth i).val = f (P.height (P.node i)) := by
  have hd : clampDepth (nodeDepth i).val = nodeDepth i := Fin.ext (Nat.min_eq_left (by omega))
  change f (P.time (clampDepth (nodeDepth i).val)) = _
  rw [hd, P.location]

private def Plan.contraction {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1) :
    FieldContraction (P.skeleton f hf h0 h1) (P.original f hf h0 h1) where
  point := P.point f
  root := by
    change P.point f (path 0) = _
    rw [P.point_path, P.root, P.rootLevel, h0]
  location := by
    intro p d hd
    change fieldNodeDepth tree p = some d at hd
    obtain ⟨i, rfl⟩ := valid_path p hd
    rw [nodeDepth_spec] at hd
    obtain rfl := Option.some.inj hd
    rw [P.point_path, P.level_path]
    exact ⟨Or.inl rfl, rfl⟩
  onto := by
    intro i
    obtain ⟨j, hj⟩ := P.onto i
    refine ⟨path j, (nodeDepth j).val, nodeDepth_spec j, ?_⟩
    rw [P.point_path, hj]
    rfl
  edge := by
    intro p step d e hd he
    change fieldNodeDepth tree p = some d at hd
    change fieldNodeDepth tree (p ++ [step]) = some e at he
    obtain ⟨i, hi⟩ := valid_path p hd
    obtain ⟨j, hj⟩ := valid_path (p ++ [step]) he
    rw [← hi, nodeDepth_spec] at hd
    rw [← hj, nodeDepth_spec] at he
    obtain rfl := Option.some.inj hd
    obtain rfl := Option.some.inj he
    have hc : child i j := by
      rw [← hi] at hj
      cases step
      · exact ⟨0, hj⟩
      · exact ⟨1, hj⟩
      · exact ⟨2, hj⟩
    rw [← hj, ← hi, P.point_path, P.point_path, P.level_path, P.level_path, ← P.location, ← P.location]
    by_cases hh : P.time (nodeDepth i) = P.time (nodeDepth j)
    · rw [ite_eq_left (congrArg f hh), P.identity i j hc hh, hh]
    · rw [ite_eq_right (fun h => hh (hf.injective h))]
      obtain ⟨ht, hr, hp⟩ := P.positive i j hc hh
      exact ⟨hf ht, Or.inr ⟨congrArg f (P.location i), hr, hp⟩⟩
  zeroOnly := by
    intro p r d e hd he hh
    change fieldNodeDepth tree p = some d at hd
    change fieldNodeDepth tree r = some e at he
    obtain ⟨i, rfl⟩ := valid_path p hd
    obtain ⟨j, rfl⟩ := valid_path r he
    rw [nodeDepth_spec] at hd he
    obtain rfl := Option.some.inj hd
    obtain rfl := Option.some.inj he
    change P.point f (path i) = P.point f (path j) at hh
    rw [P.point_path, P.point_path] at hh
    have hij : P.node i = P.node j := congrArg Prod.fst hh
    obtain ⟨t, ht, ht', hti⟩ := P.cluster i j hij
    refine ⟨path t, _, _, (nodeDepth t).val, ht, ht', nodeDepth_spec t, ?_, ?_⟩
    · rw [P.level_path, P.level_path, hti]
    · rw [P.level_path, P.level_path, hti, hij]
  terminals := by
    intro i
    change P.point f (terminalNode tree (labels i)) = (P.terminal i, 1)
    rw [← spinNode_spec, P.point_path, P.terminals, P.ends, h1]

private def Plan.history {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1) (rank : ℝ) : HistoryTree 2 where
  original := P.original f hf h0 h1
  vertices := v
  skeleton := P.skeleton f hf h0 h1
  contraction := P.contraction f hf h0 h1
  vertexKey := Fin.val
  vertexKeyInjective := Fin.val_injective
  nextMark := 1
  marks := [⟨0, some rank, P.split⟩]
  marksNodup := List.nodup_singleton _
  marksBelow := by
    intro M hM
    obtain rfl := List.mem_singleton.mp hM
    exact Nat.zero_lt_succ 0
  marksNamed := by
    intro M hM N hN _
    rw [List.mem_singleton.mp hM, List.mem_singleton.mp hN]

private theorem ancestor_iff {v k : ℕ} (T : MarkedSkeleton v k)
    (a i : Fin (v+1)) : onAncestry T a i ↔ ancestor T.parent a i := by
  have he (d : ℕ) : ascend T i d = parentAt T.parent i d := by
    induction d with
    | zero => rfl
    | succ d ih => simp only [ascend, parentAt, ih]
  constructor
  · rintro ⟨d, hd, ha⟩
    exact ⟨⟨d, by omega⟩, (he d).symm.trans ha⟩
  · rintro ⟨d, hd⟩
    exact ⟨d.val, by have := d.isLt; omega, (he d.val).trans hd⟩

private theorem Plan.meet_level {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1) :
    addressMeet (P.skeleton f hf h0 h1) (P.terminal 0, 1) (P.terminal 1, 1) =
      f (P.height P.split) := by
  unfold addressMeet
  rcases P.meet with ⟨he, hh⟩ | ⟨hne, h01, h10, h0a, h1a, hmax⟩
  · simp [he, hh, h1]
  · have h01' : ¬ onAncestry (P.skeleton f hf h0 h1) (P.terminal 0) (P.terminal 1) :=
      fun h => h01 ((ancestor_iff _ _ _).mp h)
    have h10' : ¬ onAncestry (P.skeleton f hf h0 h1) (P.terminal 1) (P.terminal 0) :=
      fun h => h10 ((ancestor_iff _ _ _).mp h)
    simp only [hne, h01', h10', ite_false]
    have hgreat : IsGreatest
        {r : ℝ | ∃ i, onAncestry (P.skeleton f hf h0 h1) i (P.terminal 0) ∧
          onAncestry (P.skeleton f hf h0 h1) i (P.terminal 1) ∧
          r = (f (P.height i) : ℝ)} (f (P.height P.split) : ℝ) := by
      refine ⟨⟨P.split, (ancestor_iff _ _ _).mpr h0a, (ancestor_iff _ _ _).mpr h1a, rfl⟩, ?_⟩
      rintro r ⟨i, hi, hj, rfl⟩
      exact hf.monotone (hmax i ((ancestor_iff _ _ _).mp hi) ((ancestor_iff _ _ _).mp hj))
    change projIcc 0 1 _ (sSup {r : ℝ | ∃ i,
      onAncestry (P.skeleton f hf h0 h1) i (P.terminal 0) ∧
      onAncestry (P.skeleton f hf h0 h1) i (P.terminal 1) ∧ r = (f (P.height i) : ℝ)}) = _
    rw [hgreat.csSup_eq, projIcc_of_mem _ (f (P.height P.split)).property]

structure Pair (q : Level) (rank : ℝ) where
  history : HistoryTree 2
  split : Fin (history.vertices+1)
  level : history.skeleton.level split = q
  meet : addressMeet history.skeleton (history.skeleton.terminal 0, 1)
    (history.skeleton.terminal 1, 1) = q
  vertices : ∀ i, i = 0 ∨ i = split ∨ i = history.skeleton.terminal 0 ∨ i = history.skeleton.terminal 1
  nextMark : history.nextMark = 1
  marks : history.marks = [⟨0, some rank, split⟩]
  native : ∃ h : Antitone (schedule q),
    history.original = ⟨2, tree, schedule q, ⟨h, rfl, rfl⟩, labels⟩
  markedNode : history.contraction.point [advance] = (split, q)

private def Plan.pair {n v : ℕ} (P : Plan n v) (f : Fin (n+1) → Level)
    (hf : StrictMono f) (h0 : f 0 = 0) (h1 : f (Fin.last n) = 1) (rank : ℝ) :
    Pair (f (P.height P.split)) rank where
  history := P.history f hf h0 h1 rank
  split := P.split
  level := rfl
  meet := P.meet_level f hf h0 h1
  vertices := P.vertices
  nextMark := rfl
  marks := rfl
  native := by
    have he : (P.original f hf h0 h1).level = schedule (f (P.height P.split)) := by
      funext d
      change f (P.time (clampDepth d)) = schedule (f (P.height P.split)) d
      match d with
      | 0 => rw [show clampDepth 0 = 0 from rfl, P.timeOne, h1]; rfl
      | 1 => rw [show clampDepth 1 = 1 from rfl, P.splitTime]; rfl
      | d+2 =>
        have hd : clampDepth (d+2) = 2 := Fin.ext (Nat.min_eq_right (by omega))
        rw [hd, P.timeZero, h0]
        rfl
    have ha := (P.original f hf h0 h1).schedule.1
    rw [he] at ha
    refine ⟨ha, ?_⟩
    change OriginalTree.mk 2 tree _ _ labels = _
    congr 1
  markedNode := by
    change P.point f (path 1) = (P.split, f (P.height P.split))
    rw [P.point_path, P.splitNode]

private def endpointLevels : Fin 2 → Level := ![0,1]

private theorem endpointLevels_mono : StrictMono endpointLevels := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [endpointLevels] at hab ⊢

private def interiorLevels (q : Level) : Fin 3 → Level := ![0,q,1]

private theorem interiorLevels_mono {q : Level} (h0 : 0 < q) (h1 : q < 1) :
    StrictMono (interiorLevels q) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp [interiorLevels] at hab ⊢ <;> order

def pair (q : Level) (rank : ℝ) : Pair q rank := by
  by_cases h0 : q = 0
  · subst q
    exact rootPlan.pair endpointLevels endpointLevels_mono rfl rfl rank
  by_cases h1 : q = 1
  · subst q
    exact terminalPlan.pair endpointLevels endpointLevels_mono rfl rfl rank
  have hq0 : 0 < q := lt_of_le_of_ne (show (0 : ℝ) ≤ q from q.property.1) (Ne.symm h0)
  have hq1 : q < 1 := lt_of_le_of_ne (show (q : ℝ) ≤ 1 from q.property.2) h1
  exact interiorPlan.pair (interiorLevels q) (interiorLevels_mono hq0 hq1) rfl rfl rank

end IndependentGenealogy

def independentPairHistory (D : Trial) (w : ℝ) : HistoryTree 2 :=
  (IndependentGenealogy.pair (freeQuantile D w) w).history

theorem independentPairGeometry (D : Trial) (w : ℝ) :
    let J := independentPairHistory D w
    ∃ z, J.skeleton.level z = freeQuantile D w ∧
      addressMeet J.skeleton (J.skeleton.terminal 0, 1) (J.skeleton.terminal 1, 1) = freeQuantile D w ∧
      (∀ i, i = 0 ∨ i = z ∨ i = J.skeleton.terminal 0 ∨ i = J.skeleton.terminal 1) ∧
      J.nextMark = 1 ∧ J.marks = [⟨0, some w, z⟩] := by
  let P := IndependentGenealogy.pair (freeQuantile D w) w
  exact ⟨P.split, P.level, P.meet, P.vertices, P.nextMark, P.marks⟩

end SKUpper
