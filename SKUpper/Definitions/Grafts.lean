module
public import SKUpper.Definitions.Observables
public import FourPapersCommon.FiniteObservationTreePairPruning

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

abbrev SpinAddress {j : ℕ} (T : FiniteTerminalGenealogy j) := ObservationLeaf T

abbrev spinAt {E S : Type} {j : ℕ} {T : FiniteTerminalGenealogy j}
    (a : SpinAddress T) := observationLeafSpin (E := E) (S := S) T a

def meetLevel (q : ℕ → Level) {j : ℕ} {T : FiniteTerminalGenealogy j}
    (a b : SpinAddress T) := q (observationCommonLevel T a b)

structure Graft (k : ℕ) where
  depth : ℕ
  tree : FiniteTerminalGenealogy depth
  level : ℕ → Level
  schedule : Antitone level ∧ level 0 = 1 ∧ level depth = 0
  original : Fin k → SpinAddress tree
  injective : Function.Injective original
  first : SpinAddress tree
  second : SpinAddress tree
  distinct : first ≠ second
  complete : ∀ a : SpinAddress tree, (∃ i, original i = a) ∨ a = first ∨ a = second

def graftValue {k : ℕ} (D : Trial) (ζ : Fin 2 → Level) (color : Fin 2) (A : Graft k)
    (P : (Fin k → Configuration ((D.N-1)+2)) → ℝ) : ℝ :=
  let n := D.N-1
  let R := twoProbeRow D ζ
  let l := meetLevel A.level (T := A.tree) A.first A.second
  ∫ y, let σ := fun a : SpinAddress A.tree =>
           spinAt (T := A.tree) (E := VectorBrownianSample (n+2)) (S := Configuration (n+2)) a y.2
       let left := σ A.first
       let right := σ A.second
       let site : Fin (n+2) := ⟨n+color.val,by omega⟩
       P (fun i => σ (A.original i)) *
         (Paper.spinSign (left site)*Paper.spinSign (right site)) *
         (overlap n (fun i => left ⟨i.val,by omega⟩) (fun i => right ⟨i.val,by omega⟩) -
           extendedMean D l)
     ∂rawLaw R A.level A.tree

structure GraftFamily (v k : ℕ) where
  oldPair : (i j : Fin k) → i ≠ j → Graft k
  oldFresh : Fin k → (Fin (v+1) × Level) → Graft k
  separate : (Fin (v+1) × Level) → (Fin (v+1) × Level) → Graft k
  same : (Fin (v+1) × Level) → Graft k
  branch : (Fin (v+1) × Level) → Level → Graft k
  independent : Level → Graft 0

def GraftIncidence {v k : ℕ} (T : MarkedSkeleton v k) (F : GraftFamily v k)
    (oldMeet : Fin k → Fin k → Level)
    (atOld : (Fin (v+1) × Level) → Fin k → Level)
    (atPair : (Fin (v+1) × Level) → (Fin (v+1) × Level) → Level) : Prop :=
  let legal := fun b : Fin (v+1) × Level =>
    b.2 = T.level b.1 ∨ (T.level (T.parent b.1) < b.2 ∧ b.2 < T.level b.1)
  let preserves := fun G : Graft k => ∀ i j, meetLevel G.level (T := G.tree) (G.original i) (G.original j) = oldMeet i j
  let newAt := fun (G : Graft k) (s : SpinAddress G.tree) (b : Fin (v+1) × Level) =>
    (∀ i, s ≠ G.original i) ∧ ∀ i, meetLevel G.level (T := G.tree) s (G.original i) = atOld b i
  (∀ i j h, let G := F.oldPair i j h
    preserves G ∧ G.first = G.original i ∧ G.second = G.original j) ∧
  (∀ i b, legal b → let G := F.oldFresh i b
    preserves G ∧ G.first = G.original i ∧ newAt G G.second b) ∧
  (∀ b c, legal b → legal c → let G := F.separate b c
    preserves G ∧ newAt G G.first b ∧ newAt G G.second c ∧
      meetLevel G.level (T := G.tree) G.first G.second = atPair b c) ∧
  (∀ b, legal b → let G := F.same b
    preserves G ∧ newAt G G.first b ∧ newAt G G.second b ∧ meetLevel G.level (T := G.tree) G.first G.second = b.2) ∧
  (∀ b z, legal b → b.2 < z → let G := F.branch b z
    preserves G ∧ newAt G G.first b ∧ newAt G G.second b ∧ meetLevel G.level (T := G.tree) G.first G.second = z) ∧
  ∀ z, let G := F.independent z
    meetLevel G.level (T := G.tree) G.first G.second = z

def realizedTests {v k : ℕ} (D : Trial) (ζ : Fin 2 → Level) (color : Fin 2)
    (H : GraftFamily v k) (P : (Fin k → Configuration ((D.N-1)+2)) → ℝ)
    (oldMean : ℝ) : SourceTests v k :=
  let value := fun G => graftValue D ζ color G P
  { oldPair := fun i j => if h : i ≠ j then value (H.oldPair i j h) else 0
    oldFresh := fun i b => value (H.oldFresh i b)
    separate := fun b c => value (H.separate b c)
    same := fun b => value (H.same b)
    branch := fun b z => value (H.branch b z)
    independent := fun z => oldMean * graftValue D ζ color (H.independent z) (fun _ => 1) }

def SourceIntegrable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (F : SourceTests v k) : Prop :=
  let ω := addressMeasure D T
  (∀ i, Integrable (F.oldFresh i) ω) ∧ Integrable (Function.uncurry F.separate) (ω.prod ω) ∧
    Integrable (fun a => cdf D a.2 * F.same a) ω ∧
    Integrable (fun z : (Fin (v+1) × Level) × Level =>
      if z.1.2 < z.2 then F.branch z.1 z.2 else 0) (ω.prod (freeMeasure D)) ∧
    Integrable F.independent (freeMeasure D)

structure OriginalTree (k : ℕ) where
  depth : ℕ
  tree : FiniteTerminalGenealogy depth
  level : ℕ → Level
  schedule : Antitone level ∧ level 0 = 1 ∧ level depth = 0
  labels : Fin k ≃ SpinAddress tree

def originalTestValue {k : ℕ} (D : Trial) (ζ : Fin 2 → Level) (G : OriginalTree k)
    (P : (Fin k → Configuration ((D.N-1)+2)) → ℝ) :=
  ∫ y, P (fun i => spinAt (T := G.tree) (E := VectorBrownianSample ((D.N-1)+2))
    (S := Configuration ((D.N-1)+2)) (G.labels i) y.2)
    ∂rawLaw (twoProbeRow D ζ) G.level G.tree

def ascend {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) : ℕ → Fin (v+1)
  | 0 => i
  | h+1 => T.parent (ascend T i h)

def onAncestry {v k : ℕ} (T : MarkedSkeleton v k) (a i : Fin (v+1)) :=
  ∃ h ≤ v, ascend T i h = a

def addressMeet {v k : ℕ} (T : MarkedSkeleton v k) (b c : Fin (v+1) × Level) : Level :=
  if b.1 = c.1 then min b.2 c.2
  else if onAncestry T b.1 c.1 then b.2
  else if onAncestry T c.1 b.1 then c.2
  else projIcc 0 1 (by norm_num) (sSup {r : ℝ | ∃ i, onAncestry T i b.1 ∧
    onAncestry T i c.1 ∧ r = (T.level i : ℝ)})

def SameTerminalMeets {v k : ℕ} (T : MarkedSkeleton v k) (G : OriginalTree k) : Prop :=
  ∀ i j, meetLevel G.level (T := G.tree) (G.labels i) (G.labels j) =
    addressMeet T (T.terminal i, 1) (T.terminal j, 1)

inductive FieldStep where
  | advance | left | right
  deriving DecidableEq

def fieldNodeDepth {j : ℕ} (T : FiniteTerminalGenealogy j) (path : List FieldStep) : Option ℕ :=
  match T, path with
  | _, [] => some j
  | .advance U, .advance :: rest => fieldNodeDepth U rest
  | .fork U _, .left :: rest => fieldNodeDepth U rest
  | .fork _ U, .right :: rest => fieldNodeDepth U rest
  | _, _ => none
termination_by structural T

def terminalNode {j : ℕ} (T : FiniteTerminalGenealogy j) : SpinAddress T → List FieldStep :=
  match T with
  | .leaf => fun _ => []
  | .advance U => fun b => .advance :: terminalNode U b
  | .fork U V => Sum.elim
      (fun b => .left :: terminalNode U b)
      (fun b => .right :: terminalNode V b)
termination_by structural T

abbrev TreeAddress (v : ℕ) := Fin (v+1) × Level

def legalAddress {v k : ℕ} (T : MarkedSkeleton v k) (a : TreeAddress v) : Prop :=
  a.2 = T.level a.1 ∨ a.2 ∈ Ioo (T.level (T.parent a.1)) (T.level a.1)

def samePositiveSegment {v k : ℕ} (T : MarkedSkeleton v k) (a b : TreeAddress v) : Prop :=
  a.2 < b.2 ∧ (a.1 = b.1 ∨ a.2 = T.level a.1 ∧ b.1 ≠ 0 ∧ T.parent b.1 = a.1)

structure FieldContraction {v k : ℕ} (T : MarkedSkeleton v k) (G : OriginalTree k) where
  point : List FieldStep → TreeAddress v
  root : point [] = (0, 0)
  location : ∀ path j, fieldNodeDepth G.tree path = some j →
    legalAddress T (point path) ∧ (point path).2 = G.level j
  onto : ∀ i, ∃ path j, fieldNodeDepth G.tree path = some j ∧ point path = (i, T.level i)
  edge : ∀ path step j j', fieldNodeDepth G.tree path = some j →
    fieldNodeDepth G.tree (path ++ [step]) = some j' →
    (if G.level j = G.level j' then point (path ++ [step]) = point path
     else samePositiveSegment T (point path) (point (path ++ [step])))
  zeroOnly : ∀ path path' j j', fieldNodeDepth G.tree path = some j →
    fieldNodeDepth G.tree path' = some j' → point path = point path' →
    ∃ common a b d, path = common ++ a ∧ path' = common ++ b ∧
      fieldNodeDepth G.tree common = some d ∧ G.level d = G.level j ∧ G.level d = G.level j'
  terminals : ∀ i, point (terminalNode G.tree (G.labels i)) = (T.terminal i, 1)

def SameOriginal {v k : ℕ} (T : MarkedSkeleton v k) (G : OriginalTree k) : Prop :=
  Nonempty (FieldContraction T G)

structure HistoryMark (v : ℕ) where
  name : ℕ
  rank : Option ℝ
  vertex : Fin (v+1)

structure HistoryTree (k : ℕ) where
  original : OriginalTree k
  vertices : ℕ
  skeleton : MarkedSkeleton vertices k
  contraction : FieldContraction skeleton original
  vertexKey : Fin (vertices+1) → ℕ
  vertexKeyInjective : Function.Injective vertexKey
  nextMark : ℕ
  marks : List (HistoryMark vertices)
  marksNodup : marks.Nodup
  marksBelow : ∀ M ∈ marks, M.name < nextMark
  marksNamed : ∀ M ∈ marks, ∀ N ∈ marks, M.name = N.name → M = N

abbrev AddressChoice (v : ℕ) := Fin (v+1) ⊕ (Fin (v+1) × ℝ)

def choiceAddress {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) :
    AddressChoice v → TreeAddress v
  | .inl i => (i, T.level i)
  | .inr (i,w) => (i, freeQuantile D w)

def legalChoice {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) : AddressChoice v → Prop
  | .inl _ => True
  | .inr (i,w) => w ∈ Ioo 0 (1-D.s) ∧ legalAddress T (i, freeQuantile D w)

def addressRankMeasure {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) : Measure (AddressChoice v) :=
  ∑ i : Fin (v+1),
    (ENNReal.ofReal (((outgoingCount T i : ℝ)-1) * cdf D (T.level i)) • Measure.dirac (.inl i) +
     ((freeRanks D.s).restrict {w | legalAddress T (i, freeQuantile D w)}).map (fun w => .inr (i,w)))

def AddressRankMeasureStatement : Prop := ∀ (D : Trial) (v k : ℕ) (T : MarkedSkeleton v k),
  0 < k → Measurable (choiceAddress D T) ∧
  (∀ᵐ b ∂addressRankMeasure D T, legalChoice D T b) ∧
  (addressRankMeasure D T).map (choiceAddress D T) = addressMeasure D T

structure KeepsHistory {k l : ℕ} (H : HistoryTree k) (J : HistoryTree l) where
  spin : Fin k → Fin l
  spin_injective : Function.Injective spin
  vertex : Fin (H.vertices+1) → Fin (J.vertices+1)
  vertex_key : ∀ i, J.vertexKey (vertex i) = H.vertexKey i
  point : TreeAddress H.vertices → TreeAddress J.vertices
  point_injective : ∀ a b, legalAddress H.skeleton a → legalAddress H.skeleton b →
    point a = point b → a = b
  keep_vertex : ∀ i, point (i, H.skeleton.level i) = (vertex i, J.skeleton.level (vertex i))
  same_time : ∀ a, legalAddress H.skeleton a → (point a).2 = a.2
  legality : ∀ a, legalAddress H.skeleton a → legalAddress J.skeleton (point a)
  ancestry : ∀ a b, legalAddress H.skeleton a → legalAddress H.skeleton b →
    addressMeet J.skeleton (point a) (point b) = addressMeet H.skeleton a b
  terminals : ∀ i, vertex (H.skeleton.terminal i) = J.skeleton.terminal (spin i)

structure AddressedAppend {k : ℕ} (H : HistoryTree k) where
  arity : ℕ
  after : HistoryTree arity
  keep : KeepsHistory H after
  first : Fin arity
  second : Fin arity
  distinct : first ≠ second
  exhaustive : ∀ i, (∃ j, keep.spin j = i) ∨ i = first ∨ i = second

def addressedGraft {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H) : Graft k where
  depth := A.after.original.depth
  tree := A.after.original.tree
  level := A.after.original.level
  schedule := A.after.original.schedule
  original := fun i => A.after.original.labels (A.keep.spin i)
  injective := A.after.original.labels.injective.comp A.keep.spin_injective
  first := A.after.original.labels A.first
  second := A.after.original.labels A.second
  distinct := fun h => A.distinct (A.after.original.labels.injective h)
  complete := by
    intro a
    obtain ⟨i, rfl⟩ := A.after.original.labels.surjective a
    rcases A.exhaustive i with ⟨j, rfl⟩ | rfl | rfl
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

def pairGraft (G : OriginalTree 2) : Graft 0 where
  depth := G.depth
  tree := G.tree
  level := G.level
  schedule := G.schedule
  original := fun i => Fin.elim0 i
  injective := by intro i; exact Fin.elim0 i
  first := G.labels 0
  second := G.labels 1
  distinct := fun h => by have e := G.labels.injective h; omega
  complete := by
    intro a
    obtain ⟨i, rfl⟩ := G.labels.surjective a
    by_cases h : i = 0
    · exact Or.inr (Or.inl (congrArg G.labels h))
    · have hi : i = 1 := by omega
      exact Or.inr (Or.inr (congrArg G.labels hi))

structure AddressedSource (D : Trial) {k : ℕ} (H : HistoryTree k) where
  oldPair : (i j : Fin k) → i ≠ j → AddressedAppend H
  oldFresh : Fin k → AddressChoice H.vertices → AddressedAppend H
  separate : AddressChoice H.vertices → AddressChoice H.vertices → AddressedAppend H
  same : AddressChoice H.vertices → AddressedAppend H
  branch : AddressChoice H.vertices → ℝ → AddressedAppend H
  independent : ℝ → HistoryTree 2

def Located {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (b : TreeAddress H.vertices) (i : Fin (A.after.vertices+1)) : Prop :=
  A.keep.point b = (i, A.after.skeleton.level i)

def OutsideOld {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (i : Fin (A.after.vertices+1)) : Prop :=
  ∀ b, legalAddress H.skeleton b → ¬ Located A b i

def FreshExit {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (i : Fin (A.after.vertices+1)) (l : Fin A.arity) : Prop :=
  (∀ j, A.keep.spin j ≠ l) ∧
  let t := A.after.skeleton.terminal l
  if A.after.skeleton.level i = 1 then t = i
  else t ≠ 0 ∧ A.after.skeleton.parent t = i ∧ OutsideOld A t

def OnlyAppendVertices {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (attachments : List (TreeAddress H.vertices)) (extra : List (Fin (A.after.vertices+1))) : Prop :=
  ∀ i, (∃ j, A.keep.vertex j = i) ∨ (∃ b ∈ attachments, Located A b i) ∨ i ∈ extra

def DistinctExitFields {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (i j : Fin (A.after.vertices+1)) : Prop :=
  A.after.skeleton.terminal A.first = A.after.skeleton.terminal A.second →
    i = j ∧ A.after.skeleton.level i = 1

def newChoiceMark {v v' : ℕ} (name : ℕ) (i : Fin (v'+1)) :
    AddressChoice v → List (HistoryMark v')
  | .inl _ => []
  | .inr (_,w) => [⟨name, some w, i⟩]

def AppendMarks {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    (extra : List (HistoryMark A.after.vertices)) : Prop :=
  A.after.nextMark = H.nextMark + 2 ∧
  A.after.marks = (H.marks.map (fun m => ⟨m.name, m.rank, A.keep.vertex m.vertex⟩)) ++ extra

def CanonicalAppendGeometry {k : ℕ} {H : HistoryTree k} {D : Trial}
    (A : AddressedSource D H) : Prop :=
  let T := H.skeleton
  let addr := choiceAddress D T
  let legal := legalChoice D T
  let n := H.nextMark
  (∀ i j h, let B := A.oldPair i j h
    B.first = B.keep.spin i ∧ B.second = B.keep.spin j ∧
    OnlyAppendVertices B [] [] ∧ AppendMarks B []) ∧
  (∀ i b, legal b → let B := A.oldFresh i b
    ∃ v, Located B (addr b) v ∧ B.first = B.keep.spin i ∧ FreshExit B v B.second ∧
      OnlyAppendVertices B [addr b] [B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark n v b)) ∧
  (∀ b c, legal b → legal c → let B := A.separate b c
    ∃ v w, Located B (addr b) v ∧ Located B (addr c) w ∧
      FreshExit B v B.first ∧ FreshExit B w B.second ∧ DistinctExitFields B v w ∧
      OnlyAppendVertices B [addr b, addr c] [B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark n v b ++ newChoiceMark (n+1) w c)) ∧
  (∀ b, legal b → let B := A.same b
    ∃ v, Located B (addr b) v ∧ FreshExit B v B.first ∧ FreshExit B v B.second ∧
      DistinctExitFields B v v ∧
      OnlyAppendVertices B [addr b] [B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark n v b)) ∧
  (∀ b w, legal b → w ∈ Ioo 0 (1-D.s) → (addr b).2 < freeQuantile D w →
    let B := A.branch b w
    ∃ v z, Located B (addr b) v ∧ OutsideOld B z ∧ B.after.skeleton.level z = freeQuantile D w ∧
      z ≠ 0 ∧ B.after.skeleton.parent z = v ∧
      FreshExit B z B.first ∧ FreshExit B z B.second ∧ DistinctExitFields B z z ∧
      OnlyAppendVertices B [addr b] [z, B.after.skeleton.terminal B.first, B.after.skeleton.terminal B.second] ∧
      AppendMarks B (newChoiceMark n v b ++ [⟨n+1, some w, z⟩])) ∧
  ∀ w, w ∈ Ioo 0 (1-D.s) → let J := A.independent w
    ∃ z, J.skeleton.level z = freeQuantile D w ∧
      addressMeet J.skeleton (J.skeleton.terminal 0, 1) (J.skeleton.terminal 1, 1) = freeQuantile D w ∧
      (∀ i, i = 0 ∨ i = z ∨ i = J.skeleton.terminal 0 ∨ i = J.skeleton.terminal 1) ∧
      J.nextMark = 1 ∧ J.marks = [⟨0, some w, z⟩]

structure RankedSourceTests (v k : ℕ) where
  oldPair : Fin k → Fin k → ℝ
  oldFresh : Fin k → AddressChoice v → ℝ
  separate : AddressChoice v → AddressChoice v → ℝ
  same : AddressChoice v → ℝ
  branch : AddressChoice v → ℝ → ℝ
  independent : ℝ → ℝ

def rankedSourceTests {k : ℕ} (D : Trial) {H : HistoryTree k} (A : AddressedSource D H)
    (ζ : Fin 2 → Level) (color : Fin 2) (P : (Fin k → Configuration ((D.N-1)+2)) → ℝ) :
    RankedSourceTests H.vertices k :=
  let f := fun B : AddressedAppend H => graftValue D ζ color (addressedGraft B) P
  { oldPair := fun i j => if h : i ≠ j then f (A.oldPair i j h) else 0
    oldFresh := fun i b => f (A.oldFresh i b)
    separate := fun b c => f (A.separate b c)
    same := fun b => f (A.same b)
    branch := fun b w => f (A.branch b w)
    independent := fun w => originalTestValue D ζ H.original P *
      graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1) }

def RankedSourceIntegrable {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : RankedSourceTests v k) : Prop :=
  let ω := addressRankMeasure D T
  (∀ i, Integrable (F.oldFresh i) ω) ∧
  Integrable (Function.uncurry F.separate) (ω.prod ω) ∧
  Integrable (fun a => cdf D (choiceAddress D T a).2 * F.same a) ω ∧
  Integrable (fun z : AddressChoice v × ℝ =>
    if (choiceAddress D T z.1).2 < freeQuantile D z.2 then F.branch z.1 z.2 else 0)
    (ω.prod (freeRanks D.s)) ∧ Integrable F.independent (freeRanks D.s)

def rankedSourceEvaluation {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (F : RankedSourceTests v k) : ℝ :=
  let ω := addressRankMeasure D T
  (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else F.oldPair i j) -
  2*(∑ i : Fin k, ∫ a, F.oldFresh i a ∂ω) +
  (∫ a, (∫ b, F.separate a b ∂ω) ∂ω) +
  (∫ a, cdf D (choiceAddress D T a).2 * F.same a ∂ω) +
  (∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F.branch a w ∂freeRanks D.s) ∂ω) +
  D.s * ∫ w, F.independent w ∂freeRanks D.s

inductive WithinMove (v k : ℕ) where
  | oldPair (i j : Fin k) (ne : i ≠ j)
  | oldFresh (i : Fin k) (b : AddressChoice v)
  | separate (b c : AddressChoice v)
  | same (b : AddressChoice v)
  | branch (b : AddressChoice v) (w : ℝ)

def WithinMove.apply {k : ℕ} {D : Trial} {H : HistoryTree k}
    (u : WithinMove H.vertices k) (A : AddressedSource D H) : AddressedAppend H :=
  match u with
  | .oldPair i j ne => A.oldPair i j ne
  | .oldFresh i b => A.oldFresh i b
  | .separate b c => A.separate b c
  | .same b => A.same b
  | .branch b w => A.branch b w

def addressCoefficient {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k) (b : AddressChoice v) : ℝ :=
  if legalChoice D T b then
    match b with
    | .inl i => ((outgoingCount T i : ℝ)-1) * cdf D (T.level i)
    | .inr _ => 1
  else 0

def WithinMove.coefficient {v k : ℕ} (u : WithinMove v k) (D : Trial)
    (T : MarkedSkeleton v k) : ℝ :=
  match u with
  | .oldPair _ _ _ => 1
  | .oldFresh _ b => -2 * addressCoefficient D T b
  | .separate b c => addressCoefficient D T b * addressCoefficient D T c
  | .same b => cdf D (choiceAddress D T b).2 * addressCoefficient D T b
  | .branch b w =>
    if w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D T b).2 < freeQuantile D w then
      addressCoefficient D T b else 0

def independentCoefficient (D : Trial) (w : ℝ) : ℝ :=
  if w ∈ Ioo 0 (1-D.s) then D.s else 0

def SourceRealizationStatement : Prop := ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
  1 < D.β → 2 ≤ D.N → SectionFive D K tag →
  ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∃ A : AddressedSource D H,
    CanonicalAppendGeometry A ∧
    ∀ (ζ : Fin 2 → Level) (color : Fin 2) P, RankedSourceIntegrable D H.skeleton
      (rankedSourceTests D A ζ color P)

def SkeletonExistenceStatement : Prop := ∀ (k : ℕ) (G : OriginalTree k), 0 < k →
  ∃ (v : ℕ) (T : MarkedSkeleton v k), SameOriginal T G

def PrescribedHistoryExistenceStatement : Prop :=
  ∀ (k t : ℕ) (G : OriginalTree k) (path : Fin t → List FieldStep), 0 < k →
    (∀ h, ∃ d, fieldNodeDepth G.tree (path h) = some d) →
    ∃ H : HistoryTree k, H.original = G ∧ H.nextMark = t ∧
      (∀ h, ∃ M ∈ H.marks, M.name = h.val ∧ M.rank = none ∧
        H.contraction.point (path h) = (M.vertex, H.skeleton.level M.vertex)) ∧
      ∀ M ∈ H.marks, ∃ h : Fin t, M.name = h.val ∧ M.rank = none ∧
        H.contraction.point (path h) = (M.vertex, H.skeleton.level M.vertex)

def SameOriginalTerminalStatement : Prop :=
  ∀ (v k : ℕ) (T : MarkedSkeleton v k) (G : OriginalTree k),
    SameOriginal T G → SameTerminalMeets T G

def OriginalMarginalStatement : Prop := ∀ (m k : ℕ) (R : CascadeRow m), AdmissibleRow R →
  ∀ (G : OriginalTree k) (A : Graft k), 0 < k →
    (∀ i j, meetLevel G.level (T := G.tree) (G.labels i) (G.labels j) = meetLevel A.level (T := A.tree) (A.original i) (A.original j)) →
    (rawLaw R G.level G.tree).map (fun y i => spinAt (T := G.tree) (E := VectorBrownianSample m)
      (S := Configuration m) (G.labels i) y.2) =
    (rawLaw R A.level A.tree).map (fun y i => spinAt (T := A.tree) (E := VectorBrownianSample m)
      (S := Configuration m) (A.original i) y.2)

end SKUpper
