module
public import SKUpper.Statements.VI.ReservedScalarSeparatedMomentV5
public import SKUpper.Route.RawOddGeometry
import all SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open scoped Classical

namespace SKUpper.Route

open private pairLeaves pairLeaves_length forkConfined pairsLeft pairsRight
  pairLeaves_left pairLeaves_right mem_pairsLeft mem_pairsRight commonIndex_leV5
  scalarRootPrefix scalarRootReadout rootReadout_advanceV5 rootReadout_fork_leV5
  rootReadout_oddForkV5 scalarTreeCost scalarPairMoment_treeValueV5
  from SKUpper.Assemblies.VI.ReservedScalarSeparatedMomentV5

private def crossesByMeet {d : ℕ} (T : FiniteTerminalGenealogy d) (Q : ℕ → Level)
    (s t : SpinAddress T) (p : SpinAddress T × SpinAddress T) : Prop :=
  let q := Q (observationCommonLevel T s t)
  (q < Q (observationCommonLevel T p.1 s) ∧ q < Q (observationCommonLevel T p.2 t)) ∨
    (q < Q (observationCommonLevel T p.1 t) ∧ q < Q (observationCommonLevel T p.2 s))

private theorem pairsLeft_all {A B : Type} (P : List ((A ⊕ B) × (A ⊕ B)))
    (h : ∀ p ∈ P, ∃ a b, p = (Sum.inl a,Sum.inl b)) :
    (pairsLeft P).length = P.length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨a,b,rfl⟩ := h p List.mem_cons_self
    simp only [pairsLeft, List.filterMap_cons, List.length_cons]
    change (pairsLeft P).length + 1 = P.length + 1
    exact congrArg (· + 1) (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

private theorem pairsRight_all {A B : Type} (P : List ((A ⊕ B) × (A ⊕ B)))
    (h : ∀ p ∈ P, ∃ a b, p = (Sum.inr a,Sum.inr b)) :
    (pairsRight P).length = P.length := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    obtain ⟨a,b,rfl⟩ := h p List.mem_cons_self
    simp only [pairsRight, List.filterMap_cons, List.length_cons]
    change (pairsRight P).length + 1 = P.length + 1
    exact congrArg (· + 1) (ih (fun p hp => h p (List.mem_cons_of_mem _ hp)))

private theorem crossed_child_lengths {A B : Type} (P : List ((A ⊕ B) × (A ⊕ B)))
    (cross : ∀ p ∈ P, (∃ a b, p = (Sum.inl a,Sum.inr b)) ∨
      (∃ a b, p = (Sum.inr b,Sum.inl a))) :
    (reservedScalarLeftLeavesV5 (pairLeaves P)).length = P.length ∧
      (reservedScalarRightLeavesV5 (pairLeaves P)).length = P.length := by
  induction P with
  | nil => exact ⟨rfl,rfl⟩
  | cons p P ih =>
    have tail := ih (fun p hp => cross p (List.mem_cons_of_mem _ hp))
    rcases cross p List.mem_cons_self with ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩
    · change (reservedScalarLeftLeavesV5 (pairLeaves P)).length + 1 = P.length + 1 ∧
        (reservedScalarRightLeavesV5 (pairLeaves P)).length + 1 = P.length + 1
      exact ⟨congrArg (· + 1) tail.1, congrArg (· + 1) tail.2⟩
    · change (reservedScalarLeftLeavesV5 (pairLeaves P)).length + 1 = P.length + 1 ∧
        (reservedScalarRightLeavesV5 (pairLeaves P)).length + 1 = P.length + 1
      exact ⟨congrArg (· + 1) tail.1, congrArg (· + 1) tail.2⟩

private theorem crossesFork_oriented {d : ℕ} (T U : FiniteTerminalGenealogy d)
    (Q : ℕ → Level) (s : SpinAddress T) (t : SpinAddress U)
    (p : SpinAddress (.fork T U) × SpinAddress (.fork T U))
    (hp : crossesByMeet (.fork T U) Q (.inl s) (.inr t) p) :
    (∃ a b, p = (Sum.inl a,Sum.inr b)) ∨ (∃ a b, p = (Sum.inr b,Sum.inl a)) := by
  rcases p with ⟨a,b⟩
  rcases a with a | a <;> rcases b with b | b
  · rcases hp with h | h
    · exact (lt_irrefl _ h.2).elim
    · exact (lt_irrefl _ h.1).elim
  · exact Or.inl ⟨_,_,rfl⟩
  · exact Or.inr ⟨_,_,rfl⟩
  · rcases hp with h | h
    · exact (lt_irrefl _ h.1).elim
    · exact (lt_irrefl _ h.2).elim

private theorem crossesByMeet_swap {d : ℕ} (T : FiniteTerminalGenealogy d) (Q : ℕ → Level)
    (s t : SpinAddress T) (p : SpinAddress T × SpinAddress T)
    (hs : Q (observationCommonLevel T s t) = Q (observationCommonLevel T t s))
    (h : crossesByMeet T Q s t p) : crossesByMeet T Q t s p := by
  unfold crossesByMeet at *
  rw [← hs]
  exact h.elim Or.inr Or.inl

set_option maxHeartbeats 900000 in
private theorem rootReadout_crossed (rows : RowKernelStatement) (semi : RowSemigroupStatement)
    (D : Trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (g : Couplings 1) (Q : ℕ → Level) (top : Q 0 = 1) (mono : Antitone Q)
    {d : ℕ} (T : FiniteTerminalGenealogy d) :
    ∀ (s t : SpinAddress T), s ≠ t → ∀ P : List (SpinAddress T × SpinAddress T), P.length ≤ 3 →
      (-1 : ℝ)^P.length = -1 →
      (∀ p ∈ P, crossesByMeet T Q s t p) →
      scalarRootReadout D g Q T (pairLeaves P) ≤
        scalarTreeCost D * (Q (observationCommonLevel T s t) : ℝ) := by
  induction T with
  | leaf =>
    intro s t ne
    exact (ne (Subsingleton.elim s t)).elim
  | @advance d T ih =>
    intro s t ne P hlen hodd cross
    exact (rootReadout_advanceV5 rows semi D clock mass g Q top mono T _).trans
      (ih s t ne P hlen hodd cross)
  | @fork d T U ihT ihU =>
    intro s t ne P hlen hodd cross
    have oddAtFork :
        (∀ p ∈ P, (∃ a b, p = (Sum.inl a,Sum.inr b)) ∨
          (∃ a b, p = (Sum.inr b,Sum.inl a))) →
        scalarRootReadout D g Q (.fork T U) (pairLeaves P) ≤ scalarTreeCost D * (Q d : ℝ) := by
      intro h
      obtain ⟨l,r⟩ := crossed_child_lengths P h
      apply rootReadout_oddForkV5 rows D clock mass g Q top mono T U (pairLeaves P)
      · rw [pairLeaves_length]
        omega
      · rwa [l]
      · rwa [r]
    rcases s with s | s <;> rcases t with t | t
    · have root := mono (commonIndex_leV5 T s t)
      have nearLeft (x : SpinAddress (.fork T U))
          (h : Q (observationCommonLevel T s t) < Q (observationCommonLevel (.fork T U) x (.inl s)) ∨
            Q (observationCommonLevel T s t) < Q (observationCommonLevel (.fork T U) x (.inl t))) :
          ∃ a, x = Sum.inl a := by
        rcases x with x | x
        · exact ⟨x,rfl⟩
        · exact (h.elim (root.not_gt ·) (root.not_gt ·)).elim
      have allLeft (p : SpinAddress (.fork T U) × SpinAddress (.fork T U)) (hp : p ∈ P) :
          ∃ a b, p = (Sum.inl a,Sum.inl b) := by
        obtain h | h := cross p hp
        · obtain ⟨a,ha⟩ := nearLeft p.1 (Or.inl h.1)
          obtain ⟨b,hb⟩ := nearLeft p.2 (Or.inr h.2)
          exact ⟨a,b,Prod.ext ha hb⟩
        · obtain ⟨a,ha⟩ := nearLeft p.1 (Or.inr h.1)
          obtain ⟨b,hb⟩ := nearLeft p.2 (Or.inl h.2)
          exact ⟨a,b,Prod.ext ha hb⟩
      have conf (p) (hp : p ∈ P) : forkConfined p := by
        obtain ⟨a,b,rfl⟩ := allLeft p hp
        trivial
      have h := (rootReadout_fork_leV5 rows D clock mass g Q top mono T U (pairLeaves P)).1
      rw [pairLeaves_left P conf] at h
      have hlen' := pairsLeft_all P allLeft
      apply h.trans (ihT s t (fun h => ne (congrArg Sum.inl h)) _ (by simpa only [hlen'] using hlen)
        (by simpa only [hlen'] using hodd) ?_)
      intro p hp
      exact cross _ (mem_pairsLeft P p hp)
    · exact oddAtFork (fun p hp => crossesFork_oriented T U Q s t p (cross p hp))
    · apply oddAtFork
      intro p hp
      exact crossesFork_oriented T U Q t s p
        (crossesByMeet_swap (.fork T U) Q (.inr s) (.inl t) p rfl (cross p hp))
    · have root := mono (commonIndex_leV5 U s t)
      have nearRight (x : SpinAddress (.fork T U))
          (h : Q (observationCommonLevel U s t) < Q (observationCommonLevel (.fork T U) x (.inr s)) ∨
            Q (observationCommonLevel U s t) < Q (observationCommonLevel (.fork T U) x (.inr t))) :
          ∃ a, x = Sum.inr a := by
        rcases x with x | x
        · exact (h.elim (root.not_gt ·) (root.not_gt ·)).elim
        · exact ⟨x,rfl⟩
      have allRight (p : SpinAddress (.fork T U) × SpinAddress (.fork T U)) (hp : p ∈ P) :
          ∃ a b, p = (Sum.inr a,Sum.inr b) := by
        obtain h | h := cross p hp
        · obtain ⟨a,ha⟩ := nearRight p.1 (Or.inl h.1)
          obtain ⟨b,hb⟩ := nearRight p.2 (Or.inr h.2)
          exact ⟨a,b,Prod.ext ha hb⟩
        · obtain ⟨a,ha⟩ := nearRight p.1 (Or.inr h.1)
          obtain ⟨b,hb⟩ := nearRight p.2 (Or.inl h.2)
          exact ⟨a,b,Prod.ext ha hb⟩
      have conf (p) (hp : p ∈ P) : forkConfined p := by
        obtain ⟨a,b,rfl⟩ := allRight p hp
        trivial
      have h := (rootReadout_fork_leV5 rows D clock mass g Q top mono T U (pairLeaves P)).2
      rw [pairLeaves_right P conf] at h
      have hlen' := pairsRight_all P allRight
      apply h.trans (ihU s t (fun h => ne (congrArg Sum.inr h)) _ (by simpa only [hlen'] using hlen)
        (by simpa only [hlen'] using hodd) ?_)
      intro p hp
      exact cross _ (mem_pairsRight P p hp)

theorem scalarTriple_abs_le_of_crossedNativeCut {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {H : HistoryTree 2} (X : ConnectedSummand H)
    (oldDifferent : X.original 0 ≠ X.original 1)
    (cross : ∀ b : Fin 3, rawPairCrossesOldFork X.history.original
      (pairMeet X.history.original (X.original 0,X.original 1))
      (X.original 0) (X.original 1) (X.pair 0 1 b)) :
    |scalarPairMoment D X 0 1 {0,1,2}| ≤
      ((6 * Real.exp (scalarSpeed D))^2 * (2 * scalarSpeed D + 2 * (scalarSpeed D)^2)) *
        (varianceMap D (pairMeet X.history.original (X.original 0,X.original 1)) : ℝ) := by
  let rows := Marked.normalizedRowLawsV3.1
  let semi := Marked.rowSemigroupV3
  let G := X.history.original
  let Q := varianceMap D ∘ G.level
  let F : Finset (Fin 3) := {0,1,2}
  let A (i : Fin 3) : SpinAddress G.tree × SpinAddress G.tree :=
    (G.labels (X.pair 0 1 i).1,G.labels (X.pair 0 1 i).2)
  let s := G.labels (X.original 0)
  let t := G.labels (X.original 1)
  let P := A 0 :: ((F.erase 0).toList.map A)
  have top : Q 0 = 1 := by
    change varianceMap D (G.level 0) = 1
    rw [G.schedule.2.1,clock.2.2.2.2.2.2.1]
  have zero : Q G.depth = 0 := by
    change varianceMap D (G.level G.depth) = 0
    rw [G.schedule.2.2,clock.2.2.2.2.2.1]
  have mono : Antitone Q := clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1
  have hc : P.length = 3 := by
    simp only [P,List.length_cons,List.length_map,Finset.length_toList]
    decide
  have cross' (p : SpinAddress G.tree × SpinAddress G.tree) (hp : p ∈ P) :
      crossesByMeet G.tree Q s t p := by
    have hn : ∃ i, p = A i := by
      rcases List.mem_cons.mp hp with he | hm
      · exact ⟨0,he⟩
      · obtain ⟨i,_,he⟩ := List.mem_map.mp hm
        exact ⟨i,he.symm⟩
    obtain ⟨i,rfl⟩ := hn
    rcases cross i with h | h
    · exact Or.inl ⟨clock.2.2.2.2.1 h.1,clock.2.2.2.2.1 h.2⟩
    · exact Or.inr ⟨clock.2.2.2.2.1 h.1,clock.2.2.2.2.1 h.2⟩
  have h := rootReadout_crossed rows semi D clock mass 0 Q top mono G.tree s t
    (G.labels.injective.ne oldDifferent) P hc.le (by rw [hc]; norm_num) cross'
  have atom : scalarRootPrefix D 0 (Q G.depth) = Measure.dirac 0 := by
    unfold scalarRootPrefix
    rw [zero, Marked.edgeEndpoint_self]
  unfold scalarRootReadout at h
  rw [atom, integral_dirac] at h
  rw [scalarPairMoment_treeValueV5 rows D clock mass X 0 1 F 0 (by decide)]
  exact h

end SKUpper.Route
