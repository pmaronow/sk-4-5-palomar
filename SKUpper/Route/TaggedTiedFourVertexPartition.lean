module
public import SKUpper.Route.TaggedTiedFourVertexFactor
public import SKUpper.Route.TaggedTiedFourOccupiedChildren
public import SKUpper.Assemblies.VI.ReservedScalarPairCutV1
import all SKUpper.Route.TaggedTiedFourFrontierOccurrences
import all SKUpper.Route.TaggedTiedFourOccupiedChildren
import all SKUpper.Assemblies.VI.ReservedScalarPaidIntervalV1
import all SKUpper.Assemblies.III.TaggedLaterV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical BigOperators

namespace SKUpper.Route
open private tiedFour_occupied_nil from SKUpper.Route.TaggedTiedFourFrontierOccurrences
open private responseScalarRow_admissible from SKUpper.Assemblies.III.TaggedLaterV3
open private tiedFour_scalarCut_eq_column from SKUpper.Route.TaggedTiedFourOccupiedChildren
open private validAt_of_le_retainedDepths from SKUpper.Assemblies.VI.ReservedScalarPaidIntervalV1

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem scalarOccupiedForkTree_perm {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L M : List (SpinAddress T)) (same : L.Perm M) :
    scalarOccupiedForkTree T L = scalarOccupiedForkTree T M := by
  induction T with
  | leaf => exact congrArg ScalarOccupiedForkTree.terminal same.length_eq
  | advance _ ih => exact ih L M same
  | @fork d U V ihU ihV =>
    have left : (reservedScalarLeftLeavesV5 L).Perm (reservedScalarLeftLeavesV5 M) :=
      same.filterMap _
    have right : (reservedScalarRightLeavesV5 L).Perm (reservedScalarRightLeavesV5 M) :=
      same.filterMap _
    have nil₁ : reservedScalarLeftLeavesV5 L = [] ↔ reservedScalarLeftLeavesV5 M = [] :=
      ⟨fun e => (e ▸ left).symm.eq_nil,fun e => (e ▸ left).eq_nil⟩
    have nil₂ : reservedScalarRightLeavesV5 L = [] ↔ reservedScalarRightLeavesV5 M = [] :=
      ⟨fun e => (e ▸ right).symm.eq_nil,fun e => (e ▸ right).eq_nil⟩
    simp only [scalarOccupiedForkTree,nil₁,nil₂,ihU _ _ left,ihV _ _ right]

theorem scalarOccupiedForkTree_replicate {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a : SpinAddress T) (n : ℕ) :
    scalarOccupiedForkTree T (List.replicate n a) = .terminal n := by
  induction T with
  | leaf => simp [scalarOccupiedForkTree]
  | advance _ ih => exact ih a
  | fork U V ihU ihV =>
    cases a with
    | inl a =>
      have left : reservedScalarLeftLeavesV5 (List.replicate n (Sum.inl a : SpinAddress (.fork U V))) =
          List.replicate n a := by
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ,reservedScalarLeftLeavesV5] at ih ⊢
      have right : reservedScalarRightLeavesV5 (List.replicate n (Sum.inl a : SpinAddress (.fork U V))) = [] := by
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ,reservedScalarRightLeavesV5] at ih ⊢
      cases n with
      | zero => exact tiedFour_occupied_nil _
      | succ n => simp [scalarOccupiedForkTree,left,right,ihU a]
    | inr a =>
      have left : reservedScalarLeftLeavesV5 (List.replicate n (Sum.inr a : SpinAddress (.fork U V))) = [] := by
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ,reservedScalarLeftLeavesV5] at ih ⊢
      have right : reservedScalarRightLeavesV5 (List.replicate n (Sum.inr a : SpinAddress (.fork U V))) =
          List.replicate n a := by
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ,reservedScalarRightLeavesV5] at ih ⊢
      simp [scalarOccupiedForkTree,left,right,ihV a]

theorem scalarOccupiedForkTree_pair {d : ℕ} (T : FiniteTerminalGenealogy d)
    (a b : SpinAddress T) (ne : a ≠ b) :
    scalarOccupiedForkTree T [a,b] =
      .fork (observationCommonLevel T a b) (.terminal 1) (.terminal 1) := by
  induction T with
  | leaf => exact (ne (Subsingleton.elim a b)).elim
  | advance _ ih => exact ih a b ne
  | @fork d U V ihU ihV =>
    rcases a with a|a <;> rcases b with b|b
    · simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
        observationCommonLevel,ihU a b (fun h => ne (congrArg Sum.inl h))]
    · have left : scalarOccupiedForkTree U [a] = .terminal 1 := scalarOccupiedForkTree_replicate U a 1
      have right : scalarOccupiedForkTree V [b] = .terminal 1 := scalarOccupiedForkTree_replicate V b 1
      simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
        observationCommonLevel,left,right]
    · have left : scalarOccupiedForkTree U [b] = .terminal 1 := scalarOccupiedForkTree_replicate U b 1
      have right : scalarOccupiedForkTree V [a] = .terminal 1 := scalarOccupiedForkTree_replicate V a 1
      simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
        observationCommonLevel,left,right]
    · simp [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5,
        observationCommonLevel,ihV a b (fun h => ne (congrArg Sum.inr h))]

def tiedFourOccurrenceRole {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (i j : Fin k) :
    Fin 6 → Fin X.arity := ![X.original i,X.original j,X.first.1,X.first.2,X.second.1,X.second.2]

theorem tiedFour_occurrences_perm_roles {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (i j : Fin k) :
    (reservedScalarPairOccurrences X i j {0,1,2}).Perm
      (List.ofFn fun a => X.history.original.labels (tiedFourOccurrenceRole X i j a)) := by
  have idx : (({0,1,2} : Finset (Fin 3)).toList).Perm ([0,1,2] : List (Fin 3)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (by decide)).2 ?_
    intro a
    simp only [Finset.mem_toList,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false]
  let f (a : Fin 3) := [X.history.original.labels (X.pair i j a).1,
    X.history.original.labels (X.pair i j a).2]
  have h := idx.flatMap_right f
  unfold reservedScalarPairOccurrences
  rw [List.flatMap_map]
  exact h

theorem scalarPairMoment_eq_keyProduct {ι : Type*} [Fintype ι]
    {D : Trial} (rows : RowKernelStatement) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (i j : Fin k) (p : Level)
    (key : SpinAddress X.history.original.tree → ι)
    (lower : let G := X.history.original
      let L := List.ofFn fun a => G.labels (tiedFourOccurrenceRole X i j a)
      ∀ z ∈ L, ∀ w ∈ L, p ≤ meetLevel G.level z w)
    (groups : let G := X.history.original
      let L := List.ofFn fun a => G.labels (tiedFourOccurrenceRole X i j a)
      ∀ z ∈ L, ∀ w ∈ L, key z = key w ↔ p < meetLevel G.level z w) :
    let G := X.history.original
    let Q := varianceMap D ∘ G.level
    let a := varianceMap D p
    let L := List.ofFn fun b => G.labels (tiedFourOccurrenceRole X i j b)
    scalarPairMoment D X i j {0,1,2} = scalarColumnTransition D 0 a (fun x =>
      ∏ b : ι, (scalarOccupiedForkTree G.tree (L.filter (fun z => decide (key z = b)))).eval D 0 Q a x) 0 := by
  intro G Q a L
  let T := scalarOccupiedForkTree G.tree L
  let hR := responseScalarRow_admissible D clock
  have hMono := clock.1.2.2.2.2.1
  have hQ : Antitone Q := hMono.monotone.comp_antitone G.schedule.1
  have hAt : T.ValidAt Q a := by
    apply validAt_of_le_retainedDepths (scalarOccupiedForkTree_validAt Q hQ G.tree L)
    intro d hd
    obtain ⟨z,hz,w,hw,rfl⟩ := scalarOccupiedForkTree_depth_is_common G.tree L d hd
    exact hMono.monotone (lower z hz w hw)
  have heval (x : ℝ) : T.eval D 0 Q a x =
      ∏ b : ι, (scalarOccupiedForkTree G.tree (L.filter (fun z => decide (key z = b)))).eval D 0 Q a x :=
    scalarOccupiedForkTree_eval_eq_keyProduct D hR 0 Q hQ a x G.tree L key
      (fun z hz w hw => hMono.monotone (lower z hz w hw))
      (fun z hz w hw => (groups z hz w hw).trans hMono.lt_iff_lt.symm)
  rw [scalarPairMoment_eq_occupiedForkTree rows D clock.1 clock.2]
  have same : scalarOccupiedForkTree G.tree (reservedScalarPairOccurrences X i j {0,1,2}) = T :=
    scalarOccupiedForkTree_perm G.tree _ _ (tiedFour_occurrences_perm_roles X i j)
  rw [same, ← T.eval_prefix D hR 0 Q a.property.1 hAt 0,
    tiedFour_scalarCut_eq_column D clock 0 a a.property.1 _ (T.measurable_eval D hR 0 Q a)]
  exact congrArg (fun f => scalarColumnTransition D 0 a f 0) (funext heval)

end SKUpper.Route
