module
public import SKUpper.Route.TaggedTiedFourOccurrenceCardinality
public import SKUpper.Route.TaggedTiedFourRetainedCone
import all SKUpper.Route.TaggedTiedFourOccurrenceCardinality
import all SKUpper.Assemblies.III.RouteTiedTaggedSameContacts
import all SKUpper.Assemblies.III.TaggedEarlierV3
import all SKUpper.MarkedAdapters.NativeThermalPrefixV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy
open scoped Classical

namespace SKUpper.Route

open TaggedEarlierV3 ScalarOccupiedForkTree
open private mem_tiedFourLeft_iff mem_tiedFourRight_iff
  from SKUpper.Route.TaggedTiedFourOccurrenceCardinality
open private observationCommonLevel_le_depthV3 from SKUpper.MarkedAdapters.NativeThermalPrefixV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private def ThreePerCloseSet {α : Type}
    (p : Level) (meet : α → α → Level) (L : List α) : Prop :=
  ∀ M : Finset α, M ⊆ @List.toFinset _ (Classical.decEq _) L →
    (∀ a ∈ M, ∀ b ∈ M, p < meet a b) → M.card ≤ 3

private theorem threePerCloseSet_pullback {α β : Type}
    (p : Level) (f : α → α → Level) (g : β → β → Level) (L : List α) (M : List β)
    (e : α ↪ β) (h : ∀ i ∈ L, e i ∈ M) (eq : ∀ a b, g (e a) (e b) = f a b)
    (hSize : ThreePerCloseSet p g M) : ThreePerCloseSet p f L := by
  intro A hA hMeet
  have hMap : A.map e ⊆ @List.toFinset _ (Classical.decEq _) M := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact List.mem_toFinset.mpr (h j (List.mem_toFinset.mp (hA hj)))
  have hPair : ∀ a ∈ A.map e, ∀ b ∈ A.map e, p < g a b := by
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    rw [eq]
    exact hMeet i hi j hj
  simpa only [Finset.card_map] using hSize _ hMap hPair

private theorem tiedFour_frontier_blocks_of_closeSet
    (Q : ℕ → Level) (mono : Antitone Q) (p : Level)
    {d : ℕ} (G : FiniteTerminalGenealogy d) (L : List (SpinAddress G))
    (hLo : ∀ i ∈ L, ∀ j ∈ L, p ≤ meetLevel Q i j)
    (hSize : ThreePerCloseSet p (meetLevel Q (T := G)) L)
    (F : ScalarOccupiedForkTree)
    (hf : F ∈ (scalarOccupiedForkTree G L).simultaneousFactors (fun k => decide (Q k = p))) :
    F.terminalBlocks ≤ 3 := by
  induction G with
  | leaf =>
    cases L with
    | nil => exact (List.not_mem_nil hf).elim
    | cons x L =>
      have e : F = .terminal (L.length+1) := List.mem_singleton.mp hf
      subst F
      simp [terminalBlocks]
  | advance G ih =>
    exact ih L hLo hSize hf
  | @fork d U V hU hV =>
    let A := reservedScalarLeftLeavesV5 L
    let B := reservedScalarRightLeavesV5 L
    let inl : SpinAddress U ↪ SpinAddress (.fork U V) := ⟨Sum.inl,Sum.inl_injective⟩
    let inr : SpinAddress V ↪ SpinAddress (.fork U V) := ⟨Sum.inr,Sum.inr_injective⟩
    have left (a : SpinAddress U) (ha : a ∈ A) : inl a ∈ L := (mem_tiedFourLeft_iff L a).mp ha
    have right (b : SpinAddress V) (hb : b ∈ B) : inr b ∈ L := (mem_tiedFourRight_iff L b).mp hb
    have hSizeL : ThreePerCloseSet p (meetLevel Q (T := U)) A :=
      threePerCloseSet_pullback p _ _ A L inl left (fun _ _ => rfl) hSize
    have hSizeR : ThreePerCloseSet p (meetLevel Q (T := V)) B :=
      threePerCloseSet_pullback p _ _ B L inr right (fun _ _ => rfl) hSize
    have hLoL : ∀ i ∈ A, ∀ j ∈ A, p ≤ meetLevel Q (T := U) i j := fun i hi j hj =>
      hLo (inl i) (left i hi) (inl j) (left j hj)
    have hLoR : ∀ i ∈ B, ∀ j ∈ B, p ≤ meetLevel Q (T := V) i j := fun i hi j hj =>
      hLo (inr i) (right i hi) (inr j) (right j hj)
    have rule : scalarOccupiedForkTree (.fork U V) L =
        if A = [] then scalarOccupiedForkTree V B
        else if B = [] then scalarOccupiedForkTree U A
        else .fork d (scalarOccupiedForkTree U A) (scalarOccupiedForkTree V B) := rfl
    rw [rule] at hf
    by_cases hA : A = []
    · rw [ite_eq_left hA] at hf
      exact hV B hLoR hSizeR hf
    · rw [ite_eq_right hA] at hf
      by_cases hB : B = []
      · rw [ite_eq_left hB] at hf
        exact hU A hLoL hSizeL hf
      · rw [ite_eq_right hB] at hf
        obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A hA
        obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil B hB
        have firstCut : p ≤ Q d := hLo (inl a) (left a ha) (inr b) (right b hb)
        by_cases eq : Q d = p
        · simp only [simultaneousFactors,eq,decide_true,ite_true,List.mem_append] at hf
          exact hf.elim (hU A hLoL hSizeL) (hV B hLoR hSizeR)
        · simp only [simultaneousFactors,eq,decide_false,Bool.false_eq_true,ite_false,List.mem_singleton] at hf
          have sel : F = scalarOccupiedForkTree (.fork U V) L := by
            rw [rule,ite_eq_right hA,ite_eq_right hB]
            exact hf
          rw [sel,tiedFour_occupiedTerminalBlocks_eq_card]
          apply hSize (@List.toFinset _ (Classical.decEq _) L) (fun _ e => e)
          intro i _ j _
          exact (lt_of_le_of_ne firstCut (Ne.symm eq)).trans_le
            (mono (observationCommonLevel_le_depthV3 (.fork U V) i j))

private theorem tiedFour_three_selectedPairs_pack {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (a b : Fin k) (p : Level)
    (hPair : ∀ i : Fin 3, pairMeet X.history.original (X.pair a b i) = p) :
    ThreePerCloseSet p (meetLevel X.history.original.level (T := X.history.original.tree))
      (reservedScalarPairOccurrences X a b {0,1,2}) := by
  intro M hM hClose
  let G := X.history.original
  let pair (i : Fin 3) := (G.labels (X.pair a b i).1,G.labels (X.pair a b i).2)
  have existsSlot (i : {l // l ∈ M}) :
      ∃ j : Fin 3, i.val = (pair j).1 ∨ i.val = (pair j).2 := by
    have hi := List.mem_toFinset.mp (hM i.property)
    change i.val ∈ ((({0,1,2} : Finset (Fin 3)).toList.map pair).flatMap (fun p => [p.1,p.2])) at hi
    obtain ⟨r,hr,hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨j,by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hi⟩
  let name (i : {l // l ∈ M}) := (existsSlot i).choose
  have inj : Function.Injective name := by
    intro i j eq
    have hI : i.val = (pair (name i)).1 ∨ i.val = (pair (name i)).2 := (existsSlot i).choose_spec
    have hJ : j.val = (pair (name i)).1 ∨ j.val = (pair (name i)).2 := eq.symm ▸ (existsSlot j).choose_spec
    have noCross : ¬ (p < meetLevel G.level (pair (name i)).1 (pair (name i)).2) :=
      (hPair (name i)).not_gt
    rcases hI with hi|hi <;> rcases hJ with hj|hj
    · exact Subtype.ext (hi.trans hj.symm)
    · have h := hClose i.val i.property j.val j.property
      rw [hi,hj] at h
      exact (noCross h).elim
    · have h := hClose j.val j.property i.val i.property
      rw [hj,hi] at h
      exact (noCross h).elim
    · exact Subtype.ext (hi.trans hj.symm)
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective name inj

theorem tiedFour_retainedFrontier_blocks_le_three {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D)
    (A : protectedAppendsChoice D p p)
    (u : A.val.FirstChoice) (v : A.val.SecondChoice u)
    (hu : currentMoveLegal (D := D) A.val.base u)
    (hv : currentMoveLegal (D := D) (u.apply A.val.first).after v)
    (hTags : let X := A.val.summand u v
      atOriginalTag X.history X.first p ∧ atOriginalTag X.history X.second p) :
    let X := A.val.summand u v
    let G := X.history.original
    let Q := varianceMap D ∘ G.level
    let L := reservedScalarPairOccurrences X 0 1 {0,1,2}
    ∀ F ∈ (scalarOccupiedForkTree G.tree L).simultaneousFactors (fun j => decide (Q j = varianceMap D p)),
      F.terminalBlocks ≤ 3 := by
  intro X G Q L
  let U := u.apply A.val.first
  let V := v.apply (A.val.second u)
  have distinctMeet : pairMeet G (X.original 0,X.original 1) = p :=
    (keptPairMeet V (U.keep.spin 0) (U.keep.spin 1)).trans
      ((keptPairMeet U 0 1).trans ((commonTaggedFork_protected A).meets 0 1 (by decide)))
  have hPair (i : Fin 3) : pairMeet G (X.pair 0 1 i) = p := by
    fin_cases i
    · exact distinctMeet
    · exact ((atOriginalTag_iff X.history X.first.1 X.first.2 p).mp hTags.1).1
    · exact ((atOriginalTag_iff X.history X.second.1 X.second.2 p).mp hTags.2).1
  have pack := tiedFour_three_selectedPairs_pack X 0 1 p hPair
  have bottom := tiedFour_retainedOccurrences_meet_ge A 0 1 u v hu hv hTags
  have mono := clock.2.2.2.2.1
  intro F hF
  apply tiedFour_frontier_blocks_of_closeSet Q (mono.monotone.comp_antitone G.schedule.1)
    (varianceMap D p) G.tree L ?_ ?_ F hF
  · intro i hi j hj
    exact mono.monotone (bottom i hi j hj)
  · intro M hM hMeet
    exact pack M hM (fun i hi j hj => mono.lt_iff_lt.mp (hMeet i hi j hj))

end SKUpper.Route
