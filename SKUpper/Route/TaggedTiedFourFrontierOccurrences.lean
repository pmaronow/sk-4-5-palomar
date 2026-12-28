module
public import SKUpper.Route.TaggedTiedFourOccurrenceCardinality
import all SKUpper.Route.TaggedTiedFourOccurrenceCardinality
import all SKUpper.MarkedAdapters.NativeThermalPrefixV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy
open scoped Classical

namespace SKUpper.Route

open ScalarOccupiedForkTree
open private mem_tiedFourLeft_iff mem_tiedFourRight_iff
  from SKUpper.Route.TaggedTiedFourOccurrenceCardinality
open private observationCommonLevel_le_depthV3 from SKUpper.MarkedAdapters.NativeThermalPrefixV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

def tiedFourFrontierOccurrences (Q : ℕ → Level) (p : Level)
    {d : ℕ} (T : FiniteTerminalGenealogy d) : List (SpinAddress T) → List (List (SpinAddress T)) :=
  match T with
  | .leaf => fun L => if L = [] then [] else [L]
  | .advance T => tiedFourFrontierOccurrences Q p T
  | @FiniteTerminalGenealogy.fork d T U => fun L =>
    let A := reservedScalarLeftLeavesV5 L
    let B := reservedScalarRightLeavesV5 L
    if A = [] then (tiedFourFrontierOccurrences Q p U B).map (List.map Sum.inr)
    else if B = [] then (tiedFourFrontierOccurrences Q p T A).map (List.map Sum.inl)
    else if Q d = p then
      (tiedFourFrontierOccurrences Q p T A).map (List.map Sum.inl) ++
      (tiedFourFrontierOccurrences Q p U B).map (List.map Sum.inr)
    else [L]
termination_by structural T

private theorem tiedFour_occupied_nil {d : ℕ} (T : FiniteTerminalGenealogy d) :
    scalarOccupiedForkTree T [] = .terminal 0 := by
  induction T with
  | leaf => rfl
  | advance _ ih => exact ih
  | fork _ _ _ ih =>
    simpa [scalarOccupiedForkTree,reservedScalarLeftLeavesV5,reservedScalarRightLeavesV5] using ih

private theorem tiedFour_occupied_map_inl {d : ℕ} (T U : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) :
    scalarOccupiedForkTree (.fork T U) (L.map Sum.inl) = scalarOccupiedForkTree T L := by
  have hL : reservedScalarLeftLeavesV5 (L.map (Sum.inl : SpinAddress T → SpinAddress (.fork T U))) = L := by
    induction L with
    | nil => rfl
    | cons _ _ _ => simp [reservedScalarLeftLeavesV5]
  have hR : reservedScalarRightLeavesV5 (L.map (Sum.inl : SpinAddress T → SpinAddress (.fork T U))) = [] := by
    induction L with
    | nil => rfl
    | cons _ _ _ => simp [reservedScalarRightLeavesV5]
  conv_lhs => unfold scalarOccupiedForkTree
  rw [hL,hR]
  by_cases h : L = []
  · simp [h,tiedFour_occupied_nil]
  · simp [h]

private theorem tiedFour_occupied_map_inr {d : ℕ} (T U : FiniteTerminalGenealogy d)
    (L : List (SpinAddress U)) :
    scalarOccupiedForkTree (.fork T U) (L.map Sum.inr) = scalarOccupiedForkTree U L := by
  have hL : reservedScalarLeftLeavesV5 (L.map (Sum.inr : SpinAddress U → SpinAddress (.fork T U))) = [] := by
    induction L with
    | nil => rfl
    | cons _ _ _ => simp [reservedScalarLeftLeavesV5]
  have hR : reservedScalarRightLeavesV5 (L.map (Sum.inr : SpinAddress U → SpinAddress (.fork T U))) = L := by
    induction L with
    | nil => rfl
    | cons _ _ _ => simp [reservedScalarRightLeavesV5]
  conv_lhs => unfold scalarOccupiedForkTree
  rw [hL,hR]
  simp

theorem tiedFourFrontierOccurrences_map_occupied {d : ℕ} (T : FiniteTerminalGenealogy d)
    (Q : ℕ → Level) (p : Level) (L : List (SpinAddress T)) :
    (tiedFourFrontierOccurrences Q p T L).map (scalarOccupiedForkTree T) =
      (scalarOccupiedForkTree T L).simultaneousFactors (fun j => decide (Q j = p)) := by
  induction T with
  | leaf =>
    cases L with
    | nil => simp [tiedFourFrontierOccurrences,scalarOccupiedForkTree,simultaneousFactors]
    | cons i L => simp [tiedFourFrontierOccurrences,scalarOccupiedForkTree,simultaneousFactors]
  | advance _ ih => simpa only [tiedFourFrontierOccurrences,scalarOccupiedForkTree] using ih L
  | @fork d T U hT hU =>
    let A := reservedScalarLeftLeavesV5 L
    let B := reservedScalarRightLeavesV5 L
    change (if A = [] then (tiedFourFrontierOccurrences Q p U B).map (List.map Sum.inr)
      else if B = [] then (tiedFourFrontierOccurrences Q p T A).map (List.map Sum.inl)
      else if Q d = p then (tiedFourFrontierOccurrences Q p T A).map (List.map Sum.inl) ++
        (tiedFourFrontierOccurrences Q p U B).map (List.map Sum.inr) else [L]).map _ =
      (if A = [] then scalarOccupiedForkTree U B
        else if B = [] then scalarOccupiedForkTree T A
        else .fork d (scalarOccupiedForkTree T A) (scalarOccupiedForkTree U B)).simultaneousFactors _
    have left : ((tiedFourFrontierOccurrences Q p T A).map (List.map Sum.inl)).map
          (scalarOccupiedForkTree (.fork T U)) =
        (scalarOccupiedForkTree T A).simultaneousFactors (fun j => decide (Q j = p)) := by
      rw [List.map_map]
      have he : scalarOccupiedForkTree (.fork T U) ∘ List.map Sum.inl =
          scalarOccupiedForkTree T := funext (tiedFour_occupied_map_inl T U)
      rw [he]
      exact hT A
    have right : ((tiedFourFrontierOccurrences Q p U B).map (List.map Sum.inr)).map
          (scalarOccupiedForkTree (.fork T U)) =
        (scalarOccupiedForkTree U B).simultaneousFactors (fun j => decide (Q j = p)) := by
      rw [List.map_map]
      have he : scalarOccupiedForkTree (.fork T U) ∘ List.map Sum.inr =
          scalarOccupiedForkTree U := funext (tiedFour_occupied_map_inr T U)
      rw [he]
      exact hU B
    by_cases a : A = []
    · simpa only [ite_eq_left a] using right
    · rw [ite_eq_right a,ite_eq_right a]
      by_cases b : B = []
      · simpa only [ite_eq_left b] using left
      · rw [ite_eq_right b,ite_eq_right b]
        by_cases h : Q d = p
        · simp [h,simultaneousFactors,List.map_append,left,right]
        · simp [h,simultaneousFactors]
          change (if A = [] then scalarOccupiedForkTree U B
            else if B = [] then scalarOccupiedForkTree T A
            else .fork d (scalarOccupiedForkTree T A) (scalarOccupiedForkTree U B)) = _
          simp [a,b]

theorem tiedFourFrontierOccurrences_pairMeet_gt {d : ℕ} (T : FiniteTerminalGenealogy d)
    (Q : ℕ → Level) (p : Level) (hMono : Antitone Q) (hp : p < Q 0)
    (L : List (SpinAddress T)) (hLo : ∀ i ∈ L, ∀ j ∈ L, p ≤ meetLevel Q i j)
    (C : List (SpinAddress T)) (hC : C ∈ tiedFourFrontierOccurrences Q p T L) :
    ∀ i ∈ C, ∀ j ∈ C, p < meetLevel Q i j := by
  induction T with
  | leaf =>
    intro i _ j _
    exact hp
  | advance _ ih =>
    exact ih L hLo C (by simpa only [tiedFourFrontierOccurrences] using hC)
  | @fork d T U hT hU =>
    let A := reservedScalarLeftLeavesV5 L
    let B := reservedScalarRightLeavesV5 L
    let leftParts : List (List (SpinAddress (.fork T U))) :=
      (tiedFourFrontierOccurrences Q p T A).map (List.map Sum.inl)
    let rightParts : List (List (SpinAddress (.fork T U))) :=
      (tiedFourFrontierOccurrences Q p U B).map (List.map Sum.inr)
    have left (hC : C ∈ leftParts) :
        ∀ i ∈ C, ∀ j ∈ C, p < meetLevel Q i j := by
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hC
      have hLower : ∀ i ∈ A, ∀ j ∈ A, p ≤ meetLevel Q i j := fun i hi j hj =>
        hLo (.inl i) ((mem_tiedFourLeft_iff L i).mp hi) (.inl j) ((mem_tiedFourLeft_iff L j).mp hj)
      intro i hi j hj
      obtain ⟨s,hs,es⟩ := List.mem_map.mp hi
      obtain ⟨t,ht,et⟩ := List.mem_map.mp hj
      rw [← es,← et]
      exact hT A hLower P hP s hs t ht
    have right (hC : C ∈ rightParts) :
        ∀ i ∈ C, ∀ j ∈ C, p < meetLevel Q i j := by
      obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hC
      have hLower : ∀ i ∈ B, ∀ j ∈ B, p ≤ meetLevel Q i j := fun i hi j hj =>
        hLo (.inr i) ((mem_tiedFourRight_iff L i).mp hi) (.inr j) ((mem_tiedFourRight_iff L j).mp hj)
      intro i hi j hj
      obtain ⟨s,hs,es⟩ := List.mem_map.mp hi
      obtain ⟨t,ht,et⟩ := List.mem_map.mp hj
      rw [← es,← et]
      exact hU B hLower P hP s hs t ht
    change C ∈ (if A = [] then rightParts else if B = [] then leftParts
      else if Q d = p then leftParts ++ rightParts else [L]) at hC
    by_cases a : A = []
    · exact right (by simpa only [ite_eq_left a] using hC)
    · rw [ite_eq_right a] at hC
      by_cases b : B = []
      · exact left (by simpa only [ite_eq_left b] using hC)
      · rw [ite_eq_right b] at hC
        by_cases h : Q d = p
        · rw [ite_eq_left h,List.mem_append] at hC
          exact hC.elim left right
        · rw [ite_eq_right h,List.mem_singleton] at hC
          obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A a
          obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil B b
          have cut : p ≤ Q d := hLo (.inl x) ((mem_tiedFourLeft_iff L x).mp hx)
            (.inr y) ((mem_tiedFourRight_iff L y).mp hy)
          intro i _ j _
          exact (lt_of_le_of_ne cut (Ne.symm h)).trans_le
            (hMono (observationCommonLevel_le_depthV3 (.fork T U) i j))

end SKUpper.Route
