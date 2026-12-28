module
public import SKUpper.Route.TaggedTiedFourFrontierOccurrences
import all SKUpper.Route.TaggedTiedFourFrontierOccurrences
import all SKUpper.Route.TaggedTiedFourOccurrenceCardinality
import all SKUpper.MarkedAdapters.NativeThermalPrefixV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical BigOperators

namespace SKUpper.Route
open private tiedFour_occupied_nil from SKUpper.Route.TaggedTiedFourFrontierOccurrences
open private mem_tiedFourLeft_iff mem_tiedFourRight_iff
  from SKUpper.Route.TaggedTiedFourOccurrenceCardinality
open private observationCommonLevel_le_depthV3 from SKUpper.MarkedAdapters.NativeThermalPrefixV3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem occupied_eval_empty (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (Q : ℕ → Level) (a : Level) (x : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    (scalarOccupiedForkTree T []).eval D g Q a x = 1 := by
  rw [tiedFour_occupied_nil]
  exact scalarCutTransition_const D hR g a 1 a.property.2 1 x

private theorem occupied_eval_oneKey {ι : Type*} [Fintype ι]
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : Couplings 1) (Q : ℕ → Level)
    (a : Level) (x : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T))
    (key : SpinAddress T → ι) (one : ∀ z ∈ L, ∀ w ∈ L, key z = key w) :
    (scalarOccupiedForkTree T L).eval D g Q a x =
      ∏ i : ι, (scalarOccupiedForkTree T (L.filter fun z => decide (key z = i))).eval D g Q a x := by
  by_cases hL : L = []
  · simp only [hL,List.filter_nil,occupied_eval_empty D hR,Finset.prod_const_one]
  · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil L hL
    symm
    rw [Finset.prod_eq_single (key z)]
    · congr 1
      exact congrArg (scalarOccupiedForkTree T)
        (List.filter_eq_self.mpr (fun w hw => decide_eq_true (one w hw z hz)))
    · intro i _ hi
      have h : (L.filter fun w => decide (key w = i)) = [] := List.filter_eq_nil_iff.mpr (by
        intro w hw hwi
        exact hi ((of_decide_eq_true hwi).symm.trans (one w hw z hz)))
      rw [h,occupied_eval_empty D hR]
    · exact fun h => (h (Finset.mem_univ _)).elim

private theorem leftLeaves_filter_key {α β : Type} {ι : Type*} (L : List (α ⊕ β))
    (key : α ⊕ β → ι) (i : ι) :
    reservedScalarLeftLeavesV5 (L.filter fun z => decide (key z = i)) =
      (reservedScalarLeftLeavesV5 L).filter fun z => decide (key (.inl z) = i) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    unfold reservedScalarLeftLeavesV5 at ih
    cases z with
    | inl l => by_cases h : key (.inl l) = i <;> simp [reservedScalarLeftLeavesV5,h,ih]
    | inr r => by_cases h : key (.inr r) = i <;> simp [reservedScalarLeftLeavesV5,h,ih]

private theorem rightLeaves_filter_key {α β : Type} {ι : Type*} (L : List (α ⊕ β))
    (key : α ⊕ β → ι) (i : ι) :
    reservedScalarRightLeavesV5 (L.filter fun z => decide (key z = i)) =
      (reservedScalarRightLeavesV5 L).filter fun z => decide (key (.inr z) = i) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    unfold reservedScalarRightLeavesV5 at ih
    cases z with
    | inl l => by_cases h : key (.inl l) = i <;> simp [reservedScalarRightLeavesV5,h,ih]
    | inr r => by_cases h : key (.inr r) = i <;> simp [reservedScalarRightLeavesV5,h,ih]

theorem scalarOccupiedForkTree_eval_eq_keyProduct {ι : Type*} [Fintype ι]
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : Couplings 1) (Q : ℕ → Level)
    (hQ : Antitone Q) (a : Level) (x : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) (key : SpinAddress T → ι)
    (lower : ∀ z ∈ L, ∀ w ∈ L, a ≤ meetLevel Q z w)
    (groups : ∀ z ∈ L, ∀ w ∈ L, key z = key w ↔ a < meetLevel Q z w) :
    (scalarOccupiedForkTree T L).eval D g Q a x =
      ∏ i : ι, (scalarOccupiedForkTree T (L.filter fun z => decide (key z = i))).eval D g Q a x := by
  induction T with
  | leaf =>
    exact occupied_eval_oneKey D hR g Q a x _ L key (fun z _ w _ => congrArg key (Subsingleton.elim z w))
  | advance _ ih => exact ih L key lower groups
  | @fork depth U V ihU ihV =>
    let A := reservedScalarLeftLeavesV5 L
    let B := reservedScalarRightLeavesV5 L
    let ka (z : SpinAddress U) := key (.inl z)
    let kb (z : SpinAddress V) := key (.inr z)
    let fa (i : ι) := A.filter fun z => decide (ka z = i)
    let fb (i : ι) := B.filter fun z => decide (kb z = i)
    have evalA := ihU A ka
      (fun z hz w hw => lower (.inl z) ((mem_tiedFourLeft_iff L z).1 hz)
        (.inl w) ((mem_tiedFourLeft_iff L w).1 hw))
      (fun z hz w hw => groups (.inl z) ((mem_tiedFourLeft_iff L z).1 hz)
        (.inl w) ((mem_tiedFourLeft_iff L w).1 hw))
    have evalB := ihV B kb
      (fun z hz w hw => lower (.inr z) ((mem_tiedFourRight_iff L z).1 hz)
        (.inr w) ((mem_tiedFourRight_iff L w).1 hw))
      (fun z hz w hw => groups (.inr z) ((mem_tiedFourRight_iff L z).1 hz)
        (.inr w) ((mem_tiedFourRight_iff L w).1 hw))
    have main : scalarOccupiedForkTree (.fork U V) L =
        if A = [] then scalarOccupiedForkTree V B else if B = [] then scalarOccupiedForkTree U A
        else .fork depth (scalarOccupiedForkTree U A) (scalarOccupiedForkTree V B) := rfl
    have filtered (i : ι) : scalarOccupiedForkTree (.fork U V) (L.filter fun z => decide (key z = i)) =
        if fa i = [] then scalarOccupiedForkTree V (fb i) else if fb i = [] then scalarOccupiedForkTree U (fa i)
        else .fork depth (scalarOccupiedForkTree U (fa i)) (scalarOccupiedForkTree V (fb i)) := by
      simp only [scalarOccupiedForkTree,leftLeaves_filter_key,rightLeaves_filter_key,fa,fb,ka,kb,A,B]
    by_cases hA : A = []
    · have hempty (i : ι) : fa i = [] := by simp [fa,hA]
      simp_rw [main,filtered,hA,hempty,ite_true]
      exact evalB
    · by_cases hB : B = []
      · have hempty (i : ι) : fb i = [] := by simp [fb,hB]
        have left (i : ι) : scalarOccupiedForkTree (.fork U V) (L.filter fun z => decide (key z = i)) =
            scalarOccupiedForkTree U (fa i) := by
          rw [filtered,hempty]
          by_cases he : fa i = [] <;> simp [he,tiedFour_occupied_nil]
        simp_rw [main, left, hA, hB, ite_false, ite_true]
        exact evalA
      · by_cases paid : Q depth = a
        · have evalMain : (scalarOccupiedForkTree (.fork U V) L).eval D g Q a x =
              (scalarOccupiedForkTree U A).eval D g Q a x * (scalarOccupiedForkTree V B).eval D g Q a x := by
            rw [main,ite_eq_right hA,ite_eq_right hB,ScalarOccupiedForkTree.eval,paid]
            exact scalarCutTransition_self D g a _
              (((scalarOccupiedForkTree U A).measurable_eval D hR g Q a).mul
                ((scalarOccupiedForkTree V B).measurable_eval D hR g Q a)) x
          rw [evalMain,evalA,evalB,←Finset.prod_mul_distrib]
          apply Finset.prod_congr rfl
          intro i _
          change (scalarOccupiedForkTree U (fa i)).eval D g Q a x *
            (scalarOccupiedForkTree V (fb i)).eval D g Q a x = _
          by_cases eA : fa i = []
          · rw [filtered,ite_eq_left eA,eA,occupied_eval_empty D hR,one_mul]
          · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ eA
            have zA := List.mem_filter.mp hz
            have eB : fb i = [] := by
              by_contra h
              obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ h
              have wB := List.mem_filter.mp hw
              have keys : key (.inl z) = key (.inr w) := (of_decide_eq_true zA.2).trans (of_decide_eq_true wB.2).symm
              have ne := (groups (.inl z) ((mem_tiedFourLeft_iff L z).1 zA.1)
                (.inr w) ((mem_tiedFourRight_iff L w).1 wB.1)).1 keys
              change a < Q depth at ne
              exact (lt_irrefl a) (paid ▸ ne)
            rw [filtered,ite_eq_right eA,ite_eq_left eB,eB,occupied_eval_empty D hR,mul_one]
        · obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil A hA
          obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil B hB
          have cross : a ≤ Q depth := lower (.inl z) ((mem_tiedFourLeft_iff L z).1 hz)
            (.inr w) ((mem_tiedFourRight_iff L w).1 hw)
          have one (z) (hz : z ∈ L) (w) (hw : w ∈ L) : key z = key w :=
            (groups z hz w hw).2 ((lt_of_le_of_ne cross (Ne.symm paid)).trans_le
              (hQ (observationCommonLevel_le_depthV3 (.fork U V) z w)))
          exact occupied_eval_oneKey D hR g Q a x _ L key one

end SKUpper.Route
