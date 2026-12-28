module
public import HeatChoiceSupport
public import HeatCompactBound

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

variable {A B X : Type}

namespace ChoiceChart

def price (ν : Measure ClockLevel) (E : Option ClockLevel → ℝ) : ℝ :=
  E none + ∫ q, E (some q) ∂ν

theorem price_nonneg (ν : Measure ClockLevel) {E : Option ClockLevel → ℝ} (hE : ∀ q, 0≤E q) :
    0≤price ν E := add_nonneg (hE _) (integral_nonneg fun _ => hE _)

theorem apply_le_price (ν : Measure ClockLevel) (C : ChoiceChart A) (f : A → ℝ)
    {R : ℝ} (hR : 1≤R) (hC : C.goodWeights R) (E : Option ClockLevel → ℝ) (hE : ∀ q, 0≤E q)
    (hI : Integrable (fun q => E (some q)) ν) (hF : ∀ u, 0≤f u)
    (hd : C.measurableDomain) (h : C.paramSupported (fun q u => f u≤E q)) : C.apply ν f≤R*price ν E := by
  cases C with
  | atom c u =>
    exact (mul_le_mul hC.2 h (hF _) (zero_le_one.trans hR)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (integral_nonneg fun _ => hE _)) (zero_le_one.trans hR))
  | edge s u =>
    have hI' := hI.integrableOn (s := s)
    have he : (∫ q in s, f (u q) ∂ν) ≤ ∫ q in s, E (some q) ∂ν :=
      integral_mono_of_nonneg (.of_forall fun q => hF (u q)) hI' (ae_restrict_of_forall_mem hd h)
    have hi := integral_mono_measure (Measure.restrict_le_self (μ := ν) (s := s)) (.of_forall fun q => hE (some q)) hI
    exact he.trans (hi.trans ((le_add_of_nonneg_left (hE none)).trans ((one_mul _).symm.trans_le
      (mul_le_mul_of_nonneg_right hR (price_nonneg ν hE)))))

end ChoiceChart

namespace CompactTree

open ChoiceChart

mutual
  theorem choiceCharts_goodWeights (w : CompactWeights) (hw : ∀ q, w.right q ∈ Icc (0:ℝ) 1)
      (x : X) (a : ClockLevel) (T : CompactTree X) (hT : T.occupied)
      (C : ChoiceChart (CompactTree X)) (hC : C∈choiceCharts w x a T) : C.goodWeights T.size := by
    cases T with
    | leaf A =>
      simp only [choiceCharts,List.mem_cons,List.not_mem_nil,or_false] at hC
      rcases hC with rfl|rfl
      · exact ⟨zero_le_one,by simp [CompactTree.size]⟩
      · trivial
    | fork q ts =>
      simp only [choiceCharts,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hC
      rcases hC with (rfl|rfl)|⟨B,hB,rfl⟩
      · have hlo : 0≤(ts.length:ℝ)-1 := by
          have h : 1≤ts.length := Nat.one_le_iff_ne_zero.mpr hT.1
          linarith only [show (1:ℝ)≤ts.length by exact_mod_cast h]
        have hhi : (ts.length:ℝ)-1≤(CompactTree.fork q ts).size := by
          have h : (ts.length:ℝ)≤ts.size := by exact_mod_cast ts.length_le_size
          simp only [CompactTree.size,Nat.cast_add,Nat.cast_one]
          linarith
        exact ⟨mul_nonneg hlo (hw q).1,((mul_le_mul_of_nonneg_left (hw q).2 hlo).trans_eq (mul_one _)).trans hhi⟩
      · trivial
      · exact (goodWeights_map ..).mpr ((forestChoiceCharts_goodWeights w hw x q ts hT.2 B hB).mono
          (by simp [CompactTree.size]))
  termination_by structural T

  theorem forestChoiceCharts_goodWeights (w : CompactWeights) (hw : ∀ q, w.right q ∈ Icc (0:ℝ) 1)
      (x : X) (a : ClockLevel) (T : CompactForest X) (hT : T.occupied)
      (C : ChoiceChart (CompactForest X)) (hC : C∈forestChoiceCharts w x a T) : C.goodWeights T.size := by
    cases T with
    | nil => cases hC
    | cons T ts =>
      simp only [forestChoiceCharts,List.mem_append,List.mem_map] at hC
      rcases hC with ⟨C,hC,rfl⟩|⟨C,hC,rfl⟩
      · exact (goodWeights_map ..).mpr ((choiceCharts_goodWeights w hw x a T hT.1 C hC).mono
          (by simp [CompactForest.size]))
      · exact (goodWeights_map ..).mpr ((forestChoiceCharts_goodWeights w hw x a ts hT.2 C hC).mono
          (by simp [CompactForest.size]))
  termination_by structural T
end

theorem choosePositive_nonneg (w : CompactWeights) (hw : ∀ q, w.right q∈Icc (0:ℝ) 1)
    (x : X) (a : ClockLevel) (T : CompactTree X) (hL : T.occupied) (f : CompactTree X → ℝ)
    (hf : ∀ u, 0≤f u) : 0≤choosePositive w x a T f := by
  rw [← choiceCharts_sum]
  apply List.sum_nonneg
  intro u hu
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hu
  have h := choiceCharts_goodWeights w hw x a T hL C hC
  cases C with
  | atom c u => exact mul_nonneg h.1 (hf u)
  | edge s u => exact integral_nonneg fun q => hf (u q)

theorem choosePositive_price (w : CompactWeights) (hw : ∀ q, w.right q∈Icc (0:ℝ) 1)
    (x : X) (a : ClockLevel) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied)
    (f : CompactTree X → ℝ) (hf : ∀ u, 0≤f u) (E : Option ClockLevel → ℝ) (hE : ∀ q, 0≤E q)
    (hI : Integrable (fun q => E (some q)) w.free)
    (h : ∀ q u, ChoiceResult x a T q u → f u≤E q) :
    choosePositive w x a T f ≤ (2*(T.size:ℝ)^2)*price w.free E := by
  rw [← choiceCharts_sum]
  have hR : (1:ℝ)≤T.size := by exact_mod_cast T.size_pos
  have hp (C : ChoiceChart (CompactTree X)) (hC : C∈choiceCharts w x a T) :
      C.apply w.free f ≤ (T.size:ℝ)*price w.free E :=
    C.apply_le_price w.free f hR (choiceCharts_goodWeights w hw x a T hL C hC) E hE hI hf
      (choiceCharts_supported w x a T ho hL C hC).1 ((choiceCharts_supported w x a T ho hL C hC).2.mono h)
  calc
    _ ≤ (((choiceCharts w x a T).map (fun _ => (T.size:ℝ)*price w.free E)).sum) :=
      by
        generalize he : choiceCharts w x a T = l at hp ⊢
        clear he
        induction l with
        | nil => exact le_rfl
        | cons C l ih =>
          simpa only [List.map_cons,List.sum_cons] using add_le_add (hp C List.mem_cons_self)
            (ih (fun C hC => hp C (List.mem_cons_of_mem _ hC)))
    _ = _ := by
      rw [List.map_const',List.sum_replicate,choiceCharts_length,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring

theorem choosePositive_pair_price (w : CompactWeights) (hw : ∀ q, w.right q∈Icc (0:ℝ) 1)
    (x y : X) (a : ClockLevel) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied)
    (f : CompactTree X → ℝ) (hf : ∀ u, 0≤f u) (E : Option ClockLevel → Option ClockLevel → ℝ)
    (hE : ∀ q r, 0≤E q r) (hI : ∀ q, Integrable (fun r => E q (some r)) w.free)
    (hI' : Integrable (fun q => price w.free (E (some q))) w.free)
    (h : ∀ q U, ChoiceResult x a T q U → ∀ r V, ChoiceResult y a U r V → f V≤E q r) :
    runPositive w a [x,y] T f ≤ (4*(T.size:ℝ)^2*((T.size:ℝ)+2)^2) *
      price w.free (fun q => price w.free (E q)) := by
  let b := 2*((T.size:ℝ)+2)^2
  let F (U : CompactTree X) := if U.occupied then choosePositive w y a U f else 0
  have hF : ∀ U, 0≤F U := by
    intro U
    unfold F
    split
    · exact choosePositive_nonneg w hw y a U ‹_› f hf
    · exact le_rfl
  have he : choosePositive w x a T (fun U => choosePositive w y a U f) = choosePositive w x a T F := by
    rw [← choiceCharts_sum,← choiceCharts_sum]
    apply congrArg List.sum
    apply List.map_congr_left
    intro C hC
    obtain ⟨hd,hc⟩ := choiceCharts_supported w x a T ho hL C hC
    refine C.apply_congr w.free hd ?_
    cases C with
    | atom c u => exact (ite_eq_left hc.occupied).symm
    | edge d u => intro q hq; exact (ite_eq_left (hc q hq).occupied).symm
  have h' := choosePositive_price w hw x a T ho hL F hF (fun q => b * price w.free (E q))
    (fun q => mul_nonneg (by positivity) (price_nonneg _ (hE q))) (hI'.const_mul b) ?_
  · change choosePositive w x a T (fun U => choosePositive w y a U f) ≤ _
    rw [he]
    unfold price at h' ⊢
    rw [integral_const_mul] at h'
    exact h'.trans_eq (by unfold b; ring)
  · intro q U hU
    unfold F
    rw [ite_eq_left hU.occupied]
    refine (choosePositive_price w hw y a U hU.ordered hU.occupied f hf (E q) (hE q) (hI q) (h q U hU)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (price_nonneg _ (hE q))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hU.size) _) (by norm_num)

end CompactTree
end
end SKSharp.Heat
