module
public import HeatCubicWindowPrice

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

variable {X A : Type}

theorem ChoiceChart.apply_abs_le_price (ν : Measure ClockLevel) (C : ChoiceChart A)
    (f : A → ℝ) {R : ℝ} (hR : 1≤R) (hW : C.goodWeights R)
    (E : Option ClockLevel → ℝ) (hE : ∀ q,0≤E q)
    (hI : Integrable (fun q => E (some q)) ν) (hd : C.measurableDomain)
    (h : C.paramSupported (fun q u => |f u|≤E q)) :
    |C.apply ν f|≤R*ChoiceChart.price ν E := by
  cases C with
  | atom c u =>
    change |c*f u|≤_
    rw [abs_mul,abs_of_nonneg hW.1]
    exact (mul_le_mul hW.2 h (abs_nonneg _) (zero_le_one.trans hR)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (integral_nonneg fun _ => hE _)) (zero_le_one.trans hR))
  | edge s u =>
    change |∫ q in s,f (u q) ∂ν|≤_
    have he : (∫ q in s,|f (u q)| ∂ν)≤∫ q in s,E (some q) ∂ν :=
      integral_mono_of_nonneg (.of_forall fun q => abs_nonneg (f (u q))) hI.integrableOn (ae_restrict_of_forall_mem hd h)
    have hi := integral_mono_measure (Measure.restrict_le_self (μ := ν) (s := s)) (.of_forall fun q => hE (some q)) hI
    exact abs_integral_le_integral_abs.trans (he.trans (hi.trans ((le_add_of_nonneg_left (hE none)).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hR (ChoiceChart.price_nonneg ν hE))))))

namespace CompactTree

open ChoiceChart

theorem choosePositive_abs_price (w : CompactWeights) (hw : ∀ q,w.right q∈Icc (0:ℝ) 1)
    (x : X) (a : ClockLevel) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied)
    (f : CompactTree X → ℝ) (E : Option ClockLevel → ℝ) (hE : ∀ q,0≤E q)
    (hI : Integrable (fun q => E (some q)) w.free)
    (h : ∀ q U,ChoiceResult x a T q U → |f U|≤E q) :
    |choosePositive w x a T f|≤(2*(T.size:ℝ)^2)*price w.free E := by
  rw [← choiceCharts_sum]
  have hR : (1:ℝ)≤T.size := by exact_mod_cast T.size_pos
  have hp (C : ChoiceChart (CompactTree X)) (hC : C∈choiceCharts w x a T) :
      |C.apply w.free f|≤(T.size:ℝ)*price w.free E :=
    C.apply_abs_le_price w.free f hR (choiceCharts_goodWeights w hw x a T hL C hC) E hE hI
      (choiceCharts_supported w x a T ho hL C hC).1 ((choiceCharts_supported w x a T ho hL C hC).2.mono h)
  calc
    _ ≤ (((choiceCharts w x a T).map (fun _ => (T.size:ℝ)*price w.free E)).sum) :=
      by
        generalize he : choiceCharts w x a T = l at hp ⊢
        clear he
        induction l with
        | nil => exact abs_zero.le
        | cons C l ih =>
          simp only [List.map_cons,List.sum_cons]
          exact (abs_add_le _ _).trans (add_le_add (hp C List.mem_cons_self) (ih fun C hC => hp C (List.mem_cons_of_mem _ hC)))
    _ = _ := by
      rw [List.map_const',List.sum_replicate,choiceCharts_length,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring

end CompactTree
end
end SKSharp.Heat
