module
public import HeatCubicWindowMotion
public import HeatCubicWeightRun

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open CompactTree CompactShape

variable {X : Type}

private theorem finset_measure_zero (ν : Measure ClockLevel) (hν : ∀ q,ν {q}=0)
    (R : Finset ClockLevel) : ν (R : Set ClockLevel)=0 := by
  induction R using Finset.induction_on with
  | empty => simp only [Finset.coe_empty,measure_empty]
  | insert q R _ ih =>
    rw [Finset.coe_insert]
    exact nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by
      change ν {q}+ν (R : Set ClockLevel)≤0
      rw [hν,ih,zero_add]))

private theorem omitWindow_ignore_nodes (w : CompactWeights) (ha : ∀ q,w.free {q}=0)
    (J : Set ClockLevel) (R : Finset ClockLevel) :
    w.omitWindow (J\(R : Set ClockLevel))=w.omitWindow J := by
  have hR : ∀ᵐ p ∂w.free,p∉(R : Set ClockLevel) := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using finset_measure_zero w.free ha R
  have hEq : (J\(R : Set ClockLevel))ᶜ =ᵐ[w.free] Jᶜ := by
    filter_upwards [hR] with q hq
    apply propext
    simp only [mem_compl_iff,mem_sdiff,hq,not_false_eq_true,and_true]
  exact congrArg (fun ν => CompactWeights.mk ν w.left w.right) (Measure.restrict_congr_set hEq)

theorem CompactWeights.ofFree_cdf_range (s : ℝ) (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hs : 0 ≤ s) (hν : s+ν.real univ ≤ 1) (q : ClockLevel) :
    (CompactWeights.ofFree s ν).right q∈Icc (0:ℝ) 1 := by
  change s+ν.real (Iic q)∈Icc (0:ℝ) 1
  exact ⟨add_nonneg hs measureReal_nonneg,
    (add_le_add_right (measureReal_mono (μ := ν) (subset_univ _) (measure_ne_top _ _)) s).trans hν⟩

set_option maxHeartbeats 1400000 in
theorem CompactTree.run_omitWindow_abs (ν : Measure ClockLevel) [IsFiniteMeasure ν]
    (hν : ∀ q,ν {q}=0) (s : ℝ) (hs : 0 ≤ s) (hm : s+ν.real univ ≤ 1)
    (a : ClockLevel) (l : List X) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied) (b : ℕ)
    (hb : T.size+2*l.length ≤ b) (f : ClockLevel → ℝ) (hf : ∀ q,0≤f q) (hi : Integrable f ν)
    {B C : ℝ} (hB : 0≤B) (hC : 0≤C) (J : Set ClockLevel) (hJ : MeasurableSet J)
    (F : CompactTree X → ℝ) (hF : TreeTestMeasurable (fun _ : Unit => F))
    (hFC : ∀ U,‖F U‖ ≤ C) (hP : ∀ U,|F U|≤forkPotential f B U) :
    let w := CompactWeights.ofFree s ν
    |T.run w a l F-T.run (w.omitWindow J) a l F| ≤
      (4*(b:ℝ)^2)^l.length * ((forkPotential f B T+l.length*(∫ q,f q ∂ν))*
        (l.length*ν.real J)+l.length*(∫ q in J,f q ∂ν)) := by
  let w := CompactWeights.ofFree s ν
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure ν)
  have he : w.left=w.right := CompactWeights.ofFree_cdf_eq s ν hν
  have hm' : w.free.real univ ≤ 1 := by change ν.real univ ≤ 1; linarith
  have hw := CompactWeights.ofFree_cdf_range s ν hs hm
  have hwB := bounded_one w he hm' hw
  let I := J\(T.forkNodes : Set ClockLevel)
  have hI : MeasurableSet I := hJ.diff (T.forkNodes.finite_toSet.measurableSet)
  have hNo (p : ClockLevel) (hp : p∈T.forkNodes) : p∉I := fun h => h.2 hp
  let G (U : CompactTree X) := if U.windowForks I=0 then F U else 0
  have hGM : TreeTestMeasurable (fun _ : Unit => G) := by
    intro S
    exact (hF S).ite (measurable_snd (measurable_window_empty I hI S)) measurable_const
  have hG (U : CompactTree X) : ‖G U‖ ≤ C := by
    unfold G
    split_ifs
    · exact hFC U
    · simpa only [norm_zero] using hC
  have hG₀ : T.run w a l G=T.run (w.omitWindow J) a l F := by
    rw [← omitWindow_ignore_nodes w hν J T.forkNodes,
      ← T.run_restrict_window w I hI a l F,windowForks_eq_zero_of_disjoint T I hNo]
  have hsub : (fun U => F U-G U)=(fun U => if U.windowForks I=0 then 0 else F U) := by
    funext U
    unfold G
    by_cases h : U.windowForks I=0 <;> simp only [h,ite_true,ite_false,sub_self,sub_zero]
  have hLin := T.run_static_sub w hwB hC
    (CompactWeights.ofFree_left_measurable s ν) (CompactWeights.ofFree_right_measurable s ν) a l F G hF hGM hFC hG
  rw [hsub,hG₀] at hLin
  change |T.run w a l F-T.run (w.omitWindow J) a l F|≤_
  rw [←hLin]
  refine (run_abs_window_paid w he hm' hw a l T ho hL b hb I hI hNo f hf hi hB F hP).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · have hNonnegE : 0≤∫ q,f q ∂ν := integral_nonneg hf
    have hPrice : w.free.real I≤ν.real J :=
      measureReal_mono (μ := ν) (show I⊆J from sdiff_subset) (measure_ne_top _ _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPrice (Nat.cast_nonneg _))
      (add_nonneg (forkPotential_nonneg hf hB T) (mul_nonneg (Nat.cast_nonneg _) hNonnegE))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact integral_mono_measure (Measure.restrict_mono sdiff_subset le_rfl)
      (.of_forall hf) hi.integrableOn

end
end SKSharp.Heat
