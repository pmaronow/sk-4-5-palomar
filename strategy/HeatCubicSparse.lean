module
public import KCompactWindowFrame
public import HeatCubicAbsWindow

@[expose] public section

open Set Filter MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat.CompactTree
noncomputable section

variable {X : Type}

theorem abs_parity (T : CompactTree X) : |T.parity|=1 := by
  simp only [parity,abs_pow,abs_neg,abs_one,one_pow]

theorem run_abs_forkPotential_product (v : CompactWeights) [IsFiniteMeasure v.free]
    (he : v.left=v.right) (hm : v.free.real univ≤1) (hw : ∀ q,v.right q∈Icc (0:ℝ) 1)
    (a : ClockLevel) (l : List X) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied) (s : ℕ)
    (hs : T.size+2*l.length ≤ s) (f g : ClockLevel → ℝ) (hf : ∀ q,0≤f q) (hg : ∀ q,0≤g q)
    (hi : Integrable f v.free) (hj : Integrable g v.free) (hij : Integrable (fun q => f q*g q) v.free)
    {B C : ℝ} (hB : 0≤B) (hC : 0≤C) (F : CompactTree X → ℝ)
    (hP : ∀ U,|F U| ≤ forkPotential f B U*forkPotential g C U) :
    let E := ∫ q,f q ∂v.free
    let G := ∫ q,g q ∂v.free
    let M := ∫ q,f q*g q ∂v.free
    |T.run v a l F|≤(4*(s:ℝ)^2)^l.length*
      ((forkPotential f B T+l.length*E)*(forkPotential g C T+l.length*G)+l.length*M) := by
  have h := runPositive_abs_forkPotential_product v hm hw a l T ho hL s hs f g hf hg hi hj hij hB hC
    (fun U => U.parity*F U) (fun U => by simpa only [abs_mul,abs_parity,one_mul] using hP U)
  rw [runPositive_eq v he,abs_mul,abs_parity,one_mul] at h
  simp only [← mul_assoc,parity_mul_self,one_mul] at h
  exact h

theorem windowForks_eq_zero_of_disjoint (T : CompactTree X) (J : Set ClockLevel)
    (h : ∀ q∈T.forkNodes,q∉J) : T.windowForks J=0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro q hq
  obtain ⟨hJ,hT⟩ := (T.mem_windowForks J q).mp hq
  exact h q hT hJ

theorem run_abs_window_paid (v : CompactWeights) [IsFiniteMeasure v.free]
    (he : v.left=v.right) (hm : v.free.real univ≤1) (hw : ∀ q,v.right q∈Icc (0:ℝ) 1)
    (a : ClockLevel) (l : List X) (T : CompactTree X) (ho : T.orderedForks) (hL : T.occupied) (s : ℕ)
    (hs : T.size+2*l.length ≤ s) (J : Set ClockLevel) (hJ : MeasurableSet J)
    (hNo : ∀ q∈T.forkNodes,q∉J)
    (f : ClockLevel → ℝ) (hf : ∀ q,0≤f q) (hi : Integrable f v.free)
    {B : ℝ} (hB : 0≤B) (F : CompactTree X → ℝ) (hP : ∀ U,|F U| ≤ forkPotential f B U) :
    |T.run v a l (fun U => if U.windowForks J=0 then 0 else F U)| ≤
      (4*(s:ℝ)^2)^l.length * ((forkPotential f B T+l.length*(∫ q,f q ∂v.free))*
        (l.length*v.free.real J)+l.length*(∫ q in J,f q ∂v.free)) := by
  let g : ClockLevel → ℝ := J.indicator (fun _ => 1)
  have hg (q : ClockLevel) : 0≤g q := indicator_nonneg (fun _ _ => zero_le_one) _
  have hj : Integrable g v.free := (integrable_const _).indicator hJ
  have e (q : ClockLevel) : f q*g q=J.indicator f q := by
    unfold g
    by_cases h : q∈J
    · rw [indicator_of_mem h,indicator_of_mem h,mul_one]
    · rw [indicator_of_notMem h,indicator_of_notMem h,mul_zero]
  have hij : Integrable (fun q => f q*g q) v.free := hi.indicator hJ |>.congr (.of_forall fun q => (e q).symm)
  have h0 : forkPotential g 0 T=0 := by
    unfold forkPotential
    rw [zero_add]
    exact Finset.sum_eq_zero fun q hq => indicator_of_notMem (hNo q hq) _
  have hG : (∫ q,g q ∂v.free)=v.free.real J := by
    unfold g
    rw [integral_indicator hJ,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ]
  have hM : (∫ q,f q*g q ∂v.free)=∫ q in J,f q ∂v.free := by
    simp_rw [e]
    rw [integral_indicator hJ]
  have h := run_abs_forkPotential_product v he hm hw a l T ho hL s hs f g hf hg hi hj hij hB le_rfl
    (fun U => if U.windowForks J=0 then 0 else F U) (fun U => ?_)
  · simpa only [h0,zero_add,hG,hM] using h
  · by_cases hw : U.windowForks J=0
    · rw [ite_eq_left hw,abs_zero]
      exact mul_nonneg (forkPotential_nonneg hf hB _) (forkPotential_nonneg hg le_rfl _)
    · rw [ite_eq_right hw]
      have hE : ∃ q,q∈U.windowForks J := by
        by_contra H
        push Not at H
        exact hw (Multiset.eq_zero_of_forall_notMem H)
      obtain ⟨q,hq⟩ := hE
      obtain ⟨hqJ,hqT⟩ := (U.mem_windowForks J q).mp hq
      have hge : 1≤forkPotential g 0 U := by
        unfold forkPotential
        rw [zero_add,← indicator_of_mem (f := fun _ : ClockLevel => (1:ℝ)) hqJ]
        exact Finset.single_le_sum (fun t _ => hg t) hqT
      exact (hP U).trans ((mul_one _).symm.trans_le
        (mul_le_mul_of_nonneg_left hge (forkPotential_nonneg hf hB U)))

end
end SKSharp.Heat.CompactTree
