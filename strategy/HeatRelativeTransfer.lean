module
public import HeatFiniteRemainder

@[expose] public section

open Set MeasureTheory Multiset
open scoped Classical BigOperators

namespace SKSharp.Heat
noncomputable section

open FourPapersCommon QuantitativePaper SpinGlass.Targets Signed Cavity

namespace Cascade
variable {X S I : Type} [Fintype S] [Fintype I] (d : Cascade S I X)

theorem assignment_value_nonneg {M : Finset X} (a : Assignment S M) (hobs : ∀ x s, 0 ≤ d.observation x s)
    (j : ℕ) (u : ℝ) (T : Signed.Tree X j) (H : FiniteStateField S) :
    0 ≤ (d.observe (indicatorObs d.observation M a)).value j u T H := by
  apply value_nonneg
  intro x σ
  by_cases hx : x ∈ M
  · simp only [observe,indicatorObs,dite_eq_left hx,stateIndicator]
    split <;> norm_num
  · simpa only [observe,indicatorObs,dite_eq_right hx] using hobs x σ

theorem jointMoment_nonneg {M : Finset X} {F : Assignment S M → ℝ}
    (hF : ∀ a, 0 ≤ F a) (hobs : ∀ x s, 0 ≤ d.observation x s)
    (j : ℕ) (u : ℝ) (T : Signed.Tree X j) (H : FiniteStateField S) :
    0 ≤ d.jointMoment M F j u T H := by
  unfold jointMoment
  exact Finset.sum_nonneg (fun a _ => mul_nonneg (hF a) (d.assignment_value_nonneg a hobs j u T H))

theorem abs_jointMoment_le {M : Finset X} {F G : Assignment S M → ℝ}
    (hF : ∀ a, |F a| ≤ G a) (hobs : ∀ x s, 0 ≤ d.observation x s)
    (j : ℕ) (u : ℝ) (T : Signed.Tree X j) (H : FiniteStateField S) :
    |d.jointMoment M F j u T H| ≤ d.jointMoment M G j u T H := by
  unfold jointMoment
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have ha := d.assignment_value_nonneg a hobs j u T H
  rw [abs_mul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_right (hF a) ha

end Cascade

namespace SKRow.Schedule

variable {n k : ℕ} (P : Schedule n k) {X : Type}

theorem effectiveCharge_abs (hn : 0 < n) (hα : P.alpha ≠ 0) {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1)
    (σ τ : Configuration n) :
    |P.alpha/2*(overlap n σ τ-P.effectiveCenter q)| ≤ P.scalarRate := by
  let r := overlap n σ τ
  have hr : -1 ≤ r ∧ r ≤ 1 := abs_le.mp (abs_overlap_le_one hn σ τ)
  have hp := P.clock_range hq
  have hA := P.alpha_nonneg
  have hC := P.fieldRate_nonneg
  have hD := P.scalarRate_nonneg
  change |(P.alpha/2)*(r-P.effectiveCenter q)| ≤ P.scalarRate
  have hscale : (P.alpha/2)*(r-P.effectiveCenter q) =
      (P.alpha*r+P.fieldRate*q-P.scalarRate*P.clock q)/2 := by
    unfold effectiveCenter
    field_simp [hα]
    ring
  have hra₁ : -P.alpha ≤ P.alpha*r := by simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left hr.1 hA
  have hra₂ : P.alpha*r ≤ P.alpha := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hr.2 hA
  have hqc₁ : 0 ≤ P.fieldRate*q := mul_nonneg hC hq.1
  have hqc₂ : P.fieldRate*q ≤ P.fieldRate := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hq.2 hC
  have hpd₁ : 0 ≤ P.scalarRate*P.clock q := mul_nonneg hD hp.1
  have hpd₂ : P.scalarRate*P.clock q ≤ P.scalarRate := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp.2 hD
  rw [hscale,abs_le]
  constructor <;> linarith [show P.scalarRate = P.fieldRate+P.alpha from rfl]

theorem one_jointValue_nonneg {M : Finset X} {F : Assignment (Configuration (n+1)) M → ℝ}
    (hF : ∀ a, 0 ≤ F a) (ζ : ℝ) (T : Signed.Tree X P.rootIndex) :
    0 ≤ P.jointValue (fun _ _ => 1) M F ζ T 0 := by
  rw [P.jointValue_eq_jointMoment]
  exact Cascade.jointMoment_nonneg _ hF (fun _ _ => zero_le_one) _ _ _ _

theorem one_jointValue_abs_le {M : Finset X} {F G : Assignment (Configuration (n+1)) M → ℝ}
    (hF : ∀ a, |F a| ≤ G a) (ζ : ℝ) (T : Signed.Tree X P.rootIndex) :
    |P.jointValue (fun _ _ => 1) M F ζ T 0| ≤ P.jointValue (fun _ _ => 1) M G ζ T 0 := by
  rw [P.jointValue_eq_jointMoment,P.jointValue_eq_jointMoment]
  exact Cascade.abs_jointMoment_le _ hF (fun _ _ => zero_le_one) _ _ _ _

theorem jointValue_const_mul (obs : X → Configuration (n+1) → ℝ) (M : Finset X)
    (F : Assignment (Configuration (n+1)) M → ℝ) (c ζ : ℝ) (T : Signed.Tree X P.rootIndex) :
    P.jointValue obs M (fun a => c*F a) ζ T 0 = c*P.jointValue obs M F ζ T 0 := by
  unfold jointValue
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)

theorem jointValue_one_prune {M : Finset X} (F : Assignment (Configuration (n+1)) M → ℝ)
    (ζ : ℝ) {A B : Signed.Tree X P.rootIndex}
    (hAB : prune (fun x => x∈M) P.rootIndex A = prune (fun x => x∈M) P.rootIndex B) :
    P.jointValue (fun _ _ => 1) M F ζ A 0 = P.jointValue (fun _ _ => 1) M F ζ B 0 := by
  let d := P.actualCascade (X := X) (fun _ _ => 1) ζ
  have he (T : Signed.Tree X P.rootIndex) :
      d.jointMoment M F P.depth (P.mass P.rootIndex) (T ::ₘ 0) 0 =
        d.jointMoment M F P.depth (P.mass P.rootIndex) (prune (fun x => x∈M) P.depth (T ::ₘ 0)) 0 :=
    d.jointMoment_prune M F (fun x => x∈M) (fun _ hx => hx) (fun _ _ => rfl) _ _ _ _
  rw [P.jointValue_eq_jointMoment,P.jointValue_eq_jointMoment]
  change d.jointMoment M F P.depth (P.mass P.rootIndex) (A ::ₘ 0) 0 =
    d.jointMoment M F P.depth (P.mass P.rootIndex) (B ::ₘ 0) 0
  rw [he A,he B]
  have hp : prune (fun x => x∈M) P.depth (A ::ₘ 0) = prune (fun x => x∈M) P.depth (B ::ₘ 0) := by
    change prune (fun x => x∈M) (P.rootIndex+1) (A ::ₘ 0) = prune (fun x => x∈M) (P.rootIndex+1) (B ::ₘ 0)
    rw [prune,prune,trim_cons,trim_cons]
    rw [show prune (fun x => x∈M) P.rootIndex A = prune (fun x => x∈M) P.rootIndex B from hAB]
  rw [hp]

theorem jointValue_pair_ignore {M : Finset X} (F : Assignment (Configuration (n+1)) M → ℝ)
    {x y : X} (hx : x ∉ insert y M) (hy : y ∉ M) (ζ : ℝ) {A B : Signed.Tree X P.rootIndex}
    (hAₓ : x ∉ Signed.labels P.rootIndex A) (hAᵧ : y ∉ Signed.labels P.rootIndex A)
    (hxy : x ≠ y) (hB : Reach P.rootIndex [x,y] A B) :
    P.jointValue (fun _ _ => 1) (insert x (insert y M))
      (fun a => F ((assignmentInsert M hy ((assignmentInsert (insert y M) hx a).2)).2)) ζ B 0 =
      P.jointValue (fun _ _ => 1) M F ζ A 0 := by
  let d := P.actualCascade (X := X) (fun _ _ => 1) ζ
  have hlabel : Signed.labels P.rootIndex B = x ::ₘ y ::ₘ Signed.labels P.rootIndex A := by
    rw [MarkedNames.reach_labels hB]
    change (x ::ₘ y ::ₘ 0) + Signed.labels P.rootIndex A = _
    rw [cons_add,cons_add,zero_add]
  have hLₓ : (Signed.labels P.depth (B ::ₘ 0)).count x = 1 := by
    rw [P.root_labels,hlabel]
    simp [count_cons_of_ne hxy, count_eq_zero.mpr hAₓ]
  have hLᵧ : (Signed.labels P.depth (B ::ₘ 0)).count y = 1 := by
    rw [P.root_labels,hlabel]
    simp [count_cons_of_ne hxy.symm, count_eq_zero.mpr hAᵧ]
  have hP : prune (fun z => z∈M) P.rootIndex B = prune (fun z => z∈M) P.rootIndex A :=
    hB.forget _ (fun z hz => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl
      · exact fun h => hx (Finset.mem_insert_of_mem h)
      · exact hy)
  calc
    _ = P.jointValue (fun _ _ => 1) M F ζ B 0 := by
      rw [P.jointValue_eq_jointMoment,P.jointValue_eq_jointMoment]
      change d.jointMoment _ _ _ _ _ _ = d.jointMoment _ _ _ _ _ _
      rw [d.jointMoment_insert_ignore (insert y M) hx (fun a => F ((assignmentInsert M hy a).2))
          P.depth (P.mass P.rootIndex) (B ::ₘ 0) hLₓ rfl 0,
        d.jointMoment_insert_ignore M hy F P.depth (P.mass P.rootIndex) (B ::ₘ 0) hLᵧ rfl 0]
    _ = _ := P.jointValue_one_prune F ζ hP

set_option maxHeartbeats 1400000 in
theorem jointValue_transfer (hn : 0 < n) (hα : P.alpha ≠ 0) {M : Finset X}
    (F : Assignment (Configuration (n+1)) M → ℝ) (hF : ∀ a, 0 ≤ F a)
    {x y : X} (hxy : x ≠ y) (A : Signed.Tree X P.rootIndex) (hLive : Live P.rootIndex A)
    (hAₓ : x ∉ Signed.labels P.rootIndex A) (hAᵧ : y ∉ Signed.labels P.rootIndex A)
    (hM : ∀ x∈M, x ∈ Signed.labels P.rootIndex A) {ζ : ℝ} (hζ : ζ∈I) :
    P.jointValue (fun _ _ => 1) M F ζ A 0 ≤
      partitionLoss P.scalarRate (leaves P.rootIndex A) * P.jointValue (fun _ _ => 1) M F 1 A 0 := by
  let J (t : ℝ) := P.jointValue (fun _ _ => 1) M F t A 0
  let G (t : ℝ) (B : Signed.Tree X P.rootIndex) :=
    (P.alpha/2)*P.centeredJointTest (fun _ _ => 1) M F P.effectiveCenter t x y B 0
  let L := many P.mass P.rootIndex (P.mass P.rootIndex) [x,y] A
  have hf : FiniteSum L := finite_many ..
  have hs : Supported L (fun B =>
      let j := pairHeight x y P.rootIndex B
      j≠0 → P.scalarRate*P.clock (P.level j) = P.fieldRate*P.level j+P.alpha*P.effectiveCenter (P.level j)) :=
    fun f g h => congrArg L (funext fun B => h B (fun _ => P.effectiveCenter_eq hα _))
  have hHeat (t : ℝ) (ht : t∈I) : HasDerivWithinAt J (L (G t)) I t := by
    have he := P.joint_derivative_centered (fun _ _ => 1) M F P.effectiveCenter hxy A hn hAₓ hAᵧ hs 0 ht
    change HasDerivWithinAt J ((P.alpha/2)*L _) I t at he
    rw [← hf.mul] at he
    exact he
  have hx : x ∉ insert y M := by
    simp only [Finset.mem_insert,not_or]
    exact ⟨hxy,fun h => hAₓ (hM _ h)⟩
  have hy : y ∉ M := fun h => hAᵧ (hM _ h)
  refine Cavity.transfer P.signedGrid hLive (l := [x,y]) (by rfl) P.scalarRate_nonneg
    (fun t _ => P.one_jointValue_nonneg hF t A) hHeat ?_ hζ
  intro t ht B hB
  unfold G
  rw [P.centeredJointTest_insert _ _ _ _ t hx hy B 0]
  dsimp only
  split_ifs with hDiag
  · rw [mul_zero,abs_zero]
    exact mul_nonneg P.scalarRate_nonneg (P.one_jointValue_nonneg hF t A)
  · rw [← P.jointValue_const_mul]
    have hb := P.one_jointValue_abs_le
      (F := fun a => P.alpha/2 * extendPairTest M F (P.effectiveCenter (P.level (pairHeight x y P.rootIndex B))) hx hy a)
      (G := fun a => P.scalarRate * F ((assignmentInsert M hy ((assignmentInsert (insert y M) hx a).2)).2))
      (fun a => ?_) t B
    · refine hb.trans_eq ?_
      rw [P.jointValue_const_mul,P.jointValue_pair_ignore F hx hy t hAₓ hAᵧ hxy hB]
    · let ax := assignmentInsert (insert y M) hx a
      let ay := assignmentInsert M hy ax.2
      have hs : |lastProduct ax.1 ay.1| = 1 := by
        unfold lastProduct
        rw [abs_mul]
        have h (s : Bool) : |Paper.spinSign s| = 1 := by cases s <;> norm_num [Paper.spinSign]
        rw [h,h,one_mul]
      change |P.alpha/2 * (F ay.2 * lastProduct ax.1 ay.1 *
        (overlap n (restConfiguration ax.1) (restConfiguration ay.1) -
          P.effectiveCenter (P.level (pairHeight x y P.rootIndex B))))| ≤ P.scalarRate * F ay.2
      rw [show P.alpha/2 * (F ay.2 * lastProduct ax.1 ay.1 *
        (overlap n (restConfiguration ax.1) (restConfiguration ay.1) -
          P.effectiveCenter (P.level (pairHeight x y P.rootIndex B)))) =
        ((P.alpha/2) * (overlap n (restConfiguration ax.1) (restConfiguration ay.1) -
          P.effectiveCenter (P.level (pairHeight x y P.rootIndex B)))) * F ay.2 * lastProduct ax.1 ay.1 by ring]
      rw [abs_mul,hs,mul_one,abs_mul,abs_of_nonneg (hF _)]
      exact mul_le_mul_of_nonneg_right (P.effectiveCharge_abs hn hα (P.level_range _) _ _) (hF _)

end SKRow.Schedule
end
end SKSharp.Heat
