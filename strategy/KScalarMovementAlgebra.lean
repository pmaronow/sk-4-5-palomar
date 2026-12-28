module
public import KScalarMaskCross
public import FourPapersCommon.L2ObservableBound

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativeFollowup FourPapersCommon
open scoped Classical BigOperators NNReal

namespace SKSharp.Scalar
noncomputable section

namespace BoundedPayoffJet

def congr {F G : ℝ → ℝ} (j : BoundedPayoffJet F) (h : F = G) : BoundedPayoffJet G where
  first := j.first
  second := j.second
  bound := j.bound
  firstBound := j.firstBound
  secondBound := j.secondBound
  hasFirst := h ▸ j.hasFirst
  hasSecond := j.hasSecond
  bounded := h ▸ j.bounded
  firstBounded := j.firstBounded
  secondBounded := j.secondBounded

theorem lipschitz {F : ℝ → ℝ} (j : BoundedPayoffJet F) : LipschitzWith j.firstBound F := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (j.hasFirst x).differentiableAt)
  intro x
  change ‖deriv F x‖ ≤ (j.firstBound:ℝ)
  rw [(j.hasFirst x).deriv]
  exact j.firstBounded x

end BoundedPayoffJet

def indexedPayoffJet :
    {n : ℕ} → (F : Fin n → ℝ → ℝ) → (∀ i, BoundedPayoffJet (F i)) →
      BoundedPayoffJet (fun x => ∏ i, F i x)
  | 0, _, _ => (BoundedPayoffJet.const 1).congr (by funext x; simp)
  | n+1, F, j =>
      ((j 0).mul (indexedPayoffJet (n := n) (fun i => F i.succ) (fun i => j i.succ))).congr
        (by funext x; exact (Fin.prod_univ_succ (fun i => F i x)).symm)

theorem indexedPayoffJet_first {n : ℕ} (F : Fin n → ℝ → ℝ) (j : ∀ i, BoundedPayoffJet (F i)) (x : ℝ) :
    (indexedPayoffJet F j).first x = ∑ i, (j i).first x*productExcept (fun i => F i x) i := by
  apply ((indexedPayoffJet F j).hasFirst x).unique
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ) (f := F) (f' := fun i => (j i).first x)
    fun i _ => (j i).hasFirst x
  simpa only [smul_eq_mul,mul_comm,productExcept] using h

theorem indexedPayoffJet_uniform (n : ℕ) (B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (F : Fin n → ℝ → ℝ) (j : ∀ i, BoundedPayoffJet (F i)),
      (∀ i, (j i).bound ≤ B ∧ (j i).firstBound ≤ B ∧ (j i).secondBound ≤ B) →
      (indexedPayoffJet F j).bound ≤ C ∧ (indexedPayoffJet F j).firstBound ≤ C ∧
        (indexedPayoffJet F j).secondBound ≤ C := by
  induction n with
  | zero =>
    refine ⟨1,?_⟩
    intro F j _
    simp [indexedPayoffJet,BoundedPayoffJet.congr,BoundedPayoffJet.const]
  | succ n ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨4*(B*C),?_⟩
    intro F j hj
    let k := indexedPayoffJet (fun i : Fin n => F i.succ) (fun i => j i.succ)
    obtain ⟨hB,hD,hE⟩ := hC _ _ (fun i => hj i.succ)
    obtain ⟨hj₀,hj₁,hj₂⟩ := hj 0
    change (j 0).bound*k.bound ≤ _ ∧
      (j 0).firstBound*k.bound+(j 0).bound*k.firstBound ≤ _ ∧
      (j 0).secondBound*k.bound+(j 0).firstBound*k.firstBound+
        ((j 0).firstBound*k.firstBound+(j 0).bound*k.secondBound) ≤ _
    have h₁ := mul_le_mul hj₀ hB zero_le zero_le
    have h₂ := add_le_add (mul_le_mul hj₁ hB zero_le zero_le) (mul_le_mul hj₀ hD zero_le zero_le)
    have h₃ := add_le_add (add_le_add (mul_le_mul hj₂ hB zero_le zero_le) (mul_le_mul hj₁ hD zero_le zero_le))
      (add_le_add (mul_le_mul hj₁ hD zero_le zero_le) (mul_le_mul hj₀ hE zero_le zero_le))
    have h4 : B*C+B*C+(B*C+B*C) = 4*(B*C) := by ring
    exact ⟨h₁.trans (by nlinarith only [zero_le (a:=B*C)]),
      h₂.trans (by nlinarith only [zero_le (a:=B*C)]),h₃.trans_eq h4⟩

private theorem finZero_ne_succ {n : ℕ} (i : Fin n) : (0 : Fin (n+1)) ≠ i.succ :=
  (Fin.succ_ne_zero i).symm

private theorem finSucc_eq_iff {n : ℕ} {i j : Fin n} : i.succ = j.succ ↔ i = j :=
  (Fin.succ_injective n).eq_iff

theorem productExceptTwo_zero_succ {n : ℕ} (V : Fin (n+1) → ℝ) (j : Fin n) :
    productExceptTwo V 0 j.succ = productExcept (fun i => V i.succ) j := by
  simp only [productExceptTwo_eq_prod_ite,productExcept_eq_prod_ite,Fin.prod_univ_succ,true_or,ite_true,one_mul,
    Fin.succ_ne_zero,finSucc_eq_iff,false_or]

theorem productExceptTwo_succ_succ {n : ℕ} (V : Fin (n+1) → ℝ) (i j : Fin n) :
    productExceptTwo V i.succ j.succ = V 0*productExceptTwo (fun k => V k.succ) i j := by
  simp only [productExceptTwo_eq_prod_ite,Fin.prod_univ_succ,finZero_ne_succ,false_or,ite_false,finSucc_eq_iff]

theorem retainedCrossing_succ {n : ℕ} (V D : Fin (n+1) → ℝ) :
    retainedCrossing V D D =
      2*D 0*(∑ i : Fin n,D i.succ*productExcept (fun j : Fin n => V j.succ) i)+
      V 0*retainedCrossing (fun i : Fin n => V i.succ) (fun i : Fin n => D i.succ) (fun i : Fin n => D i.succ) := by
  unfold retainedCrossing
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ,ite_true,zero_add,Fin.succ_ne_zero,finZero_ne_succ,ite_false,finSucc_eq_iff]
  have e (i : Fin n) : productExceptTwo V i.succ 0 = productExcept (fun j : Fin n => V j.succ) i := by
    rw [productExceptTwo_comm,productExceptTwo_zero_succ]
  simp only [e,productExceptTwo_zero_succ,productExceptTwo_succ_succ,Finset.sum_add_distrib,Finset.mul_sum]
  have hs (i j : Fin n) : (if j = i then 0 else D i.succ*D j.succ*(V 0*productExceptTwo (fun k => V k.succ) i j)) =
      V 0*(if j = i then 0 else D i.succ*D j.succ*productExceptTwo (fun k => V k.succ) i j) := by
    split <;> ring
  simp only [hs,←Finset.mul_sum]
  have h (i : Fin n) : D i.succ*D 0*productExcept (fun j : Fin n => V j.succ) i =
      D 0*(D i.succ*productExcept (fun j : Fin n => V j.succ) i) := by ring
  have h' (i : Fin n) : D 0*D i.succ*productExcept (fun j : Fin n => V j.succ) i =
      D 0*(D i.succ*productExcept (fun j : Fin n => V j.succ) i) := by ring
  simp only [h,h',←Finset.mul_sum]
  ring

theorem compactTransition_displacement (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) {F : ℝ → ℝ} (j : BoundedPayoffJet F) (x : ℝ) :
    |compactTransition β μ a b F x-F x| ≤ (j.firstBound:ℝ)*Real.sqrt (2*β^2+2*β^4)*Real.sqrt ((b:ℝ)-a) := by
  let δ := (b:ℝ)-a
  let Y := canonicalParisiRestartState β x μ a a.property.1 δ.toNNReal
  have hδ : 0 ≤ δ := sub_nonneg.mpr hab
  have hY : Measurable Y := (stronglyAdapted_canonicalParisiRestartState β x μ a a.property.1 δ.toNNReal).measurable.mono
    (canonicalBrownianFiltration.le _) le_rfl
  obtain ⟨hi,hb⟩ := canonicalRestart_second_displacement β μ a b hab x
  have hLp := (memLp_two_iff_integrable_sq (hY.sub_const x).aestronglyMeasurable).mpr hi
  have hE := integral_abs_le_sqrt_square (fun W => Y W-x) hLp
  have hF : Integrable (fun W => F (Y W)) canonicalBrownianMeasure :=
    (integrable_const (j.bound:ℝ)).mono' (j.continuous.measurable.comp hY).aestronglyMeasurable (.of_forall fun _ => j.bounded _)
  have hA : Integrable (fun W => |Y W-x|) canonicalBrownianMeasure := (hLp.integrable (by norm_num)).abs
  rw [compactTransition_of_le β μ hab,scalarTransition_eq_canonical β hβ μ a b hab _ j.continuous.measurable x]
  change |(∫ W, F (Y W) ∂canonicalBrownianMeasure)-F x| ≤ _
  have he : (∫ W, F (Y W)-F x ∂canonicalBrownianMeasure) = (∫ W, F (Y W) ∂canonicalBrownianMeasure)-F x := by
    rw [integral_sub hF (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [←he,←Real.norm_eq_abs]
  calc
    _ ≤ ∫ W, ‖F (Y W)-F x‖ ∂canonicalBrownianMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ W, (j.firstBound:ℝ)*|Y W-x| ∂canonicalBrownianMeasure := by
      apply integral_mono (hF.sub (integrable_const (F x))).norm (hA.const_mul _)
      intro W
      simpa only [Real.dist_eq,Real.norm_eq_abs,Pi.sub_apply] using j.lipschitz.dist_le_mul (Y W) x
    _ ≤ (j.firstBound:ℝ)*Real.sqrt ((2*β^2+2*β^4)*δ) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hE.trans (Real.sqrt_le_sqrt hb)) j.firstBound.coe_nonneg
    _ = _ := by rw [Real.sqrt_mul (by positivity : 0 ≤ 2*β^2+2*β^4),mul_assoc]

end
end SKSharp.Scalar
