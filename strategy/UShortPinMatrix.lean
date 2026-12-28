module
public import UShortVariablePin

@[expose] public section

open MeasureTheory ProbabilityTheory SKUpper QuantitativePaper
open scoped ContDiff NNReal

namespace SKSharp.UpperFlank
noncomputable section

def pinMatrixTest {I : Type*} [Fintype I] (w : I → I → ℝ) (φ : ℝ → ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, ∑ j, w i j*φ (x i)*x j

def pinMatrixEnergy {I : Type*} [Fintype I] (m : I → I → ℝ) (H : ℝ) (x : I → ℝ) (i : I) : ℝ :=
  (∑ j, m i j*(x j)^2)+(∑ j, m j i*H^2)

theorem pinMatrixTest_smooth {I : Type*} [Fintype I] {w : I → I → ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (pinMatrixTest w φ) := by
  unfold pinMatrixTest
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (contDiff_const.mul (hφ.comp (contDiff_apply ℝ ℝ i))).mul (contDiff_apply ℝ ℝ j)

set_option backward.isDefEq.respectTransparency false in
private theorem pinMatrixTest_partial {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → I → ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : I → ℝ) (i : I) :
    fderiv ℝ (pinMatrixTest w φ) x (Pi.single i 1) =
      (∑ j, w i j*deriv φ (x i)*x j)+(∑ j, w j i*φ (x j)) := by
  let e : I → ℝ := Pi.single i 1
  let γ (t : ℝ) := x+t • e
  have hγ : HasDerivAt γ e 0 := by
    simpa only [γ,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have hγ₀ : γ 0 = x := by simp [γ]
  have hD (j : I) : HasDerivAt (fun t => γ t j) (e j) 0 := by
    simpa only [γ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,id_eq,one_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const (e j)).const_add (x j)
  have hΦ : DifferentiableAt ℝ (pinMatrixTest w φ) x :=
    (pinMatrixTest_smooth hφ).differentiable (by simp) x
  have hChain := (hΦ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm).deriv
  have hCell (j k : I) : HasDerivAt (fun t => w j k*φ (γ t j)*γ t k)
      (w j k*(deriv φ (x j)*e j)*x k+w j k*φ (x j)*e k) 0 := by
    have hc := ((hφ.differentiable (by simp) (γ 0 j)).hasDerivAt.comp 0 (hD j)).const_mul (w j k)
    have hm := hc.mul (hD k)
    change HasDerivAt (fun t => w j k*φ (γ t j)*γ t k)
      (w j k*(deriv φ (γ 0 j)*e j)*γ 0 k+w j k*φ (γ 0 j)*e k) 0 at hm
    rwa [hγ₀] at hm
  have hSum := (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => hCell j k).deriv
  change deriv (pinMatrixTest w φ ∘ γ) 0 = _ at hSum
  rw [hChain] at hSum
  rw [hSum]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [e]
    · intro j _ hj
      simp [e,Pi.single_eq_of_ne hj]
  · rw [Finset.sum_comm]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [e]
    · intro j _ hj
      simp [e,Pi.single_eq_of_ne hj]

theorem pinMatrixEnergy_nonneg {I : Type*} [Fintype I]
    {m : I → I → ℝ} (hm : ∀ i j, 0 ≤ m i j) (H : ℝ) (x : I → ℝ) (i : I) :
    0 ≤ pinMatrixEnergy m H x i := by
  apply add_nonneg
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hm _ _) (sq_nonneg _)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (hm _ _) (sq_nonneg _)

private theorem weighted_finset_square {I : Type*} [Fintype I] {m : I → ℝ}
    (hm : ∀ i, 0 ≤ m i) (x : I → ℝ) {M : ℝ} (hM : ∑ i, m i ≤ M) :
    (∑ i, m i*|x i|)^2 ≤ M*(∑ i, m i*(x i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) Finset.univ
    (fun i => Real.sqrt (m i)) (fun i => Real.sqrt (m i)*|x i|)
  simp only [← mul_assoc,Real.mul_self_sqrt (hm _),mul_pow,Real.sq_sqrt (hm _),sq_abs] at h
  exact h.trans (mul_le_mul_of_nonneg_right hM (Finset.sum_nonneg fun i _ => mul_nonneg (hm i) (sq_nonneg _)))

set_option maxHeartbeats 1600000 in
theorem pinMatrixTest_partial_sq {I : Type*} [Fintype I] [DecidableEq I]
    {m w : I → I → ℝ} (hwm : ∀ i j, |w i j| ≤ m i j)
    {M : I → ℝ} (hR : ∀ i, ∑ j, m i j ≤ M i) (hC : ∀ i, ∑ j, m j i ≤ M i)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ x, |deriv φ x| ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) (hB : ∀ x, |φ x| ≤ H) (x : I → ℝ) (i : I) :
    (fderiv ℝ (pinMatrixTest w φ) x (Pi.single i 1))^2 ≤ 2*M i*pinMatrixEnergy m H x i := by
  rw [pinMatrixTest_partial w hφ]
  let R := ∑ j, w i j*deriv φ (x i)*x j
  let C := ∑ j, w j i*φ (x j)
  have hm (j k : I) : 0 ≤ m j k := (abs_nonneg _).trans (hwm _ _)
  have hr : |R| ≤ ∑ j, m i j*|x j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (by
      simpa using mul_le_mul (hwm i j) (hφ' _) (abs_nonneg _) (hm i j)) (abs_nonneg _)
  have hc : |C| ≤ ∑ j, m j i*|H| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul,abs_of_nonneg hH]
    exact mul_le_mul (hwm j i) (hB _) (abs_nonneg _) (hm j i)
  have hR' : R^2 ≤ M i*(∑ j, m i j*(x j)^2) := by
    rw [← sq_abs R]
    exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans
      (weighted_finset_square (fun j => hm i j) x (hR i))
  have hC' : C^2 ≤ M i*(∑ j, m j i*H^2) := by
    rw [← sq_abs C]
    exact (pow_le_pow_left₀ (abs_nonneg _) hc 2).trans
      (weighted_finset_square (fun j => hm j i) (fun _ => H) (hC i))
  change (R+C)^2 ≤ _
  unfold pinMatrixEnergy
  nlinarith only [hR',hC',sq_nonneg (R-C)]

set_option maxHeartbeats 1500000 in
theorem finitePin_matrix_variance {N k : ℕ}
    (h : FinitePinnedPosteriorStatement) (hN : 0 < N) (G : FinitePinGrid N k)
    (c : Fin (k+2) → ℝ) {m w : Fin (k+2) → Fin (k+2) → ℝ}
    (hwm : ∀ i j, |w i j| ≤ m i j)
    (hR : ∀ i, ∑ j, m i j ≤ G.freeMass i) (hC : ∀ i, ∑ j, m j i ≤ G.freeMass i)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ x, |deriv φ x| ≤ 1)
    {H : ℝ} (hH : 0 ≤ H) (hB : ∀ x, |φ x| ≤ H) :
    let X (p : VectorGaussianSpace N k × Configuration N) (i : Fin (k+2)) :=
      finiteArgument G 0 p.2 i (c i) p.1
    variance (fun p => pinMatrixTest w φ (X p)) (G.markedLaw 0) ≤
      ∫ p, (8/(N:ℝ)^2) *
        ∑ i, pinMatrixEnergy m H (X p) i * finiteResidual G 0 i p.2 p.1 ∂G.markedLaw 0 := by
  classical
  dsimp only
  let X (p : VectorGaussianSpace N k × Configuration N) (i : Fin (k+2)) :=
    finiteArgument G 0 p.2 i (c i) p.1
  let P := G.markedLaw 0
  let ρ (x : Fin (k+2) → ℝ) (i : Fin (k+2)) :=
    Real.sqrt (2*pinMatrixEnergy m H x i/G.freeMass i)
  have hm (i j) := (abs_nonneg _).trans (hwm i j)
  have hM i : 0 ≤ G.freeMass i := (Finset.sum_nonneg fun j _ => hm i j).trans (hR i)
  have hρ x i : 0 ≤ ρ x i := Real.sqrt_nonneg _
  have hρc i : Continuous (fun x => ρ x i) := by
    unfold ρ pinMatrixEnergy
    fun_prop
  have hρE (x : Fin (k+2) → ℝ) (i : Fin (k+2)) :
      G.freeMass i*(ρ x i)^2 = if G.freeMass i = 0 then 0 else 2*pinMatrixEnergy m H x i := by
    rw [show (ρ x i)^2 = 2*pinMatrixEnergy m H x i/G.freeMass i from
      Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (pinMatrixEnergy_nonneg hm _ _ _)) (hM i))]
    split <;> rename_i hi
    · simp [hi]
    · field_simp
  have hPart x i : |fderiv ℝ (pinMatrixTest w φ) x (Pi.single i 1)| ≤
      G.freeMass i * ((1:ℝ≥0):ℝ) * ρ x i := by
    rw [NNReal.coe_one,mul_one]
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (hM i) (hρ x i))).mp
    rw [sq_abs,mul_pow,show G.freeMass i^2*(ρ x i)^2 =
      G.freeMass i*(G.freeMass i*(ρ x i)^2) by ring,hρE]
    split <;> rename_i hi
    · simpa only [hi,mul_zero,zero_mul] using
        (pinMatrixTest_partial_sq hwm hR hC hφ hφ' hH hB x i)
    · exact (pinMatrixTest_partial_sq hwm hR hC hφ hφ' hH hB x i).trans_eq (by ring)
  have hV := finitePin_variance_variable h hN G c ρ 1 hρ hρc _ (pinMatrixTest_smooth hφ) hPart
  change _ ≤ ∫ p, (4 * ((1:ℝ≥0):ℝ)^2 / (N:ℝ)^2) *
    ∑ i, G.freeMass i*(ρ (X p) i)^2*finiteResidual G 0 i p.2 p.1 ∂P at hV
  have hρE' (x : Fin (k+2) → ℝ) (i : Fin (k+2)) :
      G.freeMass i*(ρ x i)^2 = 2*pinMatrixEnergy m H x i := by
    rw [hρE]
    split <;> rename_i hi
    · have hr j : m i j = 0 := le_antisymm
        ((Finset.single_le_sum (fun l _ => hm i l) (Finset.mem_univ j)).trans (by simpa only [hi] using hR i)) (hm i j)
      have hc j : m j i = 0 := le_antisymm
        ((Finset.single_le_sum (fun l _ => hm l i) (Finset.mem_univ j)).trans (by simpa only [hi] using hC i)) (hm j i)
      simp [pinMatrixEnergy,hr,hc]
    · rfl
  refine hV.trans_eq (integral_congr_ae (.of_forall fun p => ?_))
  simp only [NNReal.coe_one,one_pow,mul_one]
  simp_rw [hρE',mul_assoc,← Finset.mul_sum]
  ring

end
end SKSharp.UpperFlank
