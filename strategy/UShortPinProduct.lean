module
public import UShortPinMatrix
import all UShortPinMatrix
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper SKUpper
open scoped ContDiff NNReal

namespace SKSharp.UpperFlank
noncomputable section

open private weighted_finset_square from UShortPinMatrix

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def pinProductTest (w : (J→I) → ℝ) (φ : J → ℝ → ℝ) (x : I → ℝ) : ℝ :=
  ∑ κ, w κ*(∏ j,φ j (x (κ j)))

def pinProductEnergy (m : (J→I) → ℝ) (φ : J → ℝ → ℝ) (b : J → ℝ)
    (x : I → ℝ) (i : I) : ℝ :=
  ∑ p : (J→I)×J, (if p.1 p.2=i then m p.1 else 0)*
    (b p.2*(∏ k ∈ Finset.univ.erase p.2,φ k (x (p.1 k))))^2

omit [DecidableEq I] in
theorem pinProductTest_smooth {w : (J→I) → ℝ} {φ : J → ℝ → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) : ContDiff ℝ ∞ (pinProductTest w φ) := by
  unfold pinProductTest
  exact ContDiff.sum fun κ _ => contDiff_const.mul (contDiff_prod fun j _ =>
    (hφ j).comp (contDiff_apply ℝ ℝ (κ j)))

set_option backward.isDefEq.respectTransparency false in
private theorem pinProduct_partial (w : (J→I) → ℝ) {φ : J → ℝ → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (x : I → ℝ) (i : I) :
    fderiv ℝ (pinProductTest w φ) x (Pi.single i 1) =
      ∑ p : (J→I)×J, (if p.1 p.2=i then w p.1 else 0)*
        (deriv (φ p.2) (x (p.1 p.2))*(∏ k ∈ Finset.univ.erase p.2,φ k (x (p.1 k)))) := by
  let e : I → ℝ := Pi.single i 1
  let γ (t : ℝ) := x+t • e
  have hγ : HasDerivAt γ e 0 := by
    simpa only [γ,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
  have hγ₀ : γ 0 = x := by simp [γ]
  have hD (a : I) : HasDerivAt (fun t => γ t a) (e a) 0 := by
    simpa only [γ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,id_eq,one_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const (e a)).const_add (x a)
  have hΦ := (pinProductTest_smooth hφ (w:=w)).differentiable (by simp) x
  have hChain := (hΦ.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm).deriv
  have hCell (κ : J→I) : HasDerivAt (fun t => w κ*(∏ j,φ j (γ t (κ j))))
      (w κ*(∑ j, (∏ k ∈ Finset.univ.erase j,φ k (x (κ k)))*
        (deriv (φ j) (x (κ j))*e (κ j)))) 0 := by
    have hProd := HasDerivAt.fun_finsetProd (u:=Finset.univ) fun j _ =>
      ((hφ j).differentiable (by simp) (γ 0 (κ j))).hasDerivAt.comp 0 (hD (κ j))
    have hMul := hProd.const_mul (w κ)
    simpa only [hγ₀,Function.comp_apply,smul_eq_mul] using hMul
  have hSum := (HasDerivAt.fun_sum (u:=Finset.univ) fun κ _ => hCell κ).deriv
  change deriv (pinProductTest w φ ∘ γ) 0 = _ at hSum
  rw [hChain] at hSum
  rw [hSum,Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro κ _
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : κ j=i
  · simp [e,he,mul_comm]
  · simp [e,he]

theorem pinProductEnergy_nonneg {m : (J→I) → ℝ} (hm : ∀ κ, 0 ≤ m κ)
    (φ : J → ℝ → ℝ) (b : J → ℝ) (x : I → ℝ) (i : I) : 0 ≤ pinProductEnergy m φ b x i := by
  unfold pinProductEnergy
  exact Finset.sum_nonneg fun p _ => mul_nonneg (ite_nonneg (hm _) le_rfl) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
theorem pinProduct_partial_sq {m w : (J→I) → ℝ} (hwm : ∀ κ, |w κ| ≤ m κ)
    {M : I → ℝ} (hM : ∀ j i, ∑ κ : J→I, (if κ j=i then m κ else 0) ≤ M i)
    {φ : J → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ ∞ (φ j))
    {b : J → ℝ} (hb : ∀ j z, |deriv (φ j) z| ≤ b j) (x : I → ℝ) (i : I) :
    (fderiv ℝ (pinProductTest w φ) x (Pi.single i 1))^2 ≤
      (Fintype.card J:ℝ)*M i*pinProductEnergy m φ b x i := by
  rw [pinProduct_partial w hφ]
  let μ (p : (J→I)×J) := if p.1 p.2=i then m p.1 else 0
  let W (p : (J→I)×J) := if p.1 p.2=i then w p.1 else 0
  let L (p : (J→I)×J) := ∏ k ∈ Finset.univ.erase p.2,φ k (x (p.1 k))
  let U (p : (J→I)×J) := deriv (φ p.2) (x (p.1 p.2))*L p
  let V (p : (J→I)×J) := b p.2*L p
  have hBW p : |W p| ≤ μ p := by unfold W μ; split_ifs <;> simp [hwm]
  have hμ p : 0 ≤ μ p := (abs_nonneg _).trans (hBW p)
  have hMass : (∑ p,μ p) ≤ (Fintype.card J:ℝ)*M i := by
    rw [Fintype.sum_prod_type_right]
    exact (Finset.sum_le_sum (fun j _ => hM j i)).trans_eq (by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])
  have hTerm p : |W p*U p| ≤ μ p*|V p| := by
    have hBp : 0 ≤ b p.2 := (abs_nonneg _).trans (hb p.2 0)
    unfold U V
    simp only [abs_mul,abs_of_nonneg hBp]
    exact mul_le_mul (hBW _) (mul_le_mul_of_nonneg_right (hb _ _) (abs_nonneg _))
      (by positivity) (hμ _)
  have hAbs : |∑ p,W p*U p| ≤ ∑ p,μ p*|V p| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hTerm p)
  change (∑ p,W p*U p)^2 ≤ _
  rw [← sq_abs (∑ p,W p*U p)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hAbs 2).trans (weighted_finset_square hμ V hMass)

theorem pinProductEnergy_continuous {m : (J→I) → ℝ} {φ : J → ℝ → ℝ}
    (hφ : ∀ j, Continuous (φ j)) (b : J → ℝ) (i : I) :
    Continuous (fun x => pinProductEnergy m φ b x i) := by
  unfold pinProductEnergy
  apply continuous_finsetSum
  intro p _
  exact continuous_const.mul ((continuous_const.mul
    (continuous_finsetProd _ fun j _ => (hφ j).comp (continuous_apply (p.1 j)))).pow 2)

end
end SKSharp.UpperFlank
