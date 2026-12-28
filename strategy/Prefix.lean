module
public import Mathlib

@[expose] public section

open MeasureTheory Set

namespace SKSharp.Prefix
noncomputable section

theorem young (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((n:ℝ)+1)*x^n*y ≤ n*x^(n+1) + y^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [pow_succ x (n+1),pow_succ y (n+1),pow_succ x n,pow_succ y n] at *
    linarith only [mul_le_mul_of_nonneg_left ih hy,
      mul_nonneg (show 0 ≤ ((n:ℝ)+1)*x^n by positivity) (sq_nonneg (x-y))]

def charge (n : ℕ) (J V : ℝ → ℝ) (b R z : ℝ) :=
  ((n:ℝ)+1) * J z^n * V z * (J b - J z - R)

theorem integralCharge (n : ℕ) {a b : ℝ} {J V : ℝ → ℝ}
    (h₀ : J a = 0) (hd : ∀ z ∈ uIcc a b, HasDerivAt J (V z) z)
    (hi : ContinuousOn V (uIcc a b)) (R : ℝ) :
    (∫ z in a..b, charge n J V b R z) =
      J b^(n+2) / ((n:ℝ)+2) - J b^(n+1)*R := by
  let G := fun z => J z^(n+1)*(J b - R) - J z^(n+2)*(((n:ℝ)+1)/(n+2))
  have hJ : ContinuousOn J (uIcc a b) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hG : ∀ z ∈ uIcc a b, HasDerivAt G (charge n J V b R z) z := by
    intro z hz
    have h := hd z hz
    convert! ((h.pow (n+1)).mul_const (J b - R)).sub
      ((h.pow (n+2)).mul_const (((n:ℝ)+1)/(n+2))) using 1
    unfold charge
    simp only [Nat.add_sub_cancel, show n+2-1 = n+1 by omega, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, pow_succ]
    field_simp
    ring
  have hc : ContinuousOn (charge n J V b R) (uIcc a b) := by unfold charge; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hc.intervalIntegrable]
  unfold G
  simp only [h₀,zero_pow (show n+1 ≠ 0 by omega),zero_pow (show n+2 ≠ 0 by omega),pow_succ]
  field_simp
  ring

theorem onePath (n : ℕ) {a b : ℝ} {J V : ℝ → ℝ}
    (h₀ : J a = 0) (h₁ : 0 ≤ J b) (hd : ∀ z ∈ uIcc a b, HasDerivAt J (V z) z)
    (hi : ContinuousOn V (uIcc a b)) {R : ℝ} (hR : 0 ≤ R) :
    J b^(n+2) ≤ (((n:ℝ)+2)*R)^(n+2) +
      ((n:ℝ)+2)^2 * (∫ z in a..b, charge n J V b R z) := by
  rw [integralCharge n h₀ hd hi]
  have h := young (n+1) h₁ (show 0 ≤ ((n:ℝ)+2)*R by positivity)
  push_cast at h
  rw [show ((n:ℝ)+2)^2 * (J b^(n+2) / (n+2) - J b^(n+1)*R) =
    ((n:ℝ)+2)*J b^(n+2) - ((n:ℝ)+2)^2*J b^(n+1)*R by
      field_simp]
  linarith only [h]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

theorem moment (n : ℕ) {a b : ℝ} (hab : a ≤ b) (J V : Ω → ℝ → ℝ) (R : Ω → ℝ)
    (h₀ : ∀ᵐ ω ∂P, J ω a = 0 ∧ 0 ≤ J ω b ∧ 0 ≤ R ω)
    (hd : ∀ᵐ ω ∂P, (∀ z ∈ uIcc a b, HasDerivAt (J ω) (V ω z) z) ∧
      ContinuousOn (V ω) (uIcc a b))
    (hf : Integrable (fun p : Ω × ℝ => charge n (J p.1) (V p.1) b (R p.1) p.2)
      (P.prod (volume.restrict (Ioc a b))))
    (hs : ∀ z ∈ Ioc a b, (∫ ω, charge n (J ω) (V ω) b (R ω) z ∂P) ≤ 0)
    (hi : MemLp (fun ω => J ω b) ((n+2 : ℕ) : ENNReal) P)
    (hr : MemLp R ((n+2 : ℕ) : ENNReal) P) :
    lpNorm (fun ω => J ω b) ((n+2 : ℕ) : ENNReal) P ≤
      ((n:ℝ)+2) * lpNorm R ((n+2 : ℕ) : ENNReal) P := by
  let c : ℝ := n+2
  let C := fun ω z => charge n (J ω) (V ω) b (R ω) z
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hf' : Integrable (Function.uncurry C) (P.prod μ) := hf
  have he : (∫ ω, ∫ z, C ω z ∂μ ∂P) ≤ 0 := by
    rw [integral_integral_swap hf']
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact hs z hz
  have hk : n+2 ≠ 0 := by omega
  have hc : 0 ≤ c := by unfold c; positivity
  have hr' := hr.const_mul c
  have ht : (∫ ω, ‖J ω b‖^(n+2) ∂P) ≤ ∫ ω, ‖c*R ω‖^(n+2) ∂P := by
    have hi' := hf'.integral_prod_left.const_mul (c^2)
    refine (integral_mono_ae (hi.integrable_norm_pow hk)
      ((hr'.integrable_norm_pow hk).add hi') ?_).trans ?_
    · filter_upwards [h₀,hd] with ω h g
      have hpp := onePath n h.1 h.2.1 g.1 g.2 h.2.2
      rw [intervalIntegral.integral_of_le hab] at hpp
      change ‖J ω b‖^(n+2) ≤ ‖c * R ω‖^(n+2) + c^2 * ∫ z, C ω z ∂μ
      rwa [Real.norm_of_nonneg h.2.1,Real.norm_of_nonneg (mul_nonneg hc h.2.2)]
    simp only [Pi.add_apply]
    rw [integral_add (hr'.integrable_norm_pow hk) hi',integral_const_mul]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) he)
  have hk' : ((n+2 : ℕ) : ENNReal) ≠ 0 := by exact_mod_cast hk
  have h : lpNorm (fun ω => J ω b) ((n+2 : ℕ) : ENNReal) P ≤
      lpNorm (c • R) ((n+2 : ℕ) : ENNReal) P := by
    rw [lpNorm_eq_integral_norm_rpow_toReal hk' (by finiteness) hi.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hk' (by finiteness) (show AEStronglyMeasurable (c • R) P from hr'.aestronglyMeasurable)]
    refine Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) ?_ (by positivity)
    simpa only [ENNReal.toReal_natCast,Real.rpow_natCast,Pi.smul_apply,smul_eq_mul] using ht
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hc] at h
  exact h

end
end SKSharp.Prefix
