module
public import EnergyThermalStageGrowth

@[expose] public section

open Set SKUpper
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def UpperSmall (J : ℕ) (f : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ P K : ℕ, ∀ d m : ℕ, m ≤ J*(d+1) → ∀ A : ℝ, 1 ≤ A →
    0 ≤ f d m A ∧ f d m A ≤ Sides.price d P*A^K

namespace UpperSmall

variable {J : ℕ} {f g : ℕ → ℕ → ℝ → ℝ}

theorem of_stage (h : StageSmall J (fun d k => f d k 1))
    (hf : ∀ d k A, f d k A = f d k 1) : UpperSmall J f := by
  obtain ⟨P,hP⟩ := h
  refine ⟨P,0,fun d k hk A _ => ?_⟩
  rw [hf,pow_zero,mul_one]
  exact hP d k hk

theorem lift {g : ℕ → ℕ → ℝ} (h : StageSmall J g) :
    UpperSmall J (fun d k _ => g d k) := of_stage h (fun _ _ _ => rfl)

theorem const (J : ℕ) {x : ℝ} (hx : 0 ≤ x) : UpperSmall J (fun _ _ _ => x) :=
  lift (StageSmall.const J hx)

theorem power (J K : ℕ) : UpperSmall J (fun _ _ A => A^K) :=
  ⟨0,K,fun _ _ _ A h => ⟨pow_nonneg (zero_le_one.trans h) _,by simp [Sides.price]⟩⟩

theorem congr (h : UpperSmall J f) (he : ∀ d k A, 1 ≤ A → f d k A = g d k A) : UpperSmall J g := by
  obtain ⟨P,K,hP⟩ := h
  exact ⟨P,K,fun d k hk A hA => he d k A hA ▸ hP d k hk A hA⟩

theorem add (h : UpperSmall J f) (h' : UpperSmall J g) : UpperSmall J (fun d k A => f d k A+g d k A) := by
  obtain ⟨P,K,hP⟩ := h
  obtain ⟨P',K',hP'⟩ := h'
  refine ⟨1+(P+P'),K+K',fun d k hk A hA => ?_⟩
  obtain ⟨hf,hh⟩ := hP d k hk A hA
  obtain ⟨hg,hh'⟩ := hP' d k hk A hA
  have hA₀ := zero_le_one.trans hA
  have hf' := hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega : K≤K+K'))
    (Sides.price_pos d P).le)
  have hg' := hh'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega : K'≤K+K'))
    (Sides.price_pos d P').le)
  refine ⟨add_nonneg hf hg,(add_le_add hf' hg').trans ?_⟩
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((Sides.Small.paid d P).add (Sides.Small.paid d P')).2 (pow_nonneg hA₀ _)

theorem mul (h : UpperSmall J f) (h' : UpperSmall J g) : UpperSmall J (fun d k A => f d k A*g d k A) := by
  obtain ⟨P,K,hP⟩ := h
  obtain ⟨P',K',hP'⟩ := h'
  refine ⟨P+P',K+K',fun d k hk A hA => ?_⟩
  obtain ⟨hf,hh⟩ := hP d k hk A hA
  obtain ⟨hg,hh'⟩ := hP' d k hk A hA
  have hA₀ := zero_le_one.trans hA
  refine ⟨mul_nonneg hf hg,(mul_le_mul hh hh' hg (by positivity [Sides.price_pos d P])).trans ?_⟩
  have he : Sides.price d P*A^K*(Sides.price d P'*A^K') =
        (Sides.price d P*Sides.price d P')*A^(K+K') := by rw [pow_add]; ring
  rw [he]
  exact mul_le_mul_of_nonneg_right ((Sides.Small.paid d P).mul (Sides.Small.paid d P')).2 (pow_nonneg hA₀ _)

theorem const_mul (h : UpperSmall J f) {x : ℝ} (hx : 0 ≤ x) :
    UpperSmall J (fun d k A => x*f d k A) := (const J hx).mul h

theorem mul_const (h : UpperSmall J f) {x : ℝ} (hx : 0 ≤ x) :
    UpperSmall J (fun d k A => f d k A*x) := h.mul (const J hx)

theorem div_const (h : UpperSmall J f) {x : ℝ} (hx : 0 ≤ x) :
    UpperSmall J (fun d k A => f d k A/x) := by
  simpa only [div_eq_mul_inv] using h.mul_const (inv_nonneg.mpr hx)

theorem pow (h : UpperSmall J f) (n : ℕ) : UpperSmall J (fun d k A => (f d k A)^n) := by
  induction n with
  | zero => simpa only [pow_zero] using const J zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem sqrt (h : UpperSmall J f) : UpperSmall J (fun d k A => √(f d k A)) := by
  obtain ⟨P,K,hP⟩ := h
  refine ⟨P,K,fun d k hk A hA => ?_⟩
  let B := Sides.price d P*A^K
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hA)
  exact ⟨Real.sqrt_nonneg _,(Real.sqrt_le_sqrt (hP d k hk A hA).2).trans (by
    nlinarith only [Real.sqrt_nonneg B,Real.sq_sqrt (zero_le_one.trans hB),hB])⟩

theorem divide_of_inverse (h : UpperSmall J f)
    (hInv : UpperSmall J (fun d k A => (g d k A)⁻¹)) :
    UpperSmall J (fun d k A => f d k A/g d k A) := by
  simpa only [div_eq_mul_inv] using h.mul hInv

end UpperSmall
end
end SKSharp.Energy
