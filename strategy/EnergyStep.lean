module
public import Mathlib

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000

private theorem weighted_centered_difference {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {F G W : Ω → ℝ} (hF : Integrable F P) (hG : Integrable G P)
    (hGm : StronglyMeasurable[m] G) (hW : StronglyMeasurable[m] W)
    {C : ℝ} (hWB : ∀ ω, ‖W ω‖ ≤ C) (hCE : P[F | m] =ᵐ[P] G) :
    (∫ ω, W ω*(F ω-G ω) ∂P) = 0 := by
  have hmW := (hW.mono hm).aestronglyMeasurable (μ := P)
  have hi : Integrable (W*(F-G)) P := (hF.sub hG).bdd_mul hmW (.of_forall hWB)
  have hCE' : P[F-G | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub hF hG m,hCE] with ω he hω
    rw [condExp_of_stronglyMeasurable hm hGm hG] at he
    change P[F-G | m] ω = 0
    simp only [Pi.sub_apply] at he
    linarith only [he,hω]
  change (∫ ω, (W*(F-G)) ω ∂P) = 0
  rw [← integral_condExp hm]
  have h0 : P[W*(F-G) | m] =ᵐ[P] (fun _ => 0) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hi (hF.sub hG),hCE'] with ω hh hω
    simp only [Pi.mul_apply,hω,Pi.zero_apply,mul_zero] at hh
    exact hh
  rw [integral_congr_ae h0,integral_zero]

theorem markedSquareStep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (x₀ x₁ π₀ π₁ H : Ω → ℝ) (y : ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hx₀ : StronglyMeasurable[m] x₀) (hπ₀ : StronglyMeasurable[m] π₀)
    (hH : StronglyMeasurable[m] H) (hx₁ : StronglyMeasurable[mΩ] x₁)
    (hπ₁ : StronglyMeasurable[mΩ] π₁)
    (hb : ∀ ω, ‖x₀ ω‖ ≤ C ∧ ‖x₁ ω‖ ≤ C ∧ ‖π₀ ω‖ ≤ C ∧ ‖π₁ ω‖ ≤ C ∧ ‖H ω‖ ≤ C)
    (hX : P[x₁ | m] =ᵐ[P] x₀) (hπ : P[π₁ | m] =ᵐ[P] π₀) :
    (∫ ω, H ω*(π₁ ω*(2*x₁ ω*y-(x₁ ω)^2) - π₀ ω*(2*x₀ ω*y-(x₀ ω)^2)) ∂P) =
    ∫ ω, H ω*(2*(π₁ ω-π₀ ω)*(x₁ ω-x₀ ω)*(y-x₀ ω) - π₁ ω*(x₁ ω-x₀ ω)^2) ∂P := by
  let W := fun ω => H ω * (2*x₀ ω*y-(x₀ ω)^2)
  let V := fun ω => H ω * (2*π₀ ω*(y-x₀ ω))
  have hW : StronglyMeasurable[m] W :=
    hH.mul (((hx₀.const_mul 2).mul_const y).sub (hx₀.pow 2))
  have hV : StronglyMeasurable[m] V :=
    hH.mul ((hπ₀.const_mul 2).mul (stronglyMeasurable_const.sub hx₀))
  have hWb (ω : Ω) : ‖W ω‖ ≤ C*(2*C*‖y‖+C^2) := by
    obtain ⟨hx,_,_,_,hHω⟩ := hb ω
    unfold W
    rw [norm_mul]
    refine mul_le_mul hHω ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hC
    simp only [norm_mul,norm_pow,Real.norm_ofNat]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (by norm_num)) (norm_nonneg _))
      (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  have hVb (ω : Ω) : ‖V ω‖ ≤ C*(2*C*(‖y‖+C)) := by
    obtain ⟨hx,_,hp,_,hHω⟩ := hb ω
    unfold V
    rw [norm_mul]
    refine mul_le_mul hHω ?_ (norm_nonneg _) hC
    simp only [norm_mul,Real.norm_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num))
      ((norm_sub_le _ _).trans (add_le_add_right hx _)) (norm_nonneg _) (by positivity)
  have hi {f : Ω → ℝ} (h : StronglyMeasurable[mΩ] f) (hB : ∀ ω, ‖f ω‖ ≤ C) : Integrable f P :=
    Integrable.of_bound h.aestronglyMeasurable C (.of_forall hB)
  have hiX₀ := hi (hx₀.mono hm) (fun ω => (hb ω).1)
  have hiX₁ := hi hx₁ (fun ω => (hb ω).2.1)
  have hiπ₀ := hi (hπ₀.mono hm) (fun ω => (hb ω).2.2.1)
  have hiπ₁ := hi hπ₁ (fun ω => (hb ω).2.2.2.1)
  have hWzero := weighted_centered_difference (mΩ := mΩ) hm hiπ₁ hiπ₀ hπ₀ hW hWb hπ
  have hVzero := weighted_centered_difference (mΩ := mΩ) hm hiX₁ hiX₀ hx₀ hV hVb hX
  let R := fun ω => H ω*(2*(π₁ ω-π₀ ω)*(x₁ ω-x₀ ω)*(y-x₀ ω) - π₁ ω*(x₁ ω-x₀ ω)^2)
  have hRm : StronglyMeasurable[mΩ] R := by
    have HX := hx₁.sub (hx₀.mono hm)
    have HP := hπ₁.sub (hπ₀.mono hm)
    exact (hH.mono hm).mul ((((HP.const_mul _).mul HX).mul
      (stronglyMeasurable_const.sub (hx₀.mono hm))).sub (hπ₁.mul (HX.pow 2)))
  have hRi : Integrable R P := by
    apply Integrable.of_bound hRm.aestronglyMeasurable
      (C*(2*(C+C)*(C+C)*(‖y‖+C)+C*(C+C)^2))
    exact .of_forall fun ω => by
      obtain ⟨hx,hx',hp,hp',hHω⟩ := hb ω
      have hΔx := (norm_sub_le (x₁ ω) (x₀ ω)).trans (add_le_add hx' hx)
      have hΔp := (norm_sub_le (π₁ ω) (π₀ ω)).trans (add_le_add hp' hp)
      have hy := (norm_sub_le y (x₀ ω)).trans (add_le_add_right hx _)
      unfold R
      rw [norm_mul]
      refine mul_le_mul hHω ((norm_sub_le _ _).trans ?_) (norm_nonneg _) hC
      simp only [norm_mul,norm_pow,Real.norm_ofNat]
      exact add_le_add
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hΔp (by norm_num))
          hΔx (norm_nonneg _) (by positivity)) hy (norm_nonneg _) (by positivity))
        (mul_le_mul hp' (pow_le_pow_left₀ (norm_nonneg _) hΔx 2) (sq_nonneg _) hC)
  have hU : Integrable (fun ω => W ω*(π₁ ω-π₀ ω)) P :=
    (hiπ₁.sub hiπ₀).bdd_mul (hW.mono hm).aestronglyMeasurable (.of_forall hWb)
  have hJ : Integrable (fun ω => V ω*(x₁ ω-x₀ ω)) P :=
    (hiX₁.sub hiX₀).bdd_mul (hV.mono hm).aestronglyMeasurable (.of_forall hVb)
  calc
    _ = ∫ ω, R ω + (W ω*(π₁ ω-π₀ ω)+V ω*(x₁ ω-x₀ ω)) ∂P := by
      apply integral_congr_ae
      exact .of_forall fun ω => by dsimp only [W,V,R]; ring
    _ = ∫ ω, R ω ∂P := by
      let R₁ := fun ω => W ω*(π₁ ω-π₀ ω)
      let R₂ := fun ω => V ω*(x₁ ω-x₀ ω)
      change (∫ ω, R ω + (R₁+R₂) ω ∂P) = _
      rw [integral_add hRi (hU.add hJ)]
      change (∫ ω, R ω ∂P) + (∫ ω, R₁ ω + R₂ ω ∂P) = _
      rw [integral_add hU hJ,hWzero,hVzero,zero_add,add_zero]
    _ = _ := rfl

end
end SKSharp.Energy
