module
public import SX.Short.Statements.TwigShift

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKSharp.Twig SKUpper
open scoped InnerProductSpace

section Nested

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Finite Y]
  [MeasurableSingletonClass Y] {μ : Measure Ω}

private lemma finite_bound {α : Type} [Finite α] (g : α → ℝ) : ∃ C : ℝ, ∀ a, |g a| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun a => |g a|).bddAbove
  exact ⟨C, fun a => hC ⟨a, rfl⟩⟩

private lemma nested_meas (K : Kernel Ω Y) [IsMarkovKernel K] (h : Ω → Y → ℝ)
    (hm : ∀ y, Measurable fun ω => h ω y) :
    Measurable fun ω => ∫ y, h ω y ∂(K ω) := by
  have := Fintype.ofFinite Y
  have hK : ∀ y : Y, Measurable fun ω => (K ω).real {y} := fun y =>
    (Kernel.measurable_coe K (measurableSet_singleton y)).ennreal_toReal
  have hE : (fun ω => ∫ y, h ω y ∂(K ω)) = fun ω => ∑ y : Y, (K ω).real {y} * h ω y := by
    funext ω
    rw [integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  rw [hE]
  exact Finset.measurable_sum _ fun y _ => (hK y).mul (hm y)

private lemma nested_integrable (K : Kernel Ω Y) [IsMarkovKernel K] [IsFiniteMeasure μ]
    {h : Ω → Y → ℝ} (hm : ∀ y, Measurable fun ω => h ω y) {C : ℝ}
    (hC : ∀ ω y, |h ω y| ≤ C) :
    Integrable (fun ω => ∫ y, h ω y ∂(K ω)) μ := by
  refine Integrable.of_bound (nested_meas K h hm).aestronglyMeasurable C
    (Eventually.of_forall fun ω => ?_)
  have := norm_integral_le_of_norm_le_const (μ := K ω) (f := fun y => h ω y) (C := C)
    (Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hC ω y)
  simpa using this

private lemma nested_mono (K : Kernel Ω Y) [IsMarkovKernel K] [IsFiniteMeasure μ]
    {h₁ h₂ : Ω → Y → ℝ} (hm₁ : ∀ y, Measurable fun ω => h₁ ω y) {C₁ : ℝ}
    (hC₁ : ∀ ω y, |h₁ ω y| ≤ C₁) (hm₂ : ∀ y, Measurable fun ω => h₂ ω y) {C₂ : ℝ}
    (hC₂ : ∀ ω y, |h₂ ω y| ≤ C₂) (hle : ∀ ω y, h₁ ω y ≤ h₂ ω y) :
    ∫ ω, ∫ y, h₁ ω y ∂(K ω) ∂μ ≤ ∫ ω, ∫ y, h₂ ω y ∂(K ω) ∂μ :=
  integral_mono (nested_integrable K hm₁ hC₁) (nested_integrable K hm₂ hC₂)
    fun ω => integral_mono Integrable.of_finite Integrable.of_finite (fun y => hle ω y)

private lemma nested_abs_le (K : Kernel Ω Y) [IsMarkovKernel K] [IsFiniteMeasure μ]
    {g : Ω → Y → ℝ} (hm : ∀ y, Measurable fun ω => g ω y) {C : ℝ}
    (hC : ∀ ω y, |g ω y| ≤ C) :
    |∫ ω, ∫ y, g ω y ∂(K ω) ∂μ| ≤ ∫ ω, ∫ y, |g ω y| ∂(K ω) ∂μ := by
  have hm' : ∀ y, Measurable fun ω => |g ω y| := fun y => (hm y).abs
  have hC' : ∀ ω y, |(|g ω y|)| ≤ C := fun ω y => by rw [abs_abs]; exact hC ω y
  have h1 : |∫ ω, ∫ y, g ω y ∂(K ω) ∂μ| ≤ ∫ ω, |∫ y, g ω y ∂(K ω)| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ)
      (fun ω => ∫ y, g ω y ∂(K ω))
  refine h1.trans (integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _)
    (nested_integrable K hm' hC') (Eventually.of_forall fun ω => ?_))
  simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := K ω) (fun y => g ω y)

private lemma nested_add (K : Kernel Ω Y) [IsMarkovKernel K] [IsFiniteMeasure μ]
    {h₁ h₂ : Ω → Y → ℝ} (hm₁ : ∀ y, Measurable fun ω => h₁ ω y) {C₁ : ℝ}
    (hC₁ : ∀ ω y, |h₁ ω y| ≤ C₁) (hm₂ : ∀ y, Measurable fun ω => h₂ ω y) {C₂ : ℝ}
    (hC₂ : ∀ ω y, |h₂ ω y| ≤ C₂) :
    ∫ ω, ∫ y, (h₁ ω y + h₂ ω y) ∂(K ω) ∂μ =
      ∫ ω, ∫ y, h₁ ω y ∂(K ω) ∂μ + ∫ ω, ∫ y, h₂ ω y ∂(K ω) ∂μ := by
  have hpt : ∀ ω, ∫ y, (h₁ ω y + h₂ ω y) ∂(K ω) =
      (∫ y, h₁ ω y ∂(K ω)) + ∫ y, h₂ ω y ∂(K ω) :=
    fun ω => integral_add Integrable.of_finite Integrable.of_finite
  simp_rw [hpt]
  exact integral_add (nested_integrable K hm₁ hC₁) (nested_integrable K hm₂ hC₂)

omit [Finite Y] [MeasurableSingletonClass Y] in
private lemma nested_const_mul (K : Kernel Ω Y) (c : ℝ) (h : Ω → Y → ℝ) :
    ∫ ω, ∫ y, c * h ω y ∂(K ω) ∂μ = c * ∫ ω, ∫ y, h ω y ∂(K ω) ∂μ := by
  simp_rw [integral_const_mul]

end Nested

section Triple

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Finite Y]
  [MeasurableSingletonClass Y] {μ : Measure Ω}

private lemma abs_cross_le (x y : ℝ) : |x * y| ≤ (x ^ 2 + y ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]

private lemma sq_le_of_abs_le' {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  have h0 : 0 ≤ |x| := abs_nonneg x
  have := sq_abs x
  nlinarith

private lemma triple_bound (K : Kernel Ω Y) [IsMarkovKernel K] [IsFiniteMeasure μ]
    (g : Y → ℝ) (c : ℝ) (wt : Y → ℝ) (hc : 0 ≤ c)
    (hg : ∀ y, |g y| ≤ c * wt y) (σf σt : Ω → Y → ℝ)
    (hσf : ∀ y, Measurable fun ω => σf ω y) (hσt : ∀ y, Measurable fun ω => σt ω y)
    {B : ℝ} (hB : ∀ ω y, |σf ω y| ≤ B ∧ |σt ω y| ≤ B) :
    |∫ ω, ∫ y, g y * σf ω y * σt ω y ∂(K ω) ∂μ| ≤
      c / 2 * (∫ ω, ∫ y, wt y * σf ω y ^ 2 ∂(K ω) ∂μ + ∫ ω, ∫ y, wt y * σt ω y ^ 2 ∂(K ω) ∂μ) := by
  obtain ⟨Cw, hCw⟩ := finite_bound wt
  have hgC : ∀ y, |g y| ≤ c * Cw := fun y =>
    (hg y).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hCw y)) hc)
  have hbd : ∀ ω y, |g y * σf ω y * σt ω y| ≤ c * Cw * B * B := by
    intro ω y
    rw [abs_mul, abs_mul]
    have h1 := hgC y
    have h2 := (hB ω y).1
    have h3 := (hB ω y).2
    have hB0 : 0 ≤ B := (abs_nonneg _).trans h2
    have hcC : 0 ≤ c * Cw := (abs_nonneg _).trans h1
    exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) hcC) h3 (abs_nonneg _)
      (mul_nonneg hcC hB0)
  have hmeas : ∀ y, Measurable fun ω => g y * σf ω y * σt ω y := fun y =>
    ((measurable_const.mul (hσf y))).mul (hσt y)
  have key : ∀ ω y, |g y * σf ω y * σt ω y| ≤
      c / 2 * (wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2) := by
    intro ω y
    have hcw : 0 ≤ c * wt y := (abs_nonneg _).trans (hg y)
    have hx : |g y * σf ω y * σt ω y| = |g y| * |σf ω y * σt ω y| := by
      simp only [abs_mul, mul_assoc]
    rw [hx]
    have h1 : |g y| * |σf ω y * σt ω y| ≤
        (c * wt y) * (((σf ω y) ^ 2 + (σt ω y) ^ 2) / 2) :=
      mul_le_mul (hg y) (abs_cross_le _ _) (abs_nonneg _) hcw
    linarith [h1, show (c * wt y) * (((σf ω y) ^ 2 + (σt ω y) ^ 2) / 2) =
      c / 2 * (wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2) by ring]

  have hsq : ∀ (σ : Ω → Y → ℝ), (∀ ω y, |σ ω y| ≤ B) → ∀ ω y,
      |wt y * σ ω y ^ 2| ≤ Cw * (B * B) := by
    intro σ hσ ω y
    have h1 := hCw y
    have h2 := sq_le_of_abs_le' (hσ ω y)
    rw [abs_mul, abs_of_nonneg (sq_nonneg (σ ω y))]
    have hCwn : 0 ≤ Cw := (abs_nonneg _).trans h1
    exact mul_le_mul h1 (by nlinarith [h2]) (sq_nonneg _) hCwn
  have hmf : ∀ y, Measurable fun ω => wt y * σf ω y ^ 2 := fun y =>
    measurable_const.mul ((hσf y).pow_const 2)
  have hmt : ∀ y, Measurable fun ω => wt y * σt ω y ^ 2 := fun y =>
    measurable_const.mul ((hσt y).pow_const 2)
  have hsf := hsq σf (fun ω y => (hB ω y).1)
  have hst := hsq σt (fun ω y => (hB ω y).2)
  have hc2 : 0 ≤ c / 2 := div_nonneg hc (by norm_num)
  have hC2 : ∀ ω y, |c / 2 * (wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2)| ≤
      c / 2 * (Cw * (B * B) + Cw * (B * B)) := by
    intro ω y
    rw [abs_mul, abs_of_nonneg hc2]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (hsf ω y) (hst ω y))) hc2
  have hmRHS : ∀ y, Measurable fun ω => c / 2 * (wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2) :=
    fun y => measurable_const.mul ((hmf y).add (hmt y))
  have hkey : ∫ ω, ∫ y, |g y * σf ω y * σt ω y| ∂(K ω) ∂μ ≤
      ∫ ω, ∫ y, c / 2 * (wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2) ∂(K ω) ∂μ :=
    nested_mono K (fun y => (hmeas y).abs) (C₁ := c * Cw * B * B)
      (fun ω y => by rw [abs_abs]; exact hbd ω y) hmRHS (C₂ := c / 2 * (Cw * (B * B) + Cw * (B * B)))
      hC2 (fun ω y => key ω y)
  have e1 : ∫ ω, ∫ y, c / 2 * (wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2) ∂(K ω) ∂μ =
      c / 2 * ∫ ω, ∫ y, (wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2) ∂(K ω) ∂μ :=
    nested_const_mul K (c / 2) (fun ω y => wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2)
  have e2 : ∫ ω, ∫ y, (wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2) ∂(K ω) ∂μ =
      ∫ ω, ∫ y, wt y * σf ω y ^ 2 ∂(K ω) ∂μ + ∫ ω, ∫ y, wt y * σt ω y ^ 2 ∂(K ω) ∂μ :=
    nested_add K hmf (C₁ := Cw * (B * B)) (fun ω y => hsf ω y) hmt (C₂ := Cw * (B * B))
      (fun ω y => hst ω y)
  calc |∫ ω, ∫ y, g y * σf ω y * σt ω y ∂(K ω) ∂μ|
      ≤ ∫ ω, ∫ y, |g y * σf ω y * σt ω y| ∂(K ω) ∂μ :=
        nested_abs_le K hmeas (C := c * Cw * B * B) hbd
    _ ≤ ∫ ω, ∫ y, c / 2 * (wt y * σf ω y ^ 2 + wt y * σt ω y ^ 2) ∂(K ω) ∂μ := hkey
    _ = c / 2 * (∫ ω, ∫ y, wt y * σf ω y ^ 2 ∂(K ω) ∂μ + ∫ ω, ∫ y, wt y * σt ω y ^ 2 ∂(K ω) ∂μ) := by
        rw [e1, e2]

end Triple

section Band

variable {f : Fixed} (b : Band f)

private lemma band_sign_facts :
    2 ≤ b.D.N ∧ 0 < b.D.ρ ∧ 0 < b.A ∧ 0 ≤ b.v ∧ 0 ≤ b.M ∧ 0 ≤ b.r ∧ 0 ≤ b.W ∧ 0 ≤ b.F := by
  obtain ⟨hρ0, hρ1⟩ := b.ht
  have hN : 2 ≤ b.D.N := by
    have h1 : b.D.N = b.row + 1 := b.hN
    have h2 := b.hr
    omega
  have hρ : 0 < b.D.ρ := hρ0
  have hNpos : (0:ℝ) < (b.D.N : ℝ) := by exact_mod_cast (by omega : 0 < b.D.N)
  have hEW : 0 < endpointWidth b.D.N := Real.rpow_pos_of_pos hNpos _
  have hhard : 0 < hardStart b.D.N := by
    unfold hardStart; exact pow_pos hEW 2
  have hA : 0 < b.A := div_pos hρ hhard
  have hr : 0 ≤ b.r := by
    unfold Band.r radius; exact Real.rpow_nonneg hNpos.le _
  have hv : 0 ≤ b.v := by
    have := b.floor
    have h0 : 0 ≤ (b.D.ρ / hardStart b.D.N) ^ (-(501/500:ℝ)) :=
      Real.rpow_nonneg (div_nonneg hρ.le hhard.le) _
    exact h0.trans this
  have hM : 0 ≤ b.M := by
    unfold Band.M clockMass fieldSpeed
    exact mul_nonneg hNpos.le (mul_nonneg (sq_nonneg _) hρ.le)
  have hW : 0 ≤ b.W := by
    unfold Band.W; unfold SKSharp.UpperFlank.width
    exact mul_nonneg hr (Real.rpow_nonneg hA.le _)
  have hF : 0 ≤ b.F := by
    unfold Band.F; unfold SKSharp.UpperFlank.fineDensity
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hA.le _)) (Real.sqrt_nonneg _)
  exact ⟨hN, hρ, hA, hv, hM, hr, hW, hF⟩

private lemma upper_shift_nonneg' (r A : ℝ) (i : ℕ) (hr : 0 ≤ r) (hA : 0 ≤ A) :
    0 ≤ SKSharp.UpperFlank.upperShift r A i := by
  unfold SKSharp.UpperFlank.upperShift SKSharp.UpperFlank.upperShiftExponent
  exact mul_nonneg (mul_nonneg hr (pow_nonneg hA _)) (by positivity)

variable {Z : Type} [MeasurableSpace Z] {a : ℕ} (s : Shift b Z a)

private lemma shift_h_spanMax_nonneg : 0 ≤ s.h ∧ 0 ≤ s.spanMax := by
  obtain ⟨-, -, hA, -, -, hr, -, -⟩ := band_sign_facts b
  have hh : 0 ≤ s.h := by
    unfold Shift.h
    exact upper_shift_nonneg' _ _ _ hr hA.le
  refine ⟨hh, ?_⟩
  unfold Shift.spanMax SKSharp.UpperFlank.upperTotalSpan SKSharp.UpperFlank.upperRankShift
    SKSharp.UpperFlank.upperGrowth
  refine mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ?_) (by positivity)) ?_
  · exact mul_nonneg (pow_nonneg hA.le _) (by positivity)
  · exact mul_nonneg hA.le (upper_shift_nonneg' _ _ _ hr hA.le)

private lemma drift_base_nonneg : 0 ≤ driftBase s := by
  obtain ⟨-, -, -, -, hM, -, hW, hF⟩ := band_sign_facts b
  obtain ⟨hh, hsp⟩ := shift_h_spanMax_nonneg b s
  unfold driftBase
  exact div_nonneg (mul_nonneg hF (add_nonneg hW hsp))
    (mul_nonneg (mul_nonneg hM (sq_nonneg _)) hh)

private lemma rest_base_nonneg (z : Z) : 0 ≤ restBase s z := by
  obtain ⟨-, -, -, -, hM, -, -, hF⟩ := band_sign_facts b
  obtain ⟨hh, -⟩ := shift_h_spanMax_nonneg b s
  have hphys : 0 ≤ physicalThermalSquare b.D (s.o z) := by
    unfold physicalThermalSquare
    exact integral_nonneg fun _ => sq_nonneg _
  unfold restBase
  refine div_nonneg (mul_nonneg hF hphys) ?_
  exact mul_nonneg (mul_nonneg (mul_nonneg hM (sq_nonneg _)) hh) (sq_nonneg _)

private lemma psi_nonneg' (z : Z) (ω : SKSharp.Path.Point b.D) : 0 ≤ psi s z ω := by
  unfold psi
  exact add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ => SKSharp.Path.sidePair_nonneg _ _ _ _ _)

private lemma energy_nonneg' (z : Z) (p : Level) : 0 ≤ energy s z p := by
  obtain ⟨hN, hρ, -⟩ := band_sign_facts b
  unfold energy
  refine integral_nonneg_of_ae ?_
  filter_upwards [(SKSharp.Energy.covarianceForm_longitudinal b.D hN hρ p).2.1] with ω hω
  exact mul_nonneg (psi_nonneg' b s z ω) (add_nonneg hω (SKSharp.Energy.V_nonneg b.D p ω))

end Band

section Word

variable {f : Fixed} (b : Band f) {l : ℕ}

private lemma word_nonneg (τ : Fin l → Level) (y : Record b.D l) : 0 ≤ Word b τ y := by
  obtain ⟨-, -, -, -, -, -, hW, -⟩ := band_sign_facts b
  unfold Word
  exact Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hW)

end Word

section Directions

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [Finite Y]
  [MeasurableSingletonClass Y] {μ : Measure Ω}

private lemma wsq_abs_le {x w Cw M : ℝ} (hw : |w| ≤ Cw) (hx : |x| ≤ M) (hC : 0 ≤ Cw) :
    |w * x ^ 2| ≤ Cw * M ^ 2 := by
  rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  have : x ^ 2 ≤ M ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  exact mul_le_mul hw this (sq_nonneg _) hC

private lemma sq_split3 (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

private lemma inner_bd {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x d : E)
    {M N : ℝ} (hx : ‖x‖ ≤ M) (hd : ‖d‖ ≤ N) : |inner ℝ x d| ≤ M * N :=
  (abs_real_inner_le_norm x d).trans
    (mul_le_mul hx hd (norm_nonneg _) ((norm_nonneg _).trans hx))

private lemma meas_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {x d : Ω → E}
    (hx : Measurable x) (hd : Measurable d) : Measurable fun ω => inner ℝ (x ω) (d ω) :=
  (continuous_inner.measurable).comp (hx.prodMk hd)

private lemma split_bound (K : Kernel Ω Y) [IsMarkovKernel K] [IsFiniteMeasure μ]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
    (wt : Y → ℝ) (hw : ∀ y, 0 ≤ wt y) (u a b c : Ω → Y → E) (d : Ω → E)
    (hu : ∀ ω y, u ω y = a ω y + b ω y + c ω y)
    (ha : ∀ y, Measurable fun ω => a ω y) (hb : ∀ y, Measurable fun ω => b ω y)
    (hc : ∀ y, Measurable fun ω => c ω y) (hd : Measurable d)
    (hab : ∀ ω y, ‖a ω y‖ ≤ 2 ∧ ‖b ω y‖ ≤ 2 ∧ ‖c ω y‖ ≤ 2) (hdn : ∀ ω, ‖d ω‖ ≤ 2) :
    ∫ ω, ∫ y, wt y * inner ℝ (u ω y) (d ω) ^ 2 ∂(K ω) ∂μ ≤
      3 * (∫ ω, ∫ y, wt y * inner ℝ (a ω y) (d ω) ^ 2 ∂(K ω) ∂μ +
        ∫ ω, ∫ y, wt y * inner ℝ (b ω y) (d ω) ^ 2 ∂(K ω) ∂μ +
        ∫ ω, ∫ y, wt y * inner ℝ (c ω y) (d ω) ^ 2 ∂(K ω) ∂μ) := by
  obtain ⟨Cw, hCw⟩ := finite_bound wt
  have hmu : ∀ y, Measurable fun ω => u ω y := fun y => by
    simp_rw [hu]; exact ((ha y).add (hb y)).add (hc y)
  have hun : ∀ ω y, ‖u ω y‖ ≤ 6 := fun ω y => by
    rw [hu]
    have h1 := norm_add_le (a ω y + b ω y) (c ω y)
    have h2 := norm_add_le (a ω y) (b ω y)
    linarith [hab ω y]
  have hmI : ∀ x : Ω → Y → E, (∀ y, Measurable fun ω => x ω y) → ∀ y,
      Measurable fun ω => wt y * inner ℝ (x ω y) (d ω) ^ 2 := fun x hx y =>
    measurable_const.mul ((meas_inner (hx y) hd).pow_const 2)
  have hbI : ∀ (x : Ω → Y → E), (∀ ω y, ‖x ω y‖ ≤ 6) → ∀ ω y,
      |wt y * inner ℝ (x ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 := by
    intro x hx ω y
    have h0 : 0 ≤ Cw := (abs_nonneg _).trans (hCw y)
    exact wsq_abs_le (hCw y) (inner_bd (x ω y) (d ω) (hx ω y) (hdn ω)) h0
  have hpt : ∀ ω y, wt y * inner ℝ (u ω y) (d ω) ^ 2 ≤
      3 * (wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2 +
        wt y * inner ℝ (c ω y) (d ω) ^ 2) := by
    intro ω y
    have h := mul_le_mul_of_nonneg_left
      (sq_split3 (inner ℝ (a ω y) (d ω)) (inner ℝ (b ω y) (d ω)) (inner ℝ (c ω y) (d ω))) (hw y)
    rw [hu, inner_add_left, inner_add_left]
    nlinarith [h]
  have hmA := hmI a (fun y => ha y)
  have hmB := hmI b (fun y => hb y)
  have hmC := hmI c (fun y => hc y)
  have hCA : ∀ ω y, |wt y * inner ℝ (a ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 :=
    hbI a (fun ω y => by linarith [(hab ω y).1])
  have hCB : ∀ ω y, |wt y * inner ℝ (b ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 :=
    hbI b (fun ω y => by linarith [(hab ω y).2.1])
  have hCC : ∀ ω y, |wt y * inner ℝ (c ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 :=
    hbI c (fun ω y => by linarith [(hab ω y).2.2])
  have hCU : ∀ ω y, |wt y * inner ℝ (u ω y) (d ω) ^ 2| ≤ Cw * (6 * 2) ^ 2 := hbI u hun
  have hmAB : ∀ y, Measurable fun ω =>
      wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2 :=
    fun y => (hmA y).add (hmB y)
  have hCAB : ∀ ω y, |wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2| ≤
      Cw * (6 * 2) ^ 2 + Cw * (6 * 2) ^ 2 := fun ω y =>
    (abs_add_le _ _).trans (add_le_add (hCA ω y) (hCB ω y))
  have hmABC : ∀ y, Measurable fun ω =>
      (wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2) +
        wt y * inner ℝ (c ω y) (d ω) ^ 2 :=
    fun y => (hmAB y).add (hmC y)
  have hCABC : ∀ ω y, |(wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2) +
      wt y * inner ℝ (c ω y) (d ω) ^ 2| ≤ (Cw * (6 * 2) ^ 2 + Cw * (6 * 2) ^ 2) + Cw * (6 * 2) ^ 2 :=
    fun ω y => (abs_add_le _ _).trans (add_le_add (hCAB ω y) (hCC ω y))
  have e1 : ∫ ω, ∫ y, (wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2)
      ∂(K ω) ∂μ = (∫ ω, ∫ y, wt y * inner ℝ (a ω y) (d ω) ^ 2 ∂(K ω) ∂μ) +
        ∫ ω, ∫ y, wt y * inner ℝ (b ω y) (d ω) ^ 2 ∂(K ω) ∂μ :=
    nested_add K (h₁ := fun ω y => wt y * inner ℝ (a ω y) (d ω) ^ 2) hmA (fun ω y => hCA ω y)
      (h₂ := fun ω y => wt y * inner ℝ (b ω y) (d ω) ^ 2) hmB (fun ω y => hCB ω y)
  have e2 : ∫ ω, ∫ y, ((wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2) +
      wt y * inner ℝ (c ω y) (d ω) ^ 2) ∂(K ω) ∂μ =
      (∫ ω, ∫ y, (wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2)
        ∂(K ω) ∂μ) + ∫ ω, ∫ y, wt y * inner ℝ (c ω y) (d ω) ^ 2 ∂(K ω) ∂μ :=
    nested_add K (h₁ := fun ω y => wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2)
      hmAB (fun ω y => hCAB ω y) (h₂ := fun ω y => wt y * inner ℝ (c ω y) (d ω) ^ 2) hmC
      (fun ω y => hCC ω y)
  have e3 : ∫ ω, ∫ y, 3 * ((wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2) +
      wt y * inner ℝ (c ω y) (d ω) ^ 2) ∂(K ω) ∂μ =
      3 * ∫ ω, ∫ y, ((wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2) +
        wt y * inner ℝ (c ω y) (d ω) ^ 2) ∂(K ω) ∂μ :=
    nested_const_mul K 3 (fun ω y => (wt y * inner ℝ (a ω y) (d ω) ^ 2 +
      wt y * inner ℝ (b ω y) (d ω) ^ 2) + wt y * inner ℝ (c ω y) (d ω) ^ 2)
  have hle : ∫ ω, ∫ y, wt y * inner ℝ (u ω y) (d ω) ^ 2 ∂(K ω) ∂μ ≤
      ∫ ω, ∫ y, 3 * ((wt y * inner ℝ (a ω y) (d ω) ^ 2 + wt y * inner ℝ (b ω y) (d ω) ^ 2) +
        wt y * inner ℝ (c ω y) (d ω) ^ 2) ∂(K ω) ∂μ :=
    nested_mono K (h₁ := fun ω y => wt y * inner ℝ (u ω y) (d ω) ^ 2) (hmI u hmu)
      hCU (h₂ := fun ω y => 3 * ((wt y * inner ℝ (a ω y) (d ω) ^ 2 +
        wt y * inner ℝ (b ω y) (d ω) ^ 2) + wt y * inner ℝ (c ω y) (d ω) ^ 2))
      (fun y => measurable_const.mul (hmABC y))
      (C₂ := 3 * ((Cw * (6 * 2) ^ 2 + Cw * (6 * 2) ^ 2) + Cw * (6 * 2) ^ 2))
      (fun ω y => by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
        exact mul_le_mul_of_nonneg_left (hCABC ω y) (by norm_num))
      (fun ω y => hpt ω y)
  rw [e3, e2, e1] at hle
  linarith [hle]

end Directions

section BandDir

open SKSharp.Path (unitSpin)

variable {f : Fixed} (b : Band f) {Z : Type} [MeasurableSpace Z] {a : ℕ} (s : Shift b Z a)

private lemma pay_split (hN : 2 ≤ b.D.N) (ht : 0 < b.D.ρ) (z : Z) (K : Weight b.D s.l)
    [IsMarkovKernel K] (j : Bool) :
    payDir s z K (fun _ y => unitSpin b.D (y.2 j)) ≤
      3 * (payDir s z K (along s z) + payDir s z K (drift s z) + payDir s z K (rest s z j)) := by
  have hxm : ∀ q : Level, Measurable (SKSharp.Path.x b.D q) :=
    fun q => SKSharp.Path.xMeas hN ht q
  have hu : ∀ (ω : SKSharp.Path.Point b.D) (y : Record b.D s.l),
      unitSpin b.D (y.2 j) = along s z ω y + drift s z ω y + rest s z j ω y := by
    intro ω y
    simp only [along, drift, rest]
    abel
  have hab : ∀ (ω : SKSharp.Path.Point b.D) (y : Record b.D s.l),
      ‖along s z ω y‖ ≤ 2 ∧ ‖drift s z ω y‖ ≤ 2 ∧ ‖rest s z j ω y‖ ≤ 2 := by
    intro ω y
    have h1 := SKSharp.Path.meanNorm b.D (s.t z) ω
    have h2 := SKSharp.Path.meanNorm b.D (s.o z) ω
    have h3 := SKSharp.Path.unitSpin_norm b.D (y.2 j)
    refine ⟨?_, ?_, ?_⟩
    · show ‖SKSharp.Path.x b.D (s.t z) ω‖ ≤ 2
      linarith
    · show ‖SKSharp.Path.x b.D (s.o z) ω - SKSharp.Path.x b.D (s.t z) ω‖ ≤ 2
      exact (norm_sub_le _ _).trans (by linarith)
    · show ‖unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (s.o z) ω‖ ≤ 2
      exact (norm_sub_le _ _).trans (by linarith)
  have hdn : ∀ ω : SKSharp.Path.Point b.D, ‖dx s z ω‖ ≤ 2 := fun ω => by
    have h1 := SKSharp.Path.meanNorm b.D (s.p' z) ω
    have h2 := SKSharp.Path.meanNorm b.D (s.p z) ω
    exact (norm_sub_le _ _).trans (by linarith)
  unfold payDir
  exact split_bound (K := K) (fun y => Word b (s.τ z) y) (fun y => word_nonneg b (s.τ z) y)
    (fun _ y => unitSpin b.D (y.2 j)) (along s z) (drift s z) (rest s z j) (dx s z) hu
    (fun y => hxm (s.t z)) (fun y => (hxm (s.o z)).sub (hxm (s.t z)))
    (fun y => measurable_const.sub (hxm (s.o z)))
    ((hxm (s.p' z)).sub (hxm (s.p z))) (fun ω y => hab ω y) hdn

private lemma raw_diff_bound (hN : 2 ≤ b.D.N) (ht : 0 < b.D.ρ) (z : Z) (K : Weight b.D s.l)
    [IsMarkovKernel K] (G : JointTest s.l b.D.N) (c : ℝ) (hc : 0 ≤ c)
    (hG : ∀ y : Record b.D s.l, |G (lifted y)| ≤ c * Word b (s.τ z) y) :
    |integrated K (fun ω y => G (lifted y) * inner ℝ (unitSpin b.D (y.2 false)) (dx s z ω) *
        inner ℝ (unitSpin b.D (y.2 true)) (dx s z ω))| ≤
      c / 2 * (payDir s z K (fun _ y => unitSpin b.D (y.2 false)) +
        payDir s z K (fun _ y => unitSpin b.D (y.2 true))) := by
  have hxm : ∀ q : Level, Measurable (SKSharp.Path.x b.D q) :=
    fun q => SKSharp.Path.xMeas hN ht q
  have hdn : ∀ ω : SKSharp.Path.Point b.D, ‖dx s z ω‖ ≤ 2 := fun ω => by
    have h1 := SKSharp.Path.meanNorm b.D (s.p' z) ω
    have h2 := SKSharp.Path.meanNorm b.D (s.p z) ω
    exact (norm_sub_le _ _).trans (by linarith)
  have hdm : Measurable (dx s z) := (hxm (s.p' z)).sub (hxm (s.p z))
  have hB : ∀ (j : Bool) (ω : SKSharp.Path.Point b.D) (y : Record b.D s.l),
      |inner ℝ (unitSpin b.D (y.2 j)) (dx s z ω)| ≤ 2 := by
    intro j ω y
    have h := inner_bd (unitSpin b.D (y.2 j)) (dx s z ω) (M := 1) (N := 2)
      (le_of_eq (SKSharp.Path.unitSpin_norm b.D (y.2 j))) (hdn ω)
    linarith
  have key := triple_bound (μ := SKSharp.Path.law b.D) (K := K) (fun y => G (lifted y)) c
    (fun y => Word b (s.τ z) y) hc hG
    (fun ω y => inner ℝ (unitSpin b.D (y.2 false)) (dx s z ω))
    (fun ω y => inner ℝ (unitSpin b.D (y.2 true)) (dx s z ω))
    (fun y => meas_inner measurable_const hdm) (fun y => meas_inner measurable_const hdm)
    (B := 2) (fun ω y => ⟨hB false ω y, hB true ω y⟩)
  unfold payDir
  exact key

end BandDir

section Rates

private lemma rate_mono' {k M m : ℕ} (h : k ≤ M) : rate k m ≤ rate M m := by
  unfold rate
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma rate_nonneg' (k m : ℕ) : 0 ≤ rate k m := by
  unfold rate; positivity

private lemma rate_one_le' (k m : ℕ) : 1 ≤ rate k m := by
  unfold rate; exact one_le_pow₀ (by norm_num)

private lemma rate_sq_le (M m : ℕ) : (2:ℝ) ^ 24 * (rate M m * rate M m) ≤ rate (2 * M + 24) m := by
  unfold rate
  have hq : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hexp : 24 + M * (m + 1) ^ 2 + M * (m + 1) ^ 2 ≤ (2 * M + 24) * (m + 1) ^ 2 := by
    nlinarith
  calc (2:ℝ) ^ 24 * ((2:ℝ) ^ (M * (m + 1) ^ 2) * (2:ℝ) ^ (M * (m + 1) ^ 2))
      = (2:ℝ) ^ (24 + M * (m + 1) ^ 2 + M * (m + 1) ^ 2) := by
        rw [pow_add, pow_add]; ring
    _ ≤ (2:ℝ) ^ ((2 * M + 24) * (m + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) hexp

end Rates

section Arith

private lemma pay_arith (Pf Pa Pd Pr Pres cen Et Eo Ep dB rB rk rj ri R Q : ℝ)
    (h1 : Pf ≤ 3 * (Pa + Pd + Pr)) (hA : Pa ≤ rk * Et) (hD : Pd ≤ rj * dB)
    (hR : Pr ≤ ri * cen + Pres) (hcen : cen ≤ Eo + Ep) (hPres : Pres ≤ 17280 * rB)
    (hri : 0 ≤ ri) (hrk : rk ≤ R) (hrj : rj ≤ R) (hri' : ri ≤ R) (hR1 : 1 ≤ R)
    (hEt : 0 ≤ Et) (hEo : 0 ≤ Eo) (hEp : 0 ≤ Ep) (hdB : 0 ≤ dB) (hrB : 0 ≤ rB)
    (hQ : Q = Et + Eo + Ep + dB + rB) : Pf ≤ 3 * (R * (17280 * Q)) := by
  subst hQ
  have hR0 : 0 ≤ R := le_trans zero_le_one hR1
  have e1 : rk * Et ≤ R * Et := mul_le_mul_of_nonneg_right hrk hEt
  have e2 : rj * dB ≤ R * dB := mul_le_mul_of_nonneg_right hrj hdB
  have e3 : ri * cen ≤ R * (Eo + Ep) :=
    (mul_le_mul_of_nonneg_left hcen hri).trans (mul_le_mul_of_nonneg_right hri' (by linarith))
  have e4 : Pres ≤ R * (17280 * rB) :=
    hPres.trans (le_mul_of_one_le_left (by linarith) hR1)
  have hXY : Et + dB + (Eo + Ep) + 17280 * rB ≤ 17280 * (Et + Eo + Ep + dB + rB) := by linarith
  have hRXY := mul_le_mul_of_nonneg_left hXY hR0
  have eq : R * (Et + dB + (Eo + Ep) + 17280 * rB) =
      R * Et + R * dB + R * (Eo + Ep) + R * (17280 * rB) := by ring
  linarith

private lemma tail_arith (c R Q T : ℝ) (hc0 : 0 ≤ c) (hcR : c ≤ R) (hR0 : 0 ≤ R)
    (hQ0 : 0 ≤ Q) (hT : (2:ℝ) ^ 24 * (R * R) ≤ T) :
    8 * (24 * (c / 2 * (3 * (R * (17280 * Q)) + 3 * (R * (17280 * Q))))) ≤ T * Q := by
  have e0 : 8 * (24 * (c / 2 * (3 * (R * (17280 * Q)) + 3 * (R * (17280 * Q))))) =
      9953280 * ((c * R) * Q) := by ring
  rw [e0]
  have hcR' : c * R ≤ R * R := mul_le_mul_of_nonneg_right hcR hR0
  have hcRQ : (c * R) * Q ≤ (R * R) * Q := mul_le_mul_of_nonneg_right hcR' hQ0
  have h24 : (9953280:ℝ) * ((c * R) * Q) ≤ (2:ℝ) ^ 24 * ((c * R) * Q) :=
    mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (mul_nonneg hc0 hR0) hQ0)
  calc 9953280 * ((c * R) * Q) ≤ (2:ℝ) ^ 24 * ((c * R) * Q) := h24
    _ ≤ (2:ℝ) ^ 24 * ((R * R) * Q) := mul_le_mul_of_nonneg_left hcRQ (by norm_num)
    _ = (2:ℝ) ^ 24 * (R * R) * Q := by ring
    _ ≤ T * Q := mul_le_mul_of_nonneg_right hT hQ0

private lemma per_U_arith (co dif c Pf Pt X : ℝ) (hco : |co| ≤ 24)
    (hdif : |dif| ≤ c / 2 * (Pf + Pt)) (hc0 : 0 ≤ c) (hPf : Pf ≤ X) (hPt : Pt ≤ X) :
    |co * dif| ≤ 24 * (c / 2 * (X + X)) := by
  rw [abs_mul]
  have h1 : |co| * |dif| ≤ 24 * |dif| := mul_le_mul_of_nonneg_right hco (abs_nonneg _)
  have h2 : c / 2 * (Pf + Pt) ≤ c / 2 * (X + X) :=
    mul_le_mul_of_nonneg_left (add_le_add hPf hPt) (by linarith)
  have h3 : 24 * |dif| ≤ 24 * (c / 2 * (X + X)) :=
    mul_le_mul_of_nonneg_left (hdif.trans h2) (by norm_num)
  linarith

end Arith

section PerZ

open SKSharp.Path (unitSpin)

variable {f : Fixed} {Z : Type} [MeasurableSpace Z]

private lemma per_z_bound (b : Band f) {a : ℕ} (s : Shift b Z a)
    (k j i M : ℕ) (hkM : k ≤ M) (hjM : j ≤ M) (hiM : i ≤ M) (haM : a ≤ M)
    (hst : Stencils b) (hinc : Increment b) (hsum : SumControl b) (cS : ℕ) (hS : Slope b cS)
    (hN : 2 ≤ b.D.N) (ht : 0 < b.D.ρ) (z : Z)
    (hMono : Monotone (s.τ z)) (hτp : ∀ i, s.τ z i ≤ s.p z) (hpp : s.p z ≤ s.p' z)
    (hIgn : SKSharp.Heat.Sites.IgnoresMovingPair (D := b.D) (s.G z) (none, false) (none, true))
    (hGb : ∀ y : Record b.D s.l, |s.G z (lifted y)| ≤ rate a s.m * Word b (s.τ z) y)
    (hax : ∀ K : Weight b.D s.l, PastLaw b.D s.e (s.τ z) K →
      payDir s z K (along s z) ≤ rate k s.m * energy s z (s.t z))
    (hdr : ∀ K : Weight b.D s.l, PastLaw b.D s.e (s.τ z) K →
      payDir s z K (drift s z) ≤ rate j s.m * driftBase s)
    (hrem : ∀ K : Weight b.D s.l, PastLaw b.D s.e (s.τ z) K → ∀ jb : Bool,
      payDir s z K (rest s z jb) ≤ rate i s.m * centeredTerm s z + residualTerm s z K jb)
    (htr : centeredTerm s z ≤ energy s z (s.o z) + energy s z (s.p z))
    (hres : ∀ K : Weight b.D s.l, PastLaw b.D s.e (s.τ z) K → ∀ jb : Bool,
      residualTerm s z K jb ≤ 17280 * restBase s z)
    (hEt : 0 ≤ energy s z (s.t z)) (hEo : 0 ≤ energy s z (s.o z))
    (hEp : 0 ≤ energy s z (s.p z)) (hdB : 0 ≤ driftBase s) (hrB : 0 ≤ restBase s z) :
    |s.E z| ≤ rate (2 * M + 24) s.m * (allEnergy s z + driftBase s + restBase s z) := by
  have hQdef : allEnergy s z + driftBase s + restBase s z =
      energy s z (s.t z) + energy s z (s.o z) + energy s z (s.p z) + driftBase s + restBase s z := by
    unfold allEnergy; ring
  have hQ0 : 0 ≤ allEnergy s z + driftBase s + restBase s z := by
    rw [hQdef]; linarith
  have hR0 := rate_nonneg' M s.m
  have hR1 := rate_one_le' M s.m
  have hri0 := rate_nonneg' i s.m
  have hc0 := rate_nonneg' a s.m
  have hpay : ∀ (K : Weight b.D s.l), PastLaw b.D s.e (s.τ z) K → ∀ jb : Bool,
      payDir s z K (fun _ y => unitSpin b.D (y.2 jb)) ≤
        3 * (rate M s.m * (17280 * (allEnergy s z + driftBase s + restBase s z))) := by
    intro K hPL jb
    have : IsMarkovKernel K := hPL.1
    exact pay_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (pay_split b s hN ht z K jb) (hax K hPL)
      (hdr K hPL) (hrem K hPL jb) htr (hres K hPL jb) hri0 (rate_mono' hkM) (rate_mono' hjM)
      (rate_mono' hiM) hR1 hEt hEo hEp hdB hrB hQdef
  obtain ⟨X, hX⟩ : ∃ X : ℝ, 3 * (rate M s.m * (17280 * (allEnergy s z + driftBase s + restBase s z)))
      = X := ⟨_, rfl⟩
  have hpayX : ∀ (K : Weight b.D s.l), PastLaw b.D s.e (s.τ z) K → ∀ jb : Bool,
      payDir s z K (fun _ y => unitSpin b.D (y.2 jb)) ≤ X := fun K hPL jb => by
    rw [← hX]; exact hpay K hPL jb
  have hX0 : 0 ≤ X := by
    rw [← hX]; exact mul_nonneg (by norm_num) (mul_nonneg hR0 (mul_nonneg (by norm_num) hQ0))
  have hU : ∀ U : Tree s.l, s.e.valid (s.τ z s.e.slot) U →
      |coeff b s.e (s.τ z) (s.p' z) U * raw b s.e (s.τ z) (s.G z) (s.p' z) U -
        coeff b s.e (s.τ z) (s.p' z) U * raw b s.e (s.τ z) (s.G z) (s.p z) U| ≤
      24 * (rate a s.m / 2 * (X + X)) := by
    intro U hU
    obtain ⟨K, -, hPL, hStn⟩ := hst s.l s.e (s.τ z) hMono U hU
    have : IsMarkovKernel K := hPL.1
    have hτpp : ∀ i, s.τ z i ≤ s.p' z := fun i => (hτp i).trans hpp
    have hrp' := hStn (s.G z) hIgn (s.p' z) hτpp
    have hrp := hStn (s.G z) hIgn (s.p z) hτp
    have hI := hinc s.l s.e (s.τ z) K hPL (s.G z) (s.p z) (s.p' z) hτp hpp
    dsimp only at hI
    have hdiff : raw b s.e (s.τ z) (s.G z) (s.p' z) U - raw b s.e (s.τ z) (s.G z) (s.p z) U =
        integrated K (fun ω y => s.G z (lifted y) * inner ℝ (unitSpin b.D (y.2 false))
          (dx s z ω) * inner ℝ (unitSpin b.D (y.2 true)) (dx s z ω)) := by
      rw [hrp', hrp]; exact hI
    have hRD := raw_diff_bound b s hN ht z K (s.G z) (rate a s.m) hc0 hGb
    have hco := (hS s.m s.l s.hl s.e (s.τ z) hMono U hU (s.p' z) (s.p' z) hτpp le_rfl).1
    have hPf := hpayX K hPL false
    have hPt := hpayX K hPL true
    have e : coeff b s.e (s.τ z) (s.p' z) U * raw b s.e (s.τ z) (s.G z) (s.p' z) U -
        coeff b s.e (s.τ z) (s.p' z) U * raw b s.e (s.τ z) (s.G z) (s.p z) U =
        coeff b s.e (s.τ z) (s.p' z) U *
          (raw b s.e (s.τ z) (s.G z) (s.p' z) U - raw b s.e (s.τ z) (s.G z) (s.p z) U) := by ring
    rw [e]
    exact per_U_arith _ _ _ _ _ _ hco (by rw [hdiff]; exact hRD) hc0 hPf hPt
  have hB0 : 0 ≤ 24 * (rate a s.m / 2 * (X + X)) :=
    mul_nonneg (by norm_num) (mul_nonneg (div_nonneg hc0 (by norm_num)) (by linarith))
  have hsumB := hsum s.l s.e (s.τ z) hMono (s.G z) (s.p' z) (s.p' z) (s.p z) (s.p' z)
    (fun i => (hτp i).trans hpp) le_rfl hτp hpp _ hB0 hU
  have hfin := tail_arith (rate a s.m) (rate M s.m) (allEnergy s z + driftBase s + restBase s z)
    (rate (2 * M + 24) s.m) hc0 (rate_mono' haM) hR0 hQ0 (rate_sq_le M s.m)
  calc |s.E z| ≤ 8 * (24 * (rate a s.m / 2 * (X + X))) := hsumB
    _ = 8 * (24 * (rate a s.m / 2 * (3 * (rate M s.m * (17280 *
          (allEnergy s z + driftBase s + restBase s z))) + 3 * (rate M s.m * (17280 *
          (allEnergy s z + driftBase s + restBase s z)))))) := by rw [← hX]
    _ ≤ rate (2 * M + 24) s.m * (allEnergy s z + driftBase s + restBase s z) := hfin

end PerZ

public theorem TwigPhysical : SKSharp.Twig.PhysicalStatement := by
  intro a k j i
  refine ⟨2 * max a (max k (max j i)) + 24, ?_⟩
  intro f b Z _ s hst hinc hsum hslope hready hax hdr hrem htr hres
  obtain ⟨cS, hS⟩ := hslope
  have hN : 2 ≤ b.D.N := (band_sign_facts b).1
  have ht : 0 < b.D.ρ := (band_sign_facts b).2.1
  have hkM : k ≤ max a (max k (max j i)) := by simp
  have hjM : j ≤ max a (max k (max j i)) := by simp
  have hiM : i ≤ max a (max k (max j i)) := by simp
  have haM : a ≤ max a (max k (max j i)) := by simp
  unfold Ready at hready
  have hrd := hready.2.2.2.2.2.2
  unfold Axial at hax
  unfold Drift at hdr
  unfold Remove at hrem
  unfold Trace at htr
  unfold Residual at hres
  unfold Physical
  filter_upwards [hax, hdr, hrem, htr, hres, hrd, s.span, s.test] with z hAx hDr hRm hTr hRs
    hRd hSp hTs
  have hMono : Monotone (s.τ z) := hSp.1
  have hτp : ∀ i, s.τ z i ≤ s.p z := by
    intro i
    have hlast : i ≤ s.last := by
      rw [Fin.le_def]
      show (i : ℕ) ≤ s.l - 1
      have := i.isLt
      omega
    exact (hMono hlast).trans hRd.2.2.1.le
  have hpp : s.p z ≤ s.p' z := hRd.2.1.le
  obtain ⟨hIgn, hbd, -⟩ := hTs
  have hGb : ∀ y : Record b.D s.l, |s.G z (lifted y)| ≤ rate a s.m * Word b (s.τ z) y :=
    fun y => hbd (lifted y)
  exact per_z_bound b s k j i _ hkM hjM hiM haM hst hinc hsum cS hS hN ht z hMono hτp hpp
    hIgn hGb hAx hDr hRm hTr hRs (energy_nonneg' b s z _) (energy_nonneg' b s z _)
    (energy_nonneg' b s z _) (drift_base_nonneg b s) (rest_base_nonneg b s z)

end SKSharp.Short.Proofs
