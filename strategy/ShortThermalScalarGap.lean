module
public import ShortThermalScalarNative
public import FRSB.BrownianCrossRemainder
public import FRSB.ConstantMassGrowthRefined
public import FRSB.GammaEndpoints

@[expose] public section

open Set MeasureTheory ProbabilityTheory FRSB
open scoped NNReal

namespace SKSharp.Thermal
noncomputable section

private theorem fourth_add_le (x y : ℝ) :
    (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h1 : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  have h2 : (x^2+y^2)^2 ≤ 2*(x^4+y^4) := by nlinarith [sq_nonneg (x^2-y^2)]
  calc
    _ = ((x+y)^2)^2 := by ring
    _ ≤ (2*(x^2+y^2))^2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = 4*(x^2+y^2)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_eq (by ring)

theorem optimalState_fourthMoment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun ω => (optimalStateReal β μ ω t)^4) Paper.canonicalBrownianMeasure ∧
    (∫ ω, (optimalStateReal β μ ω t)^4 ∂Paper.canonicalBrownianMeasure) ≤
      8*(3*β^4+β^8)*t^2 := by
  let P := Paper.canonicalBrownianMeasure
  let X := fun ω => optimalStateReal β μ ω t
  let Z := fun ω => β * Paper.canonicalBrownian t.toNNReal ω
  have hB : MemLp Z 4 P := by
    have h := (hasLaw_scaledBrownian_increment β 0 t.toNNReal zero_le).hasGaussianLaw.memLp
      (p := 4) (by norm_num)
    simpa only [Paper.canonicalBrownian_zero, sub_zero, Z, P] using h
  have hZ4 : Integrable (fun ω => Z ω ^ 4) P := by
    have h := hB.integrable_norm_rpow (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat] at h
    refine h.congr (.of_forall fun ω => ?_)
    change ‖Z ω‖ ^ (4 : ℝ) = Z ω ^ 4
    rw [show (4:ℝ) = (4:ℕ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, ← abs_pow,
      abs_of_nonneg (by positivity)]
  have hZm : (∫ ω, Z ω ^ 4 ∂P) = 3*(β^2*t)^2 := by
    simpa only [Z, P, Paper.canonicalBrownian_zero, sub_zero, NNReal.coe_zero,
      Real.coe_toNNReal _ ht.1] using integral_fourth_scaledBrownian_increment β 0 t.toNNReal zero_le
  have hXm : Measurable X := by
    simp only [X, optimalStateReal_eq_selected β hβ μ]
    exact Paper.measurable_selectedParisiStateReal β 0 hβ μ t ht
  have hX (ω : Paper.BrownianSample) : |X ω| ≤ |Z ω| + β^2*t := by
    unfold X Z
    rw [optimalState_integral_equation β μ ω ht]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← Real.norm_eq_abs]
    have hBound (v : ℝ) :
        ‖β^2 * alpha μ v * M β μ v ω‖ ≤ β^2 := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs (alpha μ v),
        Real.norm_eq_abs (M β μ v ω)]
      have ha : 0 ≤ alpha μ v := Paper.parisiCDF_nonneg μ v
      have ha1 : alpha μ v ≤ 1 := Paper.parisiCDF_le_one μ v
      have hM : |M β μ v ω| ≤ 1 := by
        have h := Paper.norm_parisiGradient_le_one β μ (v, optimalStateReal β μ ω v)
        simpa [M, jetProcess, parisiSpatialJet_one, Real.norm_eq_abs] using h
      rw [abs_of_nonneg ha]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left ha1 (sq_nonneg _)) hM
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hs := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
      (C := β^2) (fun v _ => hBound v)
    simpa only [sub_zero, abs_of_nonneg ht.1] using hs
  have hMaj (ω : Paper.BrownianSample) :
      X ω ^ 4 ≤ 8*(Z ω ^ 4 + (β^2*t)^4) := by
    calc
      _ = |X ω|^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      _ ≤ (|Z ω| + β^2*t)^4 := pow_le_pow_left₀ (abs_nonneg _) (hX ω) 4
      _ ≤ _ := by
        have he : |Z ω|^4 = Z ω ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
        rw [← he]
        exact fourth_add_le _ _
  have hUP : Integrable (fun ω => 8 * (Z ω ^ 4 + (β^2*t)^4)) P :=
    (hZ4.add (integrable_const _)).const_mul 8
  refine ⟨hUP.mono' (hXm.pow_const 4).aestronglyMeasurable (.of_forall fun ω => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (by positivity)]
    exact hMaj ω
  · have ht4 : t^4 ≤ t^2 := pow_le_pow_of_le_one ht.1 ht.2 (by decide)
    calc
      _ ≤ ∫ ω, 8 * (Z ω ^ 4 + (β^2*t)^4) ∂P :=
        integral_mono_of_nonneg (.of_forall fun _ => by positivity) hUP (.of_forall hMaj)
      _ = 8 * (3*(β^2*t)^2 + (β^2*t)^4) := by
        rw [integral_const_mul, integral_add hZ4 (integrable_const _), hZm, integral_const,
          probReal_univ, one_smul]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ht4 (show 0 ≤ β^8 by positivity)]

theorem scalar_hessian_on_box {β L B t x : ℝ} (hβ : β ≠ 0) (hb : β^2 ≤ L)
    (μ : Paper.ParisiMeasure) (ht : t ∈ Icc (0 : ℝ) 1) (hx : |x| ≤ B) :
    Real.exp (-2*(B+L)) ≤ Paper.parisiHessian β μ (t,x) := by
  have h := (parisiPotential_logCosh_bounds β μ t x ht).2
  have hx' : Real.log (Real.cosh x) ≤ |x| := (le_abs_self _).trans (Paper.norm_logcosh_le_abs x)
  have hL : β^2*(1-t) ≤ L :=
    (mul_le_of_le_one_right (sq_nonneg _) (by linarith only [ht.1])).trans hb
  exact (Real.exp_le_exp.mpr (by linarith only [h,hx',hx,hL])).trans
    (Paper.parisiHessian_ge_exp_neg_two β hβ μ t x ht)

private theorem integral_box_lower {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X F H : Ω → ℝ} {B c : ℝ} (hB : 0 < B) (hc : 0 ≤ c)
    (hF : ∀ ω, F ω ∈ Icc 0 1) (hH : ∀ ω, 0 ≤ H ω)
    (hBox : ∀ ω, |X ω| ≤ B → c ≤ H ω)
    (hFi : Integrable F P) (hXi : Integrable (fun ω => X ω ^ 4) P)
    (hFHi : Integrable (fun ω => F ω * H ω) P) :
    c * (∫ ω, F ω ∂P) - c/B^4 * (∫ ω, X ω^4 ∂P) ≤
      ∫ ω, F ω * H ω ∂P := by
  have h0 (ω : Ω) : 0 ≤ c/B^4 * X ω^4 := by positivity
  have hle (ω : Ω) : c*F ω ≤ F ω*H ω + c/B^4*X ω^4 := by
    by_cases h : |X ω| ≤ B
    · exact (mul_le_mul_of_nonneg_right (hBox ω h) (hF ω).1).trans
        (by linarith only [h0 ω, mul_comm (H ω) (F ω)])
    · have hpow : B^4 ≤ X ω^4 := by
        rw [← show |X ω|^4 = X ω^4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
        exact pow_le_pow_left₀ hB.le (lt_of_not_ge h).le 4
      have hh : c ≤ c/B^4*X ω^4 := by
        have hquot : c ≤ (c*X ω^4)/B^4 := (le_div_iff₀ (pow_pos hB 4)).mpr
          (mul_le_mul_of_nonneg_left hpow hc)
        exact hquot.trans_eq (by ring)
      exact ((mul_le_mul_of_nonneg_left (hF ω).2 hc).trans (by simpa only [mul_one] using hh))
        |>.trans (by linarith only [mul_nonneg (hF ω).1 (hH ω)])
  have hi := integral_mono (hFi.const_mul c) (hFHi.add (hXi.const_mul (c/B^4))) hle
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hFHi (hXi.const_mul (c/B^4)), integral_const_mul] at hi
  linarith only [hi]

private theorem boxChoice {Q k : ℝ} (hQ : 0 ≤ Q) (hk : 0 < k) :
    let B := 1+2*Q/k
    0 < B ∧ Q/B^4 ≤ k/2 := by
  intro B
  have hB : 1 ≤ B := le_add_of_nonneg_right (div_nonneg (by positivity) hk.le)
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hpow : B ≤ B^4 := (pow_one B).symm.le.trans
    (pow_le_pow_right₀ hB (by decide : (1:ℕ) ≤ 4))
  refine ⟨hB0, (div_le_iff₀ (pow_pos hB0 4)).mpr ?_⟩
  calc
    _ ≤ (k/2)*B := by
      unfold B
      have he : k/2*(1+2*Q/k) = k/2+Q := by field_simp
      rw [he]
      linarith only [hk]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

theorem scalarLongitudinal_lower {d₀ d₁ : ℝ} (h₀ : 0 < d₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, β^2 ∈ Icc d₀ d₁ → ∀ μ : Paper.ParisiMeasure,
      ∀ t ∈ Icc (0 : ℝ) 1,
        c*t ≤ ∫ ω, (M β μ t ω)^2 * C β μ t ω ∂Paper.canonicalBrownianMeasure := by
  let Q := 8*(3*d₁^2+d₁^4)
  let B := 1+2*Q/(1:ℝ)
  let a := Real.exp (-2*(B+d₁))
  let k := d₀*(a^2/2)
  let B' := 1+2*Q/k
  let a' := Real.exp (-2*(B'+d₁))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have ha : 0 < a := Real.exp_pos _
  have hk : 0 < k := mul_pos h₀ (div_pos (sq_pos_of_pos ha) (by norm_num))
  have ha' : 0 < a' := Real.exp_pos _
  obtain ⟨hB, hBQ⟩ := boxChoice hQ (one_pos : (0 : ℝ) < 1)
  obtain ⟨hB', hBQ'⟩ := boxChoice hQ hk
  refine ⟨a'*k/2, by positivity, ?_⟩
  intro β hβ μ t ht
  let P := Paper.canonicalBrownianMeasure
  have hb : β ≠ 0 := by
    intro he
    have h := hβ.1
    rw [he, zero_pow (by decide : 2 ≠ 0)] at h
    exact (not_le_of_gt h₀) h
  have hMoment {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :=
    optimalState_fourthMoment β hb μ hs
  have hQ' {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      (∫ ω, (optimalStateReal β μ ω s)^4 ∂P) ≤ Q*s^2 := by
    have h4 := pow_le_pow_left₀ (sq_nonneg β) hβ.2 2
    have h8 := pow_le_pow_left₀ (sq_nonneg β) hβ.2 4
    refine (hMoment hs).2.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    unfold Q
    nlinarith only [h4, h8]
  have hBound {s K : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ω : Paper.BrownianSample)
      (hX : |optimalStateReal β μ ω s| ≤ K) :
      Real.exp (-2*(K+d₁)) ≤ C β μ s ω := by
    rw [C_eq_hessian]
    exact scalar_hessian_on_box hb hβ.2 μ hs hX
  have hc0 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ω : Paper.BrownianSample) :
      0 ≤ C β μ s ω := by
    rw [C_eq_hessian]
    exact (Paper.parisiHessian_pos_all β μ s _ hs).le
  have hGammaPrime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : k ≤ GammaPrime β μ s := by
    have hC : Integrable (fun ω => (C β μ s ω)^2) P := integrable_C_sq β hb μ hs
    have hbox (ω : Paper.BrownianSample) (hX : |optimalStateReal β μ ω s| ≤ B) :
        a^2 ≤ (C β μ s ω)^2 := pow_le_pow_left₀ ha.le (hBound hs ω hX) 2
    have hG := integral_box_lower hB (sq_nonneg a) (fun _ => ⟨zero_le_one, le_rfl⟩)
      (fun ω => sq_nonneg (C β μ s ω)) hbox (integrable_const (1:ℝ))
      (hMoment hs).1 (by simpa only [one_mul] using hC)
    simp only [integral_const, probReal_univ, one_smul, mul_one, one_mul] at hG
    have hErr : a^2/B^4 * (∫ ω, (optimalStateReal β μ ω s)^4 ∂P) ≤ a^2/2 := by
      have hsmall : (∫ ω, (optimalStateReal β μ ω s)^4 ∂P) ≤ Q :=
        (hQ' hs).trans (mul_le_of_le_one_right hQ (pow_le_one₀ hs.1 hs.2))
      refine (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans ?_
      have h := mul_le_mul_of_nonneg_left hBQ (sq_nonneg a)
      change _ ≤ _
      convert h using 1 <;> ring
    have hV : a^2/2 ≤ ∫ ω, (C β μ s ω)^2 ∂P := by linarith only [hG,hErr]
    change k ≤ β^2 * (∫ ω, (C β μ s ω)^2 ∂P)
    exact mul_le_mul hβ.1 hV (by positivity) (sq_nonneg _)
  have hΓ : k*t ≤ Gamma β μ t := by
    have he : Gamma β μ t = ∫ s in (0 : ℝ)..t, GammaPrime β μ s := by
      rw [Gamma_integral β hb μ ht, Gamma_initial_zero β hb μ, zero_add]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact (GammaPrime_eq_source β hb μ ⟨hs.1, hs.2.trans ht.2⟩).symm
    rw [he, ← show (∫ _ in (0 : ℝ)..t, k) = k*t by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]]
    apply intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact (continuousOn_GammaPrime β hb μ).mono (Icc_subset_Icc_right ht.2)
    · exact fun s hs => hGammaPrime s ⟨hs.1,hs.2.trans ht.2⟩
  have hM (ω : Paper.BrownianSample) : |M β μ t ω| ≤ 1 := by
    have h := Paper.norm_parisiGradient_le_one β μ (t, optimalStateReal β μ ω t)
    simpa [M, jetProcess, parisiSpatialJet_one, Real.norm_eq_abs] using h
  have hM2 (ω : Paper.BrownianSample) : 0 ≤ (M β μ t ω)^2 ∧ (M β μ t ω)^2 ≤ 1 := by
    refine ⟨sq_nonneg _,?_⟩
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hM ω) 2).trans_eq (one_pow _)
  have hM2i : Integrable (fun ω => (M β μ t ω)^2) P :=
    Integrable.of_bound ((measurable_M β μ t ht).pow_const 2).aestronglyMeasurable 1
      (.of_forall fun ω => (Real.norm_of_nonneg (hM2 ω).1).trans_le (hM2 ω).2)
  have hJoint : Integrable (fun ω => (M β μ t ω)^2 * C β μ t ω) P :=
    hM2i.mul_bdd (measurable_C β hb μ ht).aestronglyMeasurable
      (.of_forall fun ω => norm_C_le_one β μ t ω)
  have hG := integral_box_lower hB' ha'.le hM2 (hc0 ht)
    (fun ω hx => hBound ht ω hx) hM2i (hMoment ht).1 hJoint
  have hErr : a'/B'^4 * (∫ ω, (optimalStateReal β μ ω t)^4 ∂P) ≤ a'*k*t/2 := by
    have ht2 : t^2 ≤ t := pow_le_of_le_one ht.1 ht.2 (by decide)
    calc
      _ ≤ a'/B'^4 * (Q*t^2) := mul_le_mul_of_nonneg_left (hQ' ht) (by positivity)
      _ = a'*(Q/B'^4)*t^2 := by ring
      _ ≤ a'*(k/2)*t := mul_le_mul (mul_le_mul_of_nonneg_left hBQ' ha'.le)
        ht2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hΓ' : a'*(k*t) ≤ a'*(∫ ω, (M β μ t ω)^2 ∂P) :=
    mul_le_mul_of_nonneg_left hΓ ha'.le
  linarith only [hG,hErr,hΓ']

def scalarDiagonalCoefficient (β : ℝ) (μ : Paper.ParisiMeasure) (t a : ℝ) : ℝ :=
  ∫ ω, (C β μ t ω)^2 - a*(M β μ t ω)^2*C β μ t ω ∂Paper.canonicalBrownianMeasure

theorem scalarDiagonalCoefficient_eq (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (a : ℝ) :
    scalarDiagonalCoefficient β μ t a =
      GammaPrime β μ t / β^2 -
        a * (∫ ω, (M β μ t ω)^2*C β μ t ω ∂Paper.canonicalBrownianMeasure) := by
  have hM (ω : Paper.BrownianSample) : |M β μ t ω| ≤ 1 := by
    have h := Paper.norm_parisiGradient_le_one β μ (t, optimalStateReal β μ ω t)
    simpa [M, jetProcess, parisiSpatialJet_one, Real.norm_eq_abs] using h
  have hM2 : Integrable (fun ω => (M β μ t ω)^2) Paper.canonicalBrownianMeasure :=
    Integrable.of_bound ((measurable_M β μ t ht).pow_const 2).aestronglyMeasurable 1
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hM ω) 2).trans_eq (one_pow _))
  have hJoint : Integrable (fun ω => (M β μ t ω)^2*C β μ t ω) Paper.canonicalBrownianMeasure :=
    hM2.mul_bdd (measurable_C β hβ μ ht).aestronglyMeasurable (.of_forall (norm_C_le_one β μ t))
  have he (ω : Paper.BrownianSample) :
      (C β μ t ω)^2 - a*(M β μ t ω)^2*C β μ t ω =
      (C β μ t ω)^2 - a*((M β μ t ω)^2*C β μ t ω) := by ring
  have hΓ : (∫ ω, (C β μ t ω)^2 ∂Paper.canonicalBrownianMeasure) = GammaPrime β μ t / β^2 := by
    change (∫ ω, (C β μ t ω)^2 ∂Paper.canonicalBrownianMeasure) =
      β^2*(∫ ω, (C β μ t ω)^2 ∂Paper.canonicalBrownianMeasure) / β^2
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hβ)]
  unfold scalarDiagonalCoefficient
  simp_rw [he]
  rw [integral_sub (integrable_C_sq β hβ μ ht) (hJoint.const_mul a), integral_const_mul, hΓ]

theorem scalarDiagonal_gap {d₀ d₁ α₀ a₀ t₀ : ℝ} (hd₀ : 0 < d₀)
    (hα₀ : 0 < α₀) (ha₀ : 0 < a₀) (ht₀ : 0 < t₀) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ β : ℝ, β^2 ∈ Icc d₀ d₁ → ∀ μ : Paper.ParisiMeasure,
      ∀ (α a p t : ℝ), 0 ≤ p → t ∈ Icc (0 : ℝ) 1 →
        α₀ ≤ α → a₀*p ≤ a → t₀*p ≤ t →
        α/β^2 * GammaPrime β μ t ≤ 1+δ*p^2 →
        δ*p^2 ≤ 1 - α*scalarDiagonalCoefficient β μ t a := by
  obtain ⟨c,hc,hLower⟩ := scalarLongitudinal_lower (d₁ := d₁) hd₀
  let δ := α₀*a₀*t₀*c/2
  refine ⟨δ, by unfold δ; positivity, ?_⟩
  intro β hβ μ α a p t hp ht hα ha htime hGap
  have hb : β ≠ 0 := by
    intro he
    have h := hβ.1
    rw [he, zero_pow (by decide : 2 ≠ 0)] at h
    exact (not_le_of_gt hd₀) h
  have hGain := hLower β hβ μ t ht
  have hGain' : c*(t₀*p) ≤
      ∫ ω, (M β μ t ω)^2*C β μ t ω ∂Paper.canonicalBrownianMeasure :=
    (mul_le_mul_of_nonneg_left htime hc.le).trans hGain
  have hGain0 : 0 ≤ c*(t₀*p) := by positivity
  have hProduct : 2*δ*p^2 ≤ α*a *
      (∫ ω, (M β μ t ω)^2*C β μ t ω ∂Paper.canonicalBrownianMeasure) := by
    have hA := mul_le_mul hα ha (mul_nonneg ha₀.le hp) (hα₀.le.trans hα)
    have hAa : 0 ≤ α*a :=
      mul_nonneg (hα₀.le.trans hα) ((mul_nonneg ha₀.le hp).trans ha)
    exact (le_of_eq (by unfold δ; ring)).trans (mul_le_mul hA hGain' hGain0 hAa)
  rw [scalarDiagonalCoefficient_eq β hb μ ht a]
  let J := ∫ ω, (M β μ t ω)^2*C β μ t ω ∂Paper.canonicalBrownianMeasure
  change δ*p^2 ≤ 1-α*(GammaPrime β μ t / β^2 - a*J)
  rw [show α*(GammaPrime β μ t / β^2 - a*J) =
      α/β^2*GammaPrime β μ t - α*a*J by ring]
  linarith only [hProduct, hGap]

end
end SKSharp.Thermal
