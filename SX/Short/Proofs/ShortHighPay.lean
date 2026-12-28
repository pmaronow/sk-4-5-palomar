module
public import SX.Short.Statements.Higher

namespace SKSharp.Short.Proofs

open MeasureTheory

private theorem lab_add {T : Type} [MeasurableSpace T] (χ : Measure T) (F G : T → ℝ)
    (hF : Integrable F χ) (hG : Integrable G χ) :
    SKSharp.UpperFlank.listAbs χ (fun z => F z + G z) ≤
      SKSharp.UpperFlank.listAbs χ F + SKSharp.UpperFlank.listAbs χ G := by
  unfold SKSharp.UpperFlank.listAbs
  rw [← integral_add hF.abs hG.abs]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (hF.abs.add hG.abs) (Filter.Eventually.of_forall fun z => abs_add_le _ _)

private theorem cost_add {T : Type} [MeasurableSpace T] {χ : Measure T} {F G : T → ℝ}
    {B C : ℝ}
    (hF : Integrable F χ ∧ SKSharp.UpperFlank.listAbs χ F ≤ B)
    (hG : Integrable G χ ∧ SKSharp.UpperFlank.listAbs χ G ≤ C) :
    Integrable (fun z => F z + G z) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => F z + G z) ≤ B + C :=
  ⟨hF.1.add hG.1, (lab_add χ F G hF.1 hG.1).trans (add_le_add hF.2 hG.2)⟩

private theorem cost_zero {T : Type} [MeasurableSpace T] {χ : Measure T} {B : ℝ}
    (hB : 0 ≤ B) :
    Integrable (fun _ : T => (0:ℝ)) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun _ : T => (0:ℝ)) ≤ B := by
  refine ⟨integrable_zero _ _ _, ?_⟩
  unfold SKSharp.UpperFlank.listAbs
  simpa using hB

private theorem clock_eq (N : ℕ) (hN : 0 < N) (β ρ : ℝ) :
    SKUpper.clockMass N β ρ =
      β ^ 2 * (ρ / SKUpper.hardStart N) / SKSharp.radius N ^ 3 := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have htpos : 0 < (N:ℝ) ^ (-(1/5:ℝ)) := Real.rpow_pos_of_pos hN' _
  have ht5 : ((N:ℝ) ^ (-(1/5:ℝ))) ^ 5 = (N:ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN'.le]
    norm_num [Real.rpow_neg_one]
  have hr : SKSharp.radius N = (N:ℝ) ^ (-(1/5:ℝ)) := rfl
  have hh : SKUpper.hardStart N = ((N:ℝ) ^ (-(1/5:ℝ))) ^ 2 := rfl
  rw [hr, hh]
  unfold SKUpper.clockMass SKUpper.fieldSpeed
  set t := (N:ℝ) ^ (-(1/5:ℝ)) with ht
  have htne : t ≠ 0 := htpos.ne'
  have e : β ^ 2 * (ρ / t ^ 2) / t ^ 3 = β ^ 2 * ρ / t ^ 5 := by
    field_simp
  rw [e, ht5, div_inv_eq_mul]
  ring

private theorem real_bound (G H Y Y' β R : ℝ) (hG : 0 ≤ G) (hH : 256 * G ≤ H)
    (hY0 : 0 ≤ Y) (hYY : Y' ≤ Y) (hY'0 : 0 ≤ Y') (hβ : 1 ≤ β ^ 2)
    (hR : R = G * Y' / β ^ 2) :
    R + R + (R + R) + (G * Y / 32 / 8 + G * Y / 32 / 8) ≤ H * Y / 32 := by
  have h1 : R ≤ G * Y' := by
    rw [hR]
    exact div_le_self (mul_nonneg hG hY'0) hβ
  have h2 : G * Y' ≤ G * Y := mul_le_mul_of_nonneg_left hYY hG
  have h3 : 256 * G * Y ≤ H * Y := mul_le_mul_of_nonneg_right hH hY0
  have h4 : 0 ≤ G * Y := mul_nonneg hG hY0
  linarith

private theorem exp_bound (a k s : ℕ) (hs : 1 ≤ s) (hk : a + 8 ≤ k) :
    256 * (2:ℝ) ^ (a * s) ≤ (2:ℝ) ^ (k * s) := by
  have h1 : (a + 8) * s ≤ k * s := Nat.mul_le_mul_right s hk
  have h2 : a * s + 8 ≤ k * s := by nlinarith
  calc 256 * (2:ℝ) ^ (a * s) = (2:ℝ) ^ (a * s) * 2 ^ 8 := by ring
    _ = (2:ℝ) ^ (a * s + 8) := by rw [pow_add]
    _ ≤ (2:ℝ) ^ (k * s) := pow_le_pow_right₀ (by norm_num) h2

public theorem ShortHighPay : SKSharp.ShortHighPayStatement := by
  intro Z _ s a
  refine Filter.eventually_atTop.2 ⟨a + 8, fun k hk => ?_⟩
  refine Filter.Eventually.of_forall fun n => ?_
  intro x hkA u _ f w _ hP
  obtain ⟨⟨hHigh, hFresh⟩, ⟨hFix, hRest⟩⟩ := hP
  have hHigh' : u.Prescribed f w a := hHigh
  have hFresh' : ∀ a' ∈ Finset.Icc 3 4,
      u.Cost (fun z => u.fresh f w true z a' - u.fresh f w false z a') (u.rate w a 10) :=
    hFresh
  have hFix' : ∀ b, u.Cost (u.correction f w b) (u.unscaled a w.length / 8) := hFix
  have hRest' : ∀ b, u.Cost (u.rest f w b) (u.unscaled a w.length / 8) := hRest

  have hk8 : (8:ℝ) ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
  have hA1 : (1:ℝ) ≤ x.A := by linarith
  have hA0 : 0 ≤ x.A := by linarith
  have hβeq : x.D.β = s.β := x.time.2.1
  have hβ : (1:ℝ) ≤ x.D.β := by linarith [s.beta]
  have hβpos : 0 < x.D.β := by linarith
  have hβne : x.D.β ≠ 0 := hβpos.ne'
  have hr0 : 0 ≤ x.r := (SKSharp.radius_pos x.D.positiveSize).le
  have hrne : x.r ≠ 0 := (SKSharp.radius_pos x.D.positiveSize).ne'
  have hAne : x.A ≠ 0 := by linarith
  have hT1 : (1:ℝ) ≤ (2:ℝ) ^ u.j := one_le_pow₀ (by norm_num)
  have hP0 : (0:ℝ) ≤ (u.j:ℝ) + 1 := by positivity
  have hP1 : (1:ℝ) ≤ (u.j:ℝ) + 1 := by
    have : (0:ℝ) ≤ u.j := Nat.cast_nonneg u.j
    linarith
  have hs : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hMeq : x.M = x.D.β ^ 2 * x.A / x.r ^ 3 :=
    clock_eq x.D.N x.D.positiveSize x.D.β x.D.ρ

  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (2:ℝ) ^ (a * (w.length + 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = (2:ℝ) ^ (k * (w.length + 1) ^ 2) := ⟨_, rfl⟩
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ,
      Y = x.A ^ 2000 * ((u.j:ℝ) + 1) ^ 200 * (x.r ^ 3 * x.A * ((2:ℝ) ^ u.j) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨Y', hY'def⟩ : ∃ Y' : ℝ, Y' = x.A ^ 9 * ((u.j:ℝ) + 1) ^ 120 * x.r ^ 3 :=
    ⟨_, rfl⟩
  have hGnn : 0 ≤ G := by rw [hG]; positivity
  have hHG : 256 * G ≤ H := by
    rw [hG, hH]; exact exp_bound a k _ hs hk
  have hY0 : 0 ≤ Y := by
    rw [hYdef]
    exact mul_nonneg (mul_nonneg (pow_nonneg hA0 _) (pow_nonneg hP0 _))
      (mul_nonneg (mul_nonneg (pow_nonneg hr0 _) hA0) (sq_nonneg _))
  have hY'0 : 0 ≤ Y' := by
    rw [hY'def]
    exact mul_nonneg (mul_nonneg (pow_nonneg hA0 _) (pow_nonneg hP0 _)) (pow_nonneg hr0 _)
  have hYY : Y' ≤ Y := by
    rw [hY'def, hYdef]
    have e1 : x.A ^ 9 ≤ x.A ^ 2000 := pow_le_pow_right₀ hA1 (by norm_num)
    have e2 : ((u.j:ℝ) + 1) ^ 120 ≤ ((u.j:ℝ) + 1) ^ 200 :=
      pow_le_pow_right₀ hP1 (by norm_num)
    have hAT : 1 ≤ x.A * ((2:ℝ) ^ u.j) ^ 2 :=
      one_le_mul_of_one_le_of_one_le hA1 (one_le_pow₀ hT1)
    have e3 : x.r ^ 3 ≤ x.r ^ 3 * (x.A * ((2:ℝ) ^ u.j) ^ 2) :=
      le_mul_of_one_le_right (pow_nonneg hr0 3) hAT
    have e4 : x.A ^ 9 * ((u.j:ℝ) + 1) ^ 120 ≤ x.A ^ 2000 * ((u.j:ℝ) + 1) ^ 200 :=
      mul_le_mul e1 e2 (pow_nonneg hP0 _) (pow_nonneg hA0 _)
    calc x.A ^ 9 * ((u.j:ℝ) + 1) ^ 120 * x.r ^ 3
        ≤ (x.A ^ 2000 * ((u.j:ℝ) + 1) ^ 200) * (x.r ^ 3 * (x.A * ((2:ℝ) ^ u.j) ^ 2)) :=
          mul_le_mul e4 e3 (pow_nonneg hr0 3)
            (mul_nonneg (pow_nonneg hA0 _) (pow_nonneg hP0 _))
      _ = x.A ^ 2000 * ((u.j:ℝ) + 1) ^ 200 * (x.r ^ 3 * x.A * ((2:ℝ) ^ u.j) ^ 2) := by ring
  have hβ2 : 1 ≤ x.D.β ^ 2 := one_le_pow₀ hβ

  have hRate : u.rate w a 10 = G * Y' / x.D.β ^ 2 := by
    unfold ShortRun.rate
    rw [hG, hY'def, hMeq]
    field_simp
  have hUa : u.unscaled a w.length = G * Y / 32 := by
    unfold ShortRun.unscaled ShortRun.Dm ShortRun.E
    unfold SKSharp.UpperFlank.shortEnvelope SKSharp.UpperFlank.shortPolynomial
      SKSharp.UpperFlank.shortDyadic
    rw [hG, hYdef]
    ring
  have hVk : u.unscaled k w.length = H * Y / 32 := by
    unfold ShortRun.unscaled ShortRun.Dm ShortRun.E
    unfold SKSharp.UpperFlank.shortEnvelope SKSharp.UpperFlank.shortPolynomial
      SKSharp.UpperFlank.shortDyadic
    rw [hH, hYdef]
    ring
  have hRnn : 0 ≤ u.rate w a 10 := by
    rw [hRate]
    exact div_nonneg (mul_nonneg hGnn hY'0) (sq_nonneg _)
  have hbound := real_bound G H Y Y' x.D.β (u.rate w a 10) hGnn hHG hY0 hYY hY'0 hβ2 hRate

  intro b
  have hpt : ∀ z, u.cubic f w b z =
      ((u.high f w 3 b z + u.high f w 4 b z) +
        ((u.fresh f w b z 3 - u.fresh f w false z 3) +
          (u.fresh f w b z 4 - u.fresh f w false z 4))) +
        (u.rest f w b z + u.correction f w b z) := by
    intro z
    have h43 : (4:ℕ) ≠ 3 := by norm_num
    simp only [ShortRun.cubic, ShortRun.high, ShortRun.refTerm, h43, ↓reduceIte]
    ring
  have hfun : u.cubic f w b = fun z =>
      ((u.high f w 3 b z + u.high f w 4 b z) +
        ((u.fresh f w b z 3 - u.fresh f w false z 3) +
          (u.fresh f w b z 4 - u.fresh f w false z 4))) +
        (u.rest f w b z + u.correction f w b z) :=
    funext hpt
  have hH3 : u.Cost (u.high f w 3 b) (u.rate w a 10) := hHigh' 3 (by simp) b
  have hH4 : u.Cost (u.high f w 4 b) (u.rate w a 10) := hHigh' 4 (by simp) b
  have hD : ∀ a' ∈ Finset.Icc 3 4,
      u.Cost (fun z => u.fresh f w b z a' - u.fresh f w false z a') (u.rate w a 10) := by
    intro a' ha
    cases b with
    | true => exact hFresh' a' ha
    | false =>
      have hz : (fun z => u.fresh f w false z a' - u.fresh f w false z a') =
          fun _ => (0:ℝ) := funext fun z => sub_self _
      rw [hz]
      exact cost_zero hRnn
  have hFix'' : u.Cost (u.correction f w b) (G * Y / 32 / 8) := by
    rw [← hUa]; exact hFix' b
  have hRest'' : u.Cost (u.rest f w b) (G * Y / 32 / 8) := by
    rw [← hUa]; exact hRest' b
  have c1 := cost_add hH3 hH4
  have c2 := cost_add (hD 3 (by simp)) (hD 4 (by simp))
  have c3 := cost_add c1 c2
  have c4 := cost_add hRest'' hFix''
  have c5 := cost_add c3 c4
  rw [hfun, hVk]
  unfold ShortRun.Cost
  exact ⟨c5.1, c5.2.trans hbound⟩

end SKSharp.Short.Proofs
