module
public import SX.Short.Statements.Local

namespace SKSharp.Short.Proofs

open MeasureTheory Filter

private theorem cost_mul_bound {Z : Type} [MeasurableSpace Z] (χ : Measure Z)
    (g M : Z → ℝ) {c B : ℝ} (hc : 0 ≤ c)
    (hg : AEStronglyMeasurable g χ) (hgb : ∀ᵐ z ∂χ, |g z| ≤ c)
    (hM : Integrable M χ) (hB : SKSharp.UpperFlank.listAbs χ M ≤ B) :
    Integrable (fun z => g z * M z) χ ∧
      SKSharp.UpperFlank.listAbs χ (fun z => g z * M z) ≤ c * B := by
  have hdom : Integrable (fun z => c * |M z|) χ := hM.abs.const_mul c
  have hprod : AEStronglyMeasurable (fun z => g z * M z) χ :=
    hg.mul hM.aestronglyMeasurable
  have hbound : ∀ᵐ z ∂χ, ‖g z * M z‖ ≤ c * |M z| := by
    filter_upwards [hgb] with z hz
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have hint : Integrable (fun z => g z * M z) χ := hdom.mono' hprod hbound
  refine ⟨hint, ?_⟩
  have hmono : ∫ z, |g z * M z| ∂χ ≤ ∫ z, c * |M z| ∂χ := by
    refine integral_mono_ae hint.abs hdom ?_
    filter_upwards [hgb] with z hz
    show |g z * M z| ≤ c * |M z|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  rw [integral_const_mul] at hmono
  unfold SKSharp.UpperFlank.listAbs at hB ⊢
  exact hmono.trans (mul_le_mul_of_nonneg_left hB hc)

private theorem left_real (r A T Ac P Pj J K : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hA : 1 ≤ A) (hT0 : 0 ≤ T) (hTA : T ≤ A)
    (hAc : A ≤ Ac) (hP : 0 ≤ P) (hK : 512 * P ≤ K) (hPj : 1 ≤ Pj) (hJ : 0 ≤ J) :
    4 * (A * r ^ 2) * J * (P * (r * T)) ≤ K * (Ac * Pj) * (r ^ 3 * A * J) / 32 ∧
    2 * J * r ^ 5 * (P * (r * T)) ≤ K * (Ac * Pj) * (r ^ 3 * A * J) / 256 := by
  have hAcPj : 0 ≤ Ac * Pj := mul_nonneg (by linarith) (by linarith)
  have hKAc : 0 ≤ K * (Ac * Pj) := mul_nonneg (by linarith) hAcPj
  have hPT : 0 ≤ P * T := mul_nonneg hP hT0
  have hTAc : T ≤ Ac * Pj := by
    nlinarith [mul_nonneg (show (0:ℝ) ≤ Ac by linarith) (show (0:ℝ) ≤ Pj - 1 by linarith)]
  have hKA : 512 * (P * T) ≤ K * (Ac * Pj) := by
    have h1 : 512 * P * (Ac * Pj) ≤ K * (Ac * Pj) := mul_le_mul_of_nonneg_right hK hAcPj
    have h2 : 512 * P * T ≤ 512 * P * (Ac * Pj) :=
      mul_le_mul_of_nonneg_left hTAc (by linarith)
    linarith
  have hX : 0 ≤ r ^ 3 * A * J := mul_nonneg (mul_nonneg (pow_nonneg hr0 3) (by linarith)) hJ
  have hk2 : 4 * (P * T) ≤ K * (Ac * Pj) / 32 := by linarith
  have hk3 : 2 * (P * T) ≤ K * (Ac * Pj) * A / 256 := by
    have h3 : K * (Ac * Pj) ≤ K * (Ac * Pj) * A := le_mul_of_one_le_right hKAc hA
    linarith
  constructor
  · calc 4 * (A * r ^ 2) * J * (P * (r * T)) = (4 * (P * T)) * (r ^ 3 * A * J) := by ring
      _ ≤ (K * (Ac * Pj) / 32) * (r ^ 3 * A * J) := mul_le_mul_of_nonneg_right hk2 hX
      _ = K * (Ac * Pj) * (r ^ 3 * A * J) / 32 := by ring
  · have hr3 : r ^ 3 ≤ 1 := pow_le_one₀ hr0 hr1
    have hr6 : r ^ 3 * r ^ 3 ≤ r ^ 3 := mul_le_of_le_one_right (pow_nonneg hr0 3) hr3
    calc 2 * J * r ^ 5 * (P * (r * T)) = (2 * (P * T) * J) * (r ^ 3 * r ^ 3) := by ring
      _ ≤ (2 * (P * T) * J) * r ^ 3 :=
          mul_le_mul_of_nonneg_left hr6 (mul_nonneg (mul_nonneg (by norm_num) hPT) hJ)
      _ = (2 * (P * T)) * (r ^ 3 * J) := by ring
      _ ≤ (K * (Ac * Pj) * A / 256) * (r ^ 3 * J) :=
          mul_le_mul_of_nonneg_right hk3 (mul_nonneg (pow_nonneg hr0 3) hJ)
      _ = K * (Ac * Pj) * (r ^ 3 * A * J) / 256 := by ring

public theorem ShortLeftPay : SKSharp.ShortLeftPayStatement := by
  unfold SKSharp.ShortLeftPayStatement SKSharp.ShortThen
  intro Z _ s a
  filter_upwards [eventually_ge_atTop (a + 9)] with k hk
  refine Filter.Eventually.of_forall (fun n x hkA u _ f w _ hP => ?_)
  obtain ⟨hLow, hMul⟩ := hP
  have hN : 1 ≤ x.D.N := by rw [f.size]; omega
  have hh : 0 < x.r := SKSharp.radius_pos (by omega)
  have hr0 : 0 ≤ x.r := hh.le
  have hr1 : x.r ≤ 1 := by
    show ((x.D.N : ℕ) : ℝ) ^ (-(1/5:ℝ)) ≤ 1
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by norm_num)
  have hinv : ((x.D.N : ℕ) : ℝ)⁻¹ = x.r ^ 5 := (SKSharp.radius_five x.D.N).symm
  have hk9 : (9:ℝ) ≤ k := by exact_mod_cast (show 9 ≤ k by omega)
  have hA1 : 1 ≤ x.A := by linarith
  have hρA : x.D.ρ = x.A * x.r ^ 2 := by
    have hne : x.r ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
    have h1 : x.A * x.r ^ 2 = x.D.ρ := div_mul_cancel₀ _ hne
    exact h1.symm
  have hρ0 : 0 ≤ x.D.ρ := by
    rw [hρA]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hW : x.W = x.r * x.A ^ (89/100:ℝ) := rfl
  have hT0 : 0 ≤ x.A ^ (89/100:ℝ) := Real.rpow_nonneg (by linarith) _
  have hTA : x.A ^ (89/100:ℝ) ≤ x.A := by
    have h := Real.rpow_le_rpow_of_exponent_le hA1 (show (89/100:ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at h
  have hAc : x.A ≤ x.A ^ 2000 := le_self_pow₀ hA1 (by norm_num)
  have hPj : 1 ≤ SKSharp.UpperFlank.shortPolynomial u.j := by
    unfold SKSharp.UpperFlank.shortPolynomial
    have := (Nat.cast_nonneg u.j : (0:ℝ) ≤ u.j)
    exact one_le_pow₀ (by linarith)
  have hq : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hexp : a * (w.length + 1) ^ 2 + 9 ≤ k * (w.length + 1) ^ 2 := by
    have hk' : a + 9 ≤ k := hk
    nlinarith
  have hP0 : (0:ℝ) ≤ (2:ℝ) ^ (a * (w.length + 1) ^ 2) := by positivity
  have hK : 512 * (2:ℝ) ^ (a * (w.length + 1) ^ 2) ≤ (2:ℝ) ^ (k * (w.length + 1) ^ 2) := by
    have h1 : (2:ℝ) ^ (a * (w.length + 1) ^ 2 + 9) ≤ (2:ℝ) ^ (k * (w.length + 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) hexp
    rw [pow_add] at h1
    norm_num at h1
    linarith
  have hJ : 0 ≤ (SKSharp.UpperFlank.shortDyadic u.j) ^ 2 := sq_nonneg _
  have hkey1 := (left_real x.r (x.A) (x.A ^ (89/100:ℝ)) (x.A ^ 2000)
    ((2:ℝ) ^ (a * (w.length + 1) ^ 2)) (SKSharp.UpperFlank.shortPolynomial u.j)
    ((SKSharp.UpperFlank.shortDyadic u.j) ^ 2) ((2:ℝ) ^ (k * (w.length + 1) ^ 2))
    hr0 hr1 hA1 hT0 hTA hAc hP0 hK hPj hJ).1
  have hkey2 := (left_real x.r (x.A) (x.A ^ (89/100:ℝ)) (x.A ^ 2000)
    ((2:ℝ) ^ (a * (w.length + 1) ^ 2)) (SKSharp.UpperFlank.shortPolynomial u.j)
    ((SKSharp.UpperFlank.shortDyadic u.j) ^ 2) ((2:ℝ) ^ (k * (w.length + 1) ^ 2))
    hr0 hr1 hA1 hT0 hTA hAc hP0 hK hPj hJ).2
  have hLeft : ∀ b, u.Cost (u.left f w b) (u.unscaled k w.length) := by
    intro b
    obtain ⟨⟨hMint, hMlist⟩, -⟩ := hLow b
    obtain ⟨g1, -, g3⟩ := hMul b
    have hgb := g3.mono (fun z hz => hz.1)
    have hc1 : 0 ≤ 4 * x.D.ρ * (SKSharp.UpperFlank.shortDyadic u.j) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hρ0) (sq_nonneg _)
    obtain ⟨hI, hL⟩ := cost_mul_bound u.χ _ (u.moment f w b) hc1 g1 hgb hMint hMlist
    refine ⟨hI, le_trans hL ?_⟩
    unfold SKSharp.ShortRun.unscaled SKSharp.ShortRun.Dm SKSharp.ShortRun.E
      SKSharp.UpperFlank.shortEnvelope SKSharp.Sides.price
    rw [hρA, hW]
    linarith [hkey1]
  have hFix : ∀ b, u.Cost (u.correction f w b) (u.unscaled k w.length / 8) := by
    intro b
    obtain ⟨⟨hMint, hMlist⟩, -⟩ := hLow b
    obtain ⟨g1, g2, g3⟩ := hMul b
    have hgb := g3.mono (fun z hz => hz.2.1)
    have hc2 : 0 ≤ 2 * (SKSharp.UpperFlank.shortDyadic u.j) ^ 2 / ((x.D.N : ℕ) : ℝ) :=
      div_nonneg (by positivity) (Nat.cast_nonneg _)
    have hdiv : 2 * (SKSharp.UpperFlank.shortDyadic u.j) ^ 2 / ((x.D.N : ℕ) : ℝ)
        = 2 * (SKSharp.UpperFlank.shortDyadic u.j) ^ 2 * x.r ^ 5 := by
      rw [← hinv]; ring
    obtain ⟨hI, hL⟩ := cost_mul_bound u.χ _ (u.moment f w b) hc2 (g1.sub g2) hgb hMint hMlist
    refine ⟨hI, le_trans hL ?_⟩
    rw [hdiv]
    unfold SKSharp.ShortRun.unscaled SKSharp.ShortRun.Dm SKSharp.ShortRun.E
      SKSharp.UpperFlank.shortEnvelope SKSharp.Sides.price
    rw [hW]
    linarith [hkey2]
  show (∀ b, u.Cost (u.left f w b) (u.unscaled k w.length)) ∧
    (∀ b, u.Cost (u.correction f w b) (u.unscaled k w.length / 8))
  exact ⟨hLeft, hFix⟩

end SKSharp.Short.Proofs
