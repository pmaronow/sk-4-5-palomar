module
public import SX.Short.Statements.MovingPrices

namespace SKSharp.Short.Proofs

open MeasureTheory

private theorem listAbs_split {T : Type*} [MeasurableSpace T] {χ : Measure T}
    (d j a : T → ℝ) (hd : Integrable d χ) (ha : Integrable a χ) (K B : ℝ)
    (h1 : SKSharp.Moving.Majorant χ (fun z => |d z - j z|) K)
    (h2 : SKSharp.Moving.Majorant χ (fun z => |j z - a z|) K)
    (hA : SKSharp.UpperFlank.listAbs χ a ≤ B) :
    SKSharp.UpperFlank.listAbs χ d ≤ 2 * K + B := by
  obtain ⟨g1, hg1, I1, ae1⟩ := h1
  obtain ⟨g2, hg2, I2, ae2⟩ := h2
  have hpt : ∀ᵐ z ∂χ, |d z| ≤ (g1 z + g2 z) + |a z| := by
    filter_upwards [ae1, ae2] with z hz1 hz2
    have h1z : |d z - j z| ≤ g1 z := hz1.2
    have h2z : |j z - a z| ≤ g2 z := hz2.2
    have ht : |d z| ≤ |d z - j z| + |j z - a z| + |a z| := by
      have he : d z = (d z - j z) + (j z - a z) + a z := by ring
      calc
        |d z| = |(d z - j z) + (j z - a z) + a z| := by rw [← he]
        _ ≤ |(d z - j z) + (j z - a z)| + |a z| := abs_add_le _ _
        _ ≤ |d z - j z| + |j z - a z| + |a z| := by
          linarith [abs_add_le (d z - j z) (j z - a z)]
    linarith
  have hint : Integrable (fun z => (g1 z + g2 z) + |a z|) χ := (hg1.add hg2).add ha.abs
  have hmono : ∫ z, |d z| ∂χ ≤ ∫ z, ((g1 z + g2 z) + |a z|) ∂χ :=
    integral_mono_ae hd.abs hint hpt
  have hsum : ∫ z, ((g1 z + g2 z) + |a z|) ∂χ
      = (∫ z, g1 z ∂χ) + (∫ z, g2 z ∂χ) + ∫ z, |a z| ∂χ := by
    calc
      ∫ z, ((g1 z + g2 z) + |a z|) ∂χ
          = (∫ z, g1 z + g2 z ∂χ) + ∫ z, |a z| ∂χ := by
              exact integral_add (hg1.add hg2) ha.abs
      _ = ((∫ z, g1 z ∂χ) + ∫ z, g2 z ∂χ) + ∫ z, |a z| ∂χ := by
            rw [integral_add hg1 hg2]
  have hA' : ∫ z, |a z| ∂χ ≤ B := hA
  unfold SKSharp.UpperFlank.listAbs
  linarith

private theorem scaled_le {s : SKSharp.ShortScope} {n : ℕ} {x : SKSharp.ShortCase s n}
    {Z : Type} [MeasurableSpace Z] (u : SKSharp.ShortRun x Z) (m : ℕ)
    {j k : ℕ} (hjk : j ≤ k) : u.scaled j m ≤ u.scaled k m := by
  have hr : 0 ≤ x.r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hA : 0 ≤ x.A := zero_le_one.trans x.one
  have hH : 0 ≤ x.H := mul_nonneg hr (Real.rpow_nonneg hA _)
  have hW : 0 ≤ x.W := mul_nonneg hr (Real.rpow_nonneg hA _)
  have hP : ∀ i : ℕ, 0 ≤ SKSharp.UpperFlank.shortPolynomial i := by
    intro i
    unfold SKSharp.UpperFlank.shortPolynomial
    positivity
  have hΘ : 0 ≤ u.Θ := by
    unfold SKSharp.ShortRun.Θ
    split_ifs
    · exact hH
    · exact zero_le_one
  have hS : 0 ≤ u.S := by
    unfold SKSharp.ShortRun.S
    split_ifs <;> first | exact mul_nonneg hH hW | exact hH | exact hW
  unfold SKSharp.ShortRun.scaled SKSharp.ShortRun.Dm
  split_ifs with hm
  · have hc : 0 ≤ SKSharp.UpperFlank.shortPolynomial u.j * u.Θ * x.r ^ 3 * x.A ^ (-(1/50:ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (hP u.j) hΘ) (pow_nonneg hr 3))
        (Real.rpow_nonneg hA _)
    have hk' : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
    have hkey : (j : ℝ) * SKSharp.UpperFlank.shortPolynomial u.j * u.Θ * x.r ^ 3 *
        x.A ^ (-(1/50:ℝ)) ≤ (k : ℝ) * SKSharp.UpperFlank.shortPolynomial u.j * u.Θ *
        x.r ^ 3 * x.A ^ (-(1/50:ℝ)) := by
      have := mul_le_mul_of_nonneg_right hk' hc
      linarith
    exact div_le_div_of_nonneg_right hkey hS
  · have hE : 0 ≤ SKSharp.UpperFlank.shortEnvelope x.A u.j := by
      unfold SKSharp.UpperFlank.shortEnvelope
      exact mul_nonneg (pow_nonneg hA _) (hP u.j)
    have hpow : (2 : ℝ) ^ (j * (m + 1)^2) ≤ (2 : ℝ) ^ (k * (m + 1)^2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hjk le_rfl)
    have h3 := mul_le_mul_of_nonneg_right hpow hE
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3 (sq_nonneg _)) (by norm_num)

public theorem MovingFraction : SKSharp.MovingFractionStatement := by
  unfold SKSharp.MovingFractionStatement SKSharp.MotionStep
  intro Z _ s j
  refine Filter.eventually_atTop.2 ⟨j, fun k hk =>
    Filter.Eventually.of_forall fun n x _ u _ f w _ hF => ?_⟩
  obtain ⟨⟨hreg, hsm⟩, hrep, hpaid⟩ := hF
  obtain ⟨-, hdiff, -⟩ := hreg
  intro θ
  obtain ⟨ha, hA⟩ := hpaid θ
  have hsplit := listAbs_split _ _ _ (hdiff θ) ha _ _ (hsm θ) (hrep θ) hA
  have hscale := scaled_le u w.length hk
  unfold SKSharp.ShortRun.Cost
  exact ⟨hdiff θ, by linarith⟩

end SKSharp.Short.Proofs
