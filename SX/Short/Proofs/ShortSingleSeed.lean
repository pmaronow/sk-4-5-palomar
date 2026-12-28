module
public import SX.Short.Statements.Rows

namespace SKSharp.Short.Proofs

open MeasureTheory Filter

private theorem envelope_nonneg {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ SKSharp.UpperFlank.shortEnvelope A j := by
  unfold SKSharp.UpperFlank.shortEnvelope SKSharp.UpperFlank.shortPolynomial
  exact mul_nonneg (pow_nonneg hA _) (pow_nonneg (by positivity) _)

private theorem rankWidth_nonneg {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) :
    0 ≤ SKSharp.rankWidth r A := by
  unfold SKSharp.rankWidth
  exact mul_nonneg hr (Real.rpow_nonneg hA _)

private theorem width_nonneg {r A : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) :
    0 ≤ SKSharp.UpperFlank.width r A := by
  unfold SKSharp.UpperFlank.width
  exact mul_nonneg hr (Real.rpow_nonneg hA _)

private theorem rankWidth_le_width {r A : ℝ} (hr : 0 ≤ r) (hA : 1 ≤ A) :
    SKSharp.rankWidth r A ≤ SKSharp.UpperFlank.width r A := by
  unfold SKSharp.rankWidth SKSharp.UpperFlank.width
  refine mul_le_mul_of_nonneg_left ?_ hr
  exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)

private theorem first_price_aux {S K K4 : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hRHS : K4 = 4*K) : S*(K/S + K/S) ≤ K4 := by
  rcases eq_or_lt_of_le hS with h0 | hpos
  · rw [← h0, zero_mul]
    linarith
  · have hne : S ≠ 0 := hpos.ne'
    have key : S*(K/S) = K := by field_simp
    have h2 : S*(K/S + K/S) = 2*K := by
      rw [mul_add, key]
      ring
    linarith

public theorem ShortSingleSeed : SKSharp.ShortSingleSeedStatement := by
  intro s n x Z _ u _ f k hc
  unfold SKSharp.ShortComplete at hc
  obtain ⟨hEq, hTer, hPr⟩ := hc
  obtain ⟨hEq1, hEq2⟩ := hEq
  obtain ⟨hTer1, hTer2⟩ := hTer
  unfold SKSharp.ShortRun.Seed SKSharp.ShortSeedPrice
  dsimp only

  have hr0 : 0 ≤ x.r := (SKSharp.radius_pos x.D.positiveSize).le
  have hA1 : 1 ≤ x.A := x.one
  have hA0 : 0 ≤ x.A := zero_le_one.trans hA1
  have hH0 : 0 ≤ SKSharp.rankWidth x.r x.A := rankWidth_nonneg hr0 hA0
  have hW0 : 0 ≤ SKSharp.UpperFlank.width x.r x.A := width_nonneg hr0 hA0
  have hHW : SKSharp.rankWidth x.r x.A ≤ SKSharp.UpperFlank.width x.r x.A :=
    rankWidth_le_width hr0 hA1
  have hρ : 0 < x.D.ρ := f.ht.1
  have hblend : |SKSharp.blend x.D| ≤ 2 := by
    obtain ⟨h1, h2⟩ := SKSharp.blendRange x.D hρ
    rw [abs_le]
    constructor <;> linarith
  have hΘ0 : 0 ≤ u.Θ := by
    unfold SKSharp.ShortRun.Θ
    split_ifs <;> linarith
  have hS0 : 0 ≤ u.S := by
    unfold SKSharp.ShortRun.S
    split_ifs
    · exact mul_nonneg hH0 hW0
    · exact hH0
    · exact hW0
  have hSW : u.S ≤ u.Θ * SKSharp.UpperFlank.width x.r x.A := by
    unfold SKSharp.ShortRun.S SKSharp.ShortRun.Θ
    split_ifs
    · exact le_rfl
    · linarith
    · linarith
  have hE0 : 0 ≤ u.E := by
    unfold SKSharp.ShortRun.E
    exact mul_nonneg (mul_nonneg (pow_nonneg hr0 3) hA0) (sq_nonneg _)
  have hEcap : u.E ≤ 3*x.r^3*x.A*(SKSharp.UpperFlank.shortDyadic u.j)^2 := by
    have h := mul_nonneg (mul_nonneg (pow_nonneg hr0 3) hA0)
      (sq_nonneg (SKSharp.UpperFlank.shortDyadic u.j))
    unfold SKSharp.ShortRun.E
    nlinarith [h]

  have hsc0 : u.scaled k 0 = (k:ℝ)*SKSharp.UpperFlank.shortPolynomial u.j*u.Θ*x.r^3*
      x.A^(-(1/50:ℝ))/u.S := by
    simp [SKSharp.ShortRun.scaled]
  have hsc1 : ∀ m, m ≠ 0 → u.scaled k m =
      (2:ℝ)^(k*(m+1)^2)*SKSharp.UpperFlank.shortEnvelope x.A u.j*x.r^2/4 := by
    intro m hm
    simp [SKSharp.ShortRun.scaled, SKSharp.ShortRun.Dm, hm]
  have hK : 0 ≤ (k:ℝ)*SKSharp.UpperFlank.shortPolynomial u.j*u.Θ*x.r^3*x.A^(-(1/50:ℝ)) := by
    have hP : 0 ≤ SKSharp.UpperFlank.shortPolynomial u.j := by
      unfold SKSharp.UpperFlank.shortPolynomial
      positivity
    have ha : 0 ≤ x.A^(-(1/50:ℝ)) := Real.rpow_nonneg hA0 _
    have hr3 : 0 ≤ x.r^3 := pow_nonneg hr0 3
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hk hP) hΘ0) hr3) ha
  have hFirst : u.S * (u.scaled k 0 + u.scaled k 0) ≤
      4*(k:ℝ)*SKSharp.UpperFlank.shortPolynomial u.j*u.Θ*x.r^3*x.A^(-(1/50:ℝ)) := by
    rw [hsc0]
    exact first_price_aux hS0 hK (by ring)
  have hLater : ∀ m, 1 ≤ m → m ≤ x.d → u.scaled k m + u.scaled k m ≤
      (2:ℝ)^(k*(m+1)^2)*SKSharp.UpperFlank.shortEnvelope x.A u.j*x.r^2 := by
    intro m h1 _
    rw [hsc1 m (by omega)]
    have hX : 0 ≤ (2:ℝ)^(k*(m+1)^2)*SKSharp.UpperFlank.shortEnvelope x.A u.j*x.r^2 :=
      mul_nonneg (mul_nonneg (by positivity) (envelope_nonneg hA0 _)) (sq_nonneg _)
    linarith
  have hErr : ∀ m ≤ x.d, 2*u.unscaled k m + u.unscaled k m + 2*u.unscaled k m +
      2*u.unscaled k m + 2*u.unscaled k m ≤
      (2:ℝ)^(k*(m+1)^2)*SKSharp.UpperFlank.shortEnvelope x.A u.j*u.E := by
    intro m _
    have hP : 0 ≤ (2:ℝ)^(k*(m+1)^2)*SKSharp.UpperFlank.shortEnvelope x.A u.j :=
      mul_nonneg (by positivity) (envelope_nonneg hA0 _)
    have hPE := mul_nonneg hP hE0
    have hu : u.unscaled k m =
        (2:ℝ)^(k*(m+1)^2)*SKSharp.UpperFlank.shortEnvelope x.A u.j*u.E/32 := rfl
    rw [hu]
    linarith
  have hInt : ∀ w : SKSharp.History.Word, w.length ≤ x.d+1 →
      MeasureTheory.Integrable (u.value f w) u.χ := fun w hw => hTer1 w hw
  have hPrice : ∀ w : SKSharp.History.Word, w.length ≤ x.d → SKSharp.ShortRun.Priced u f k w :=
    fun w hw => hPr w hw
  refine ⟨u.row f k, u.E, fun m => u.scaled k m, fun m => u.scaled k m,
    fun m => u.unscaled k m, fun m => u.unscaled k m, fun m => u.unscaled k m,
    fun m => u.unscaled k m, fun m => u.unscaled k m,
    rfl, hΘ0, hS0, hSW, hE0, hblend, hEq1, hEq2, hEcap, hInt, hPrice, hFirst,
    hLater, hErr, fun w hw => (hTer2 w hw).trans (half_le_self (by positivity))⟩

end SKSharp.Short.Proofs
