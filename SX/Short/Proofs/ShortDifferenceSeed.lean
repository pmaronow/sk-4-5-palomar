module
public import SX.Short.Statements.Rows

namespace SKSharp.Short.Proofs

open MeasureTheory Filter
open SKSharp SKSharp.UpperFlank SKSharp.History

noncomputable section

variable {T : Type} [MeasurableSpace T]

private def diffRow (R S : ShortResponseValues T) : ShortResponseValues T where
  value w z := R.value w z - S.value w z
  linear w b z := R.linear w b z - S.linear w b z
  zeroCurrent w b z := R.zeroCurrent w b z - S.zeroCurrent w b z
  oneCurrent w b z := R.oneCurrent w b z - S.oneCurrent w b z
  twoCurrent w b z := R.twoCurrent w b z - S.twoCurrent w b z
  cubic w b z := R.cubic w b z - S.cubic w b z
  stationarityLeft w b z := R.stationarityLeft w b z - S.stationarityLeft w b z
  movingLinear w z := R.movingLinear w z - S.movingLinear w z
  zeroScaled w z := R.zeroScaled w z - S.zeroScaled w z
  zeroUnscaled w z := R.zeroUnscaled w z - S.zeroUnscaled w z
  oneError w b z := R.oneError w b z - S.oneError w b z

private theorem diff_equation {χ : Measure T} {R S : ShortResponseValues T}
    {δ : ℕ → T → ℝ} {κ W : ℝ} {d : ℕ}
    (eR : ShortResponseEquation χ R δ κ W d) (eS : ShortResponseEquation χ S δ κ W d) :
    ShortResponseEquation χ (diffRow R S) δ κ W d where
  stationary w hw b := by
    filter_upwards [eR.stationary w hw b, eS.stationary w hw b] with z h1 h2
    dsimp only [diffRow]
    linear_combination h1 - h2
  linearDifference w hw := by
    filter_upwards [eR.linearDifference w hw, eS.linearDifference w hw] with z h1 h2
    dsimp only [diffRow, sideDifference, Pi.sub_apply] at h1 h2 ⊢
    linear_combination h1 - h2
  zeroDifference w hw := by
    filter_upwards [eR.zeroDifference w hw, eS.zeroDifference w hw] with z h1 h2
    dsimp only [diffRow, sideDifference, Pi.sub_apply] at h1 h2 ⊢
    linear_combination h1 - h2
  oneReadout w hw b := by
    filter_upwards [eR.oneReadout w hw b, eS.oneReadout w hw b] with z h1 h2
    dsimp only [diffRow]
    linear_combination h1 - h2

private theorem diff_price {χ : Measure T} {R S : ShortResponseValues T} {w : History.Word}
    {L₁ L₂ E₀ E₁ E₂ E₃ E₄ M₁ M₂ F₀ F₁ F₂ F₃ F₄ : ℝ}
    (p : ShortResponsePrice χ R w L₁ L₂ E₀ E₁ E₂ E₃ E₄)
    (q : ShortResponsePrice χ S w M₁ M₂ F₀ F₁ F₂ F₃ F₄) :
    ShortResponsePrice χ (diffRow R S) w (L₁ + M₁) (L₂ + M₂) (E₀ + F₀) (E₁ + F₁)
      (E₂ + F₂) (E₃ + F₃) (E₄ + F₄) where
  moving :=
    ⟨p.moving.1.sub q.moving.1,
      (listAbs_sub p.moving.1 q.moving.1).trans (add_le_add p.moving.2 q.moving.2)⟩
  zeroScaled :=
    ⟨p.zeroScaled.1.sub q.zeroScaled.1,
      (listAbs_sub p.zeroScaled.1 q.zeroScaled.1).trans
        (add_le_add p.zeroScaled.2 q.zeroScaled.2)⟩
  left b :=
    ⟨(p.left b).1.sub (q.left b).1,
      (listAbs_sub (p.left b).1 (q.left b).1).trans (add_le_add (p.left b).2 (q.left b).2)⟩
  zeroUnscaled :=
    ⟨p.zeroUnscaled.1.sub q.zeroUnscaled.1,
      (listAbs_sub p.zeroUnscaled.1 q.zeroUnscaled.1).trans
        (add_le_add p.zeroUnscaled.2 q.zeroUnscaled.2)⟩
  oneError b :=
    ⟨(p.oneError b).1.sub (q.oneError b).1,
      (listAbs_sub (p.oneError b).1 (q.oneError b).1).trans
        (add_le_add (p.oneError b).2 (q.oneError b).2)⟩
  twoCurrent b :=
    ⟨(p.twoCurrent b).1.sub (q.twoCurrent b).1,
      (listAbs_sub (p.twoCurrent b).1 (q.twoCurrent b).1).trans
        (add_le_add (p.twoCurrent b).2 (q.twoCurrent b).2)⟩
  cubic b :=
    ⟨(p.cubic b).1.sub (q.cubic b).1,
      (listAbs_sub (p.cubic b).1 (q.cubic b).1).trans (add_le_add (p.cubic b).2 (q.cubic b).2)⟩

private theorem mul_div_le_self' (S c : ℝ) (hc : 0 ≤ c) : S * (c / S) ≤ c := by
  rcases eq_or_ne S 0 with h | h
  · simp [h, hc]
  · exact le_of_eq (by field_simp)

private theorem zero_budget (S c C : ℝ) (hc : 0 ≤ c) (hC : C = 4 * c) :
    S * (c / S + c / S + (c / S + c / S)) ≤ C := by
  have h1 := mul_div_le_self' S c hc
  have e : S * (c / S + c / S + (c / S + c / S)) = 4 * (S * (c / S)) := by ring
  rw [e, hC]
  linarith

public theorem ShortDifferenceSeed : SKSharp.ShortDifferenceSeedStatement := by
  intro s n x Z _ u v _ _ hζ hχ ho hj hmu hmv f k hcu hcv
  unfold ShortComplete at hcu hcv
  obtain ⟨⟨eU, hδU⟩, tU, pU⟩ := hcu
  obtain ⟨⟨eV, hδV⟩, tV, pV⟩ := hcv
  unfold ShortRun.Terminal at tU tV

  have hr : 0 ≤ x.r := (radius_pos x.D.positiveSize).le
  have hA0 : 0 ≤ x.A := zero_le_one.trans x.one
  have hH : 0 ≤ x.H := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hW : 0 ≤ x.W := mul_nonneg hr (Real.rpow_nonneg hA0 _)
  have hpoly : 0 ≤ shortPolynomial u.j := by unfold shortPolynomial; positivity
  have henv : 0 ≤ shortEnvelope x.A u.j := by
    unfold shortEnvelope; exact mul_nonneg (pow_nonneg hA0 _) hpoly
  have hE : 0 ≤ ShortRun.E u := by
    unfold ShortRun.E; exact mul_nonneg (mul_nonneg (pow_nonneg hr 3) hA0) (sq_nonneg _)

  have hΘu : u.Θ = x.H := by simp [ShortRun.Θ, hmu]
  have hSu : u.S = x.H * x.W := by simp [ShortRun.S, hmu]
  have hδeq : v.δ = u.δ := by
    funext m z
    simp only [ShortRun.δ, ← hζ, ← ho]

  have eV' : ShortResponseEquation u.χ (v.row f k) u.δ (blend x.D) x.W x.d := by
    rw [hχ, ← hδeq]; exact eV
  have eSeed := diff_equation eU eV'
  have tU1 : ∀ w : History.Word, w.length ≤ x.d + 1 → Integrable (u.value f w) u.χ :=
    fun w hw => tU.1 w hw
  have tV1 : ∀ w : History.Word, w.length ≤ x.d + 1 → Integrable (v.value f w) u.χ := by
    intro w hw; rw [hχ]; exact tV.1 w hw
  have tV2 : ∀ w : History.Word, w.length = x.d + 1 →
      listAbs u.χ (v.value f w) ≤ (2:ℝ) ^ (k * (x.d + 2) ^ 2) / 2 := by
    intro w hw; rw [hχ]; exact tV.2 w hw
  have pU' : ∀ w : History.Word, w.length ≤ x.d →
      ShortResponsePrice u.χ (u.row f k) w (u.scaled k w.length) (u.scaled k w.length)
        (u.unscaled k w.length) (u.unscaled k w.length) (u.unscaled k w.length)
        (u.unscaled k w.length) (u.unscaled k w.length) :=
    fun w hw => pU w hw
  have pV' : ∀ w : History.Word, w.length ≤ x.d →
      ShortResponsePrice u.χ (v.row f k) w (v.scaled k w.length) (v.scaled k w.length)
        (v.unscaled k w.length) (v.unscaled k w.length) (v.unscaled k w.length)
        (v.unscaled k w.length) (v.unscaled k w.length) := by
    intro w hw; rw [hχ]; exact pV w hw

  have hscEq : ∀ m, v.scaled k m = u.scaled k m := by
    intro m
    simp [ShortRun.scaled, ShortRun.Dm, ShortRun.Θ, ShortRun.S, hmu, hmv, hj]
  have hunEq : ∀ m, v.unscaled k m = u.unscaled k m := by
    intro m
    simp [ShortRun.unscaled, ShortRun.Dm, ShortRun.E, hj]
  have hsc0 : u.scaled k 0 = (k:ℝ) * shortPolynomial u.j * u.Θ * x.r ^ 3 * x.A ^ (-(1/50:ℝ)) / u.S := by
    unfold ShortRun.scaled; simp
  have hscPos : ∀ m, m ≠ 0 → u.scaled k m = u.Dm k m * x.r ^ 2 / 4 := by
    intro m hm; unfold ShortRun.scaled; simp [hm]
  have hc : 0 ≤ (k:ℝ) * shortPolynomial u.j * u.Θ * x.r ^ 3 * x.A ^ (-(1/50:ℝ)) := by
    have hΘ : 0 ≤ u.Θ := by rw [hΘu]; exact hH
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hpoly) hΘ)
      (pow_nonneg hr 3)) (Real.rpow_nonneg hA0 _)

  unfold ShortRun.Seed ShortSeedPrice
  dsimp only
  refine ⟨diffRow (u.row f k) (v.row f k), ShortRun.E u,
    fun m => u.scaled k m + v.scaled k m, fun m => u.scaled k m + v.scaled k m,
    fun m => u.unscaled k m + v.unscaled k m, fun m => u.unscaled k m + v.unscaled k m,
    fun m => u.unscaled k m + v.unscaled k m, fun m => u.unscaled k m + v.unscaled k m,
    fun m => u.unscaled k m + v.unscaled k m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  ·
    rfl
  · rw [hΘu]; exact hH
  · rw [hSu]; exact mul_nonneg hH hW
  · exact le_of_eq (by rw [hSu, hΘu])
  · exact hE
  · have hb := blendRange x.D f.ht.1
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  · exact eSeed
  · exact hδU
  · have h0 : 0 ≤ x.r ^ 3 * x.A * (shortDyadic u.j) ^ 2 :=
      mul_nonneg (mul_nonneg (pow_nonneg hr 3) hA0) (sq_nonneg _)
    have e : 3 * x.r ^ 3 * x.A * (shortDyadic u.j) ^ 2 =
        3 * (x.r ^ 3 * x.A * (shortDyadic u.j) ^ 2) := by ring
    unfold ShortRun.E
    rw [e]
    linarith
  · intro w hw
    exact (tU1 w hw).sub (tV1 w hw)
  · intro w hw
    exact diff_price (pU' w hw) (pV' w hw)
  · show u.S * (u.scaled k 0 + v.scaled k 0 + (u.scaled k 0 + v.scaled k 0)) ≤ _
    rw [hscEq 0, hsc0]
    exact zero_budget _ _ _ hc (by ring)
  · intro m hm1 hmd
    have hm0 : m ≠ 0 := by omega
    show u.scaled k m + v.scaled k m + (u.scaled k m + v.scaled k m) ≤ _
    rw [hscEq m, hscPos m hm0]
    unfold ShortRun.Dm
    exact le_of_eq (by ring)
  · intro m hmd
    dsimp only
    rw [hunEq m]
    have hU : u.unscaled k m = (2:ℝ) ^ (k * (m + 1) ^ 2) * shortEnvelope x.A u.j * ShortRun.E u / 32 := rfl
    rw [hU]
    have hP : 0 ≤ (2:ℝ) ^ (k * (m + 1) ^ 2) * shortEnvelope x.A u.j * ShortRun.E u :=
      mul_nonneg (mul_nonneg (by positivity) henv) hE
    linarith
  · intro w hw
    have i1 : Integrable (u.value f w) u.χ := tU1 w hw.le
    have i2 : Integrable (v.value f w) u.χ := tV1 w hw.le
    have h := listAbs_sub i1 i2
    have a1 := tU.2 w hw
    have a2 := tV2 w hw
    show listAbs u.χ (u.value f w - v.value f w) ≤ _
    linarith

end

end SKSharp.Short.Proofs
