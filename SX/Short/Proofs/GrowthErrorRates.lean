module
public import SX.Short.Statements.GrowthThermal

namespace SKSharp.Short.Proofs

set_option maxHeartbeats 400000

open SKSharp SKSharp.Energy SKSharp.UpperFlank SKSharp.Heat SKSharp.Thermal

noncomputable section

private lemma gd_mono {J : ℕ} {u v : ℝ} {f : ℕ → ℕ → ℝ → ℝ}
    (h : GrowthDegree J u f) (huv : u ≤ v) : GrowthDegree J v f := by
  unfold GrowthDegree at h ⊢
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun d k hk A hA => ?_⟩
  obtain ⟨h0, h1⟩ := hK d k hk A hA
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hA huv) (Sides.price_pos d K).le)⟩

private lemma gd_congr {J : ℕ} {u : ℝ} {f g : ℕ → ℕ → ℝ → ℝ} (h : GrowthDegree J u f)
    (he : ∀ d k A, f d k A = g d k A) : GrowthDegree J u g := by
  unfold GrowthDegree at h ⊢
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun d k hk A hA => ?_⟩
  have h1 := hK d k hk A hA
  rw [he d k A] at h1
  exact h1

private lemma gd_const (J : ℕ) {c : ℝ} (hc : 0 ≤ c) : GrowthDegree J 0 (fun _ _ _ => c) := by
  unfold GrowthDegree
  refine ⟨⌈c⌉₊, fun d k _ A _ => ⟨hc, ?_⟩⟩
  rw [Real.rpow_zero, mul_one]
  exact (Sides.Small.fixed d hc).2

private lemma gd_price (J t : ℕ) : GrowthDegree J 0 (fun d _ _ => Sides.price d t) := by
  unfold GrowthDegree
  refine ⟨t, fun d k _ A _ => ⟨(Sides.price_pos d t).le, ?_⟩⟩
  simp

private lemma gd_rpow (J : ℕ) (u : ℝ) : GrowthDegree J u (fun _ _ A => A ^ u) := by
  unfold GrowthDegree
  refine ⟨0, fun d k _ A hA => ⟨Real.rpow_nonneg (zero_le_one.trans hA) _, ?_⟩⟩
  have h1 : Sides.price d 0 = 1 := by simp [Sides.price]
  simp [h1]

private lemma gd_npow (J n : ℕ) : GrowthDegree J (n : ℝ) (fun _ _ A => A ^ n) :=
  gd_congr (gd_rpow J (n : ℝ)) (fun _ _ A => Real.rpow_natCast A n)

private lemma gd_mul {J : ℕ} {u v : ℝ} {f g : ℕ → ℕ → ℝ → ℝ} (hf : GrowthDegree J u f)
    (hg : GrowthDegree J v g) : GrowthDegree J (u + v) (fun d k A => f d k A * g d k A) := by
  unfold GrowthDegree at hf hg ⊢
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨K + L, fun d k hk A hA => ?_⟩
  obtain ⟨f0, f1⟩ := hK d k hk A hA
  obtain ⟨g0, g1⟩ := hL d k hk A hA
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hA1 : 0 < A := zero_lt_one.trans_le hA
  have hP : Sides.price d K * Sides.price d L ≤ Sides.price d (K + L) :=
    (Sides.Small.mul (Sides.Small.paid d K) (Sides.Small.paid d L)).2
  refine ⟨mul_nonneg f0 g0, ?_⟩
  calc f d k A * g d k A ≤ (Sides.price d K * A ^ u) * (Sides.price d L * A ^ v) :=
        mul_le_mul f1 g1 g0 (mul_nonneg (Sides.price_pos d K).le (Real.rpow_nonneg hA0 _))
    _ = (Sides.price d K * Sides.price d L) * A ^ (u + v) := by
        rw [Real.rpow_add hA1]; ring
    _ ≤ Sides.price d (K + L) * A ^ (u + v) :=
        mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hA0 _)

private lemma gd_add {J : ℕ} {u : ℝ} {f g : ℕ → ℕ → ℝ → ℝ} (hf : GrowthDegree J u f)
    (hg : GrowthDegree J u g) : GrowthDegree J u (fun d k A => f d k A + g d k A) := by
  unfold GrowthDegree at hf hg ⊢
  obtain ⟨K, hK⟩ := hf
  obtain ⟨L, hL⟩ := hg
  refine ⟨1 + (K + L), fun d k hk A hA => ?_⟩
  obtain ⟨f0, f1⟩ := hK d k hk A hA
  obtain ⟨g0, g1⟩ := hL d k hk A hA
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hP : Sides.price d K + Sides.price d L ≤ Sides.price d (1 + (K + L)) :=
    (Sides.Small.add (Sides.Small.paid d K) (Sides.Small.paid d L)).2
  refine ⟨add_nonneg f0 g0, ?_⟩
  calc f d k A + g d k A ≤ Sides.price d K * A ^ u + Sides.price d L * A ^ u :=
        add_le_add f1 g1
    _ = (Sides.price d K + Sides.price d L) * A ^ u := by ring
    _ ≤ Sides.price d (1 + (K + L)) * A ^ u :=
        mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hA0 _)

private lemma sqrt_le_self' {p : ℝ} (hp : 1 ≤ p) : √p ≤ p := by
  have h1 : (1:ℝ) ≤ √p := by
    rw [show (1:ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hp
  calc √p ≤ √p * √p := le_mul_of_one_le_right (Real.sqrt_nonneg _) h1
    _ = p := Real.mul_self_sqrt (zero_le_one.trans hp)

private lemma gd_sqrt {J : ℕ} {u : ℝ} {f : ℕ → ℕ → ℝ → ℝ} (hf : GrowthDegree J u f) :
    GrowthDegree J (u / 2) (fun d k A => √(f d k A)) := by
  unfold GrowthDegree at hf ⊢
  obtain ⟨K, hK⟩ := hf
  refine ⟨K, fun d k hk A hA => ?_⟩
  obtain ⟨f0, f1⟩ := hK d k hk A hA
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hp : 1 ≤ Sides.price d K := one_le_pow₀ (by norm_num)
  have hrt : √(A ^ u) = A ^ (u / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA0]
    congr 1
    ring
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  calc √(f d k A) ≤ √(Sides.price d K * A ^ u) := Real.sqrt_le_sqrt f1
    _ = √(Sides.price d K) * A ^ (u / 2) := by
        rw [Real.sqrt_mul (Sides.price_pos d K).le, hrt]
    _ ≤ Sides.price d K * A ^ (u / 2) :=
        mul_le_mul_of_nonneg_right (sqrt_le_self' hp) (Real.rpow_nonneg hA0 _)

private lemma gd_stage {J : ℕ} {g : ℕ → ℕ → ℝ} (h : StageSmall J g) :
    GrowthDegree J 0 (fun d k _ => g d k) := by
  unfold GrowthDegree
  obtain ⟨K, hK⟩ := h
  refine ⟨K, fun d k hk A _ => ?_⟩
  have h2 : 0 ≤ g d k ∧ g d k ≤ Sides.price d K := hK d k hk
  refine ⟨h2.1, ?_⟩
  rw [Real.rpow_zero, mul_one]
  exact h2.2

private lemma cut_eq (s : UpperWeightedScales) (A : ℝ) :
    s.cutoff A = (s.cutoffFactor * A ^ 2)⁻¹ := rfl

private lemma tail_form (s : UpperWeightedScales) (B : ℝ) :
    s.tail B = (s.longitudinal * s.cutoffFactor ^ 2) * B ^ 4 := by
  unfold UpperWeightedScales.tail
  rw [cut_eq, inv_pow, div_inv_eq_mul]
  ring

private lemma jointHeat_nonneg' (s : UpperWeightedScales) : 0 ≤ s.jointHeat := by
  unfold UpperWeightedScales.jointHeat jointRemainderFactor SKRow.Schedule.partitionLoss
  positivity

private lemma firstPrice_stage (J : ℕ) :
    StageSmall J (fun _ k => SignedWeightedScales.firstPrice k) := by
  unfold SignedWeightedScales.firstPrice
  exact ((StageSmall.const J zero_le_one).add
    ((StageSmall.order J).mul (StageSmall.two_pow_order J))).const_mul (by norm_num)

private lemma restore_stage (s : UpperWeightedScales) (J : ℕ) :
    StageSmall J (fun _ k => signedRestoreConstant s.β k) := by
  unfold signedRestoreConstant
  exact ((((StageSmall.order J).const_mul (by norm_num : (0:ℝ) ≤ 4)).mul
    (StageSmall.two_pow_order J)).add
    (StageSmall.const J (by positivity : (0:ℝ) ≤ 4 + 2 * s.β ^ 2))).const_mul
    (mul_nonneg (SKSharp.Heat.Sites.restorationFactor_nonneg s.β) (sq_nonneg s.β))

private abbrev Xf (s : UpperWeightedScales) (d k : ℕ) (A : ℝ) : ℝ :=
  2 * (s.tail A + s.tail A) + 2 * s.trace d A + 16 * s.β ^ 2 * (1 + √(s.side k))

private lemma detached_deg (s : UpperWeightedScales) (hs : s.Positive) (J : ℕ) :
    GrowthDegree J 5 (fun d _ A => s.detached d A) := by
  have hTail : GrowthDegree J 4 (fun _ _ A => s.tail A) := by
    have h0 : GrowthDegree J ((0:ℝ) + ((4:ℕ):ℝ))
        (fun d k A => (s.longitudinal * s.cutoffFactor ^ 2) * A ^ 4) :=
      gd_mul (gd_const J (mul_nonneg hs.longitudinal.le (sq_nonneg _))) (gd_npow J 4)
    exact gd_congr (gd_mono h0 (by norm_num)) (fun _ _ A => (tail_form s A).symm)
  have hTr : GrowthDegree J 6 (fun d _ A => s.trace d A) :=
    gd_congr (gd_mono (gd_mul (gd_price J s.traceOrder) (gd_npow J 6)) (by norm_num))
      (fun _ _ _ => rfl)
  have hs1 : GrowthDegree J 2 (fun _ _ A => √(s.tail A)) :=
    gd_congr (gd_mono (gd_sqrt hTail) (by norm_num)) (fun _ _ _ => rfl)
  have hT3 : GrowthDegree J 6 (fun d _ A => (3 / 2 : ℝ) * s.trace d A) :=
    gd_mono (gd_mul (gd_const J (by norm_num : (0:ℝ) ≤ 3 / 2)) hTr) (by norm_num)
  have hs2 : GrowthDegree J 3 (fun d _ A => √((2 * s.trace d A + s.trace d A) / 2)) :=
    gd_congr (gd_mono (gd_sqrt hT3) (by norm_num)) (fun d k A => by
      show √((3 / 2 : ℝ) * s.trace d A) = √((2 * s.trace d A + s.trace d A) / 2)
      congr 1
      ring)
  exact gd_congr (gd_mono (gd_mul hs1 hs2) (by norm_num)) (fun _ _ _ => rfl)

private lemma error_deg (s : UpperWeightedScales) (hs : s.Positive) (J : ℕ)
    (hside : GrowthDegree J 0 (fun _ k _ => s.side k))
    (hrank : GrowthDegree J 5 s.ranked) :
    GrowthDegree J (11 / 2) s.error := by
  have hTail : GrowthDegree J 4 (fun _ _ A => s.tail A) := by
    have h0 : GrowthDegree J ((0:ℝ) + ((4:ℕ):ℝ))
        (fun d k A => (s.longitudinal * s.cutoffFactor ^ 2) * A ^ 4) :=
      gd_mul (gd_const J (mul_nonneg hs.longitudinal.le (sq_nonneg _))) (gd_npow J 4)
    exact gd_congr (gd_mono h0 (by norm_num)) (fun _ _ A => (tail_form s A).symm)
  have hTJ : GrowthDegree J 4 (fun _ _ A => s.tail A + s.tail A) := gd_add hTail hTail
  have h2TJ : GrowthDegree J 4 (fun _ _ A => 2 * (s.tail A + s.tail A)) :=
    gd_mono (gd_mul (gd_const J (by norm_num : (0:ℝ) ≤ 2)) hTJ) (by norm_num)
  have hTr : GrowthDegree J 6 (fun d _ A => s.trace d A) :=
    gd_congr (gd_mono (gd_mul (gd_price J s.traceOrder) (gd_npow J 6)) (by norm_num))
      (fun _ _ _ => rfl)
  have h2U : GrowthDegree J 6 (fun d _ A => 2 * s.trace d A) :=
    gd_mono (gd_mul (gd_const J (by norm_num : (0:ℝ) ≤ 2)) hTr) (by norm_num)
  have hX1 : GrowthDegree J 6 (fun d _ A => 2 * (s.tail A + s.tail A) + 2 * s.trace d A) :=
    gd_add (gd_mono h2TJ (by norm_num)) h2U
  have hR0 : GrowthDegree J 0 (fun d k A => √(s.side k)) :=
    gd_mono (gd_sqrt hside) (by norm_num)
  have h1R : GrowthDegree J 0 (fun d k A => 1 + √(s.side k)) :=
    gd_add (gd_const J (by norm_num : (0:ℝ) ≤ 1)) hR0
  have hZR : GrowthDegree J 0 (fun d k A => 16 * s.β ^ 2 * (1 + √(s.side k))) :=
    gd_mono (gd_mul (gd_const J (by positivity : (0:ℝ) ≤ 16 * s.β ^ 2)) h1R) (by norm_num)
  have hX : GrowthDegree J 6 (Xf s) :=
    gd_add hX1 (gd_mono hZR (by norm_num))
  have hF : GrowthDegree J 0 (fun _ k _ => SignedWeightedScales.firstPrice k) :=
    gd_stage (firstPrice_stage J)
  have hFX0 : GrowthDegree J 6 (fun d k A => SignedWeightedScales.firstPrice k * Xf s d k A) :=
    gd_mono (gd_mul hF hX) (by norm_num)
  have hFX1 : GrowthDegree J (6 / 2) (fun d k A => √(SignedWeightedScales.firstPrice k * Xf s d k A)) :=
    gd_sqrt hFX0
  have hFX : GrowthDegree J 3 (fun d k A => √(SignedWeightedScales.firstPrice k * Xf s d k A)) :=
    gd_mono hFX1 (by norm_num)
  have hsqY : GrowthDegree J (5 / 2) (fun d k A => √(s.ranked d k A)) := gd_sqrt hrank
  have hH : GrowthDegree J 0 (fun _ _ _ => s.jointHeat) := gd_const J (jointHeat_nonneg' s)
  have hT1 : GrowthDegree J (11 / 2)
      (fun d k A => s.jointHeat * √(SignedWeightedScales.firstPrice k * Xf s d k A)
        * √(s.ranked d k A)) :=
    gd_mono (gd_mul (gd_mul hH hFX) hsqY) (by norm_num)
  have hT2 : GrowthDegree J (11 / 2)
      (fun d k A => signedRestoreConstant s.β k * (1 + √(s.side k))) :=
    gd_mono (gd_mul (gd_stage (restore_stage s J)) h1R) (by norm_num)
  have hDet : GrowthDegree J 5 (fun d _ A => s.detached d A) := detached_deg s hs J
  have hD864 : GrowthDegree J 5 (fun d _ A => 864 * s.detached d A) :=
    gd_mono (gd_mul (gd_const J (by norm_num : (0:ℝ) ≤ 864)) hDet) (by norm_num)
  have hD2 : GrowthDegree J 5 (fun d _ A => 2 * (864 * s.detached d A)) :=
    gd_mono (gd_mul (gd_const J (by norm_num : (0:ℝ) ≤ 2)) hD864) (by norm_num)
  have hT3 : GrowthDegree J (11 / 2)
      (fun d _ A => 2 * s.β ^ 2 * (2 * (864 * s.detached d A))) :=
    gd_mono (gd_mul (gd_const J (by positivity : (0:ℝ) ≤ 2 * s.β ^ 2) ) hD2) (by norm_num)
  have hE : GrowthDegree J (11 / 2)
      (fun d k A => s.jointHeat * √(SignedWeightedScales.firstPrice k * Xf s d k A)
          * √(s.ranked d k A)
        + signedRestoreConstant s.β k * (1 + √(s.side k))
        + 2 * s.β ^ 2 * (2 * (864 * s.detached d A))) :=
    gd_add (gd_add hT1 hT2) hT3
  exact gd_congr hE (fun _ _ _ => rfl)

private lemma slope_deg (s : UpperWeightedScales) (J : ℕ)
    (hrank : GrowthDegree J 5 s.ranked)
    (hstem : GrowthDegree J 2 (fun _ k A => s.stemPrice k A)) :
    GrowthDegree J (5 / 2) s.slope := by
  have hF : GrowthDegree J 0 (fun _ k _ => SignedWeightedScales.firstPrice k) :=
    gd_stage (firstPrice_stage J)
  have hF2 : GrowthDegree J 0 (fun _ k _ => 2 * SignedWeightedScales.firstPrice k) :=
    gd_mono (gd_mul (gd_const J (by norm_num : (0:ℝ) ≤ 2)) hF) (by norm_num)
  have hsq2F : GrowthDegree J 0 (fun _ k _ => √(2 * SignedWeightedScales.firstPrice k)) :=
    gd_mono (gd_sqrt hF2) (by norm_num)
  have hH : GrowthDegree J 0 (fun _ _ _ => s.jointHeat) := gd_const J (jointHeat_nonneg' s)
  have hH1 : GrowthDegree J 0
      (fun d k A => s.jointHeat * √(2 * SignedWeightedScales.firstPrice k)) :=
    gd_mono (gd_mul hH hsq2F) (by norm_num)
  have hsqY : GrowthDegree J (5 / 2) (fun d k A => √(s.ranked d k A)) := gd_sqrt hrank
  have hS1 : GrowthDegree J (5 / 2)
      (fun d k A => s.jointHeat * √(2 * SignedWeightedScales.firstPrice k) * √(s.ranked d k A)) :=
    gd_mono (gd_mul hH1 hsqY) (by norm_num)
  have h16 : GrowthDegree J 2 (fun d k A => 16 * s.stemPrice k A) :=
    gd_mono (gd_mul (gd_const J (by norm_num : (0:ℝ) ≤ 16)) hstem) (by norm_num)
  have h2 : GrowthDegree J 2 (fun d k A => 2 * (16 * s.stemPrice k A)) :=
    gd_mono (gd_mul (gd_const J (by norm_num : (0:ℝ) ≤ 2)) h16) (by norm_num)
  have hS2 : GrowthDegree J (5 / 2)
      (fun d k A => 2 * s.β ^ 2 * (2 * (16 * s.stemPrice k A))) :=
    gd_mono (gd_mul (gd_const J (by positivity : (0:ℝ) ≤ 2 * s.β ^ 2)) h2) (by norm_num)
  exact gd_congr (gd_add hS1 hS2) (fun _ _ _ => rfl)

public theorem GrowthErrorRates : SKSharp.GrowthErrorRatesStatement := by
  unfold SKSharp.GrowthErrorRatesStatement
  intro s hs J hside hrank hstem
  exact ⟨error_deg s hs J hside hrank, slope_deg s J hrank hstem⟩

end

end SKSharp.Short.Proofs
