module
public import SX.Short.Statements.GrowthThermal

namespace SKSharp.Short.Proofs

open SKSharp.Energy

private def RDeg (J n : ℕ) (f : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∃ P : ℕ, ∀ d k : ℕ, k ≤ J*(d+1) → ∀ A : ℝ, 1 ≤ A →
    0 ≤ f d k A ∧ f d k A ≤ Sides.price d P * A^n

private lemma gr_inv_aux (a b : ℝ) : (a * b⁻¹)⁻¹ = a⁻¹ * b := by
  rw [mul_inv, inv_inv]

private lemma gr_price_add (d P Q : ℕ) :
    Sides.price d (P+Q) = Sides.price d P * Sides.price d Q := by
  unfold Sides.price
  rw [← pow_add]
  congr 1
  ring

private lemma gr_mono {J m n : ℕ} {f : ℕ → ℕ → ℝ → ℝ} (h : RDeg J m f) (hmn : m ≤ n) :
    RDeg J n f := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun d k hk A hA => ?_⟩
  obtain ⟨h0, h1⟩ := hP d k hk A hA
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hmn)
    (Sides.price_pos d P).le)⟩

private lemma gr_exp {J m n : ℕ} {f : ℕ → ℕ → ℝ → ℝ} (h : RDeg J m f) (e : m = n) :
    RDeg J n f := by
  subst e
  exact h

private lemma gr_stage {J : ℕ} {g : ℕ → ℕ → ℝ} (h : StageSmall J g) :
    RDeg J 0 (fun d k _ => g d k) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun d k hk A _ => ?_⟩
  have h' := hP d k hk
  rw [pow_zero, mul_one]
  exact ⟨h'.1, h'.2⟩

private lemma gr_mul {J n m : ℕ} {f g : ℕ → ℕ → ℝ → ℝ} (hf : RDeg J n f) (hg : RDeg J m g) :
    RDeg J (n+m) (fun d k A => f d k A * g d k A) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  refine ⟨P+Q, fun d k hk A hA => ?_⟩
  obtain ⟨hf0, hf1⟩ := hP d k hk A hA
  obtain ⟨hg0, hg1⟩ := hQ d k hk A hA
  have hX : 0 ≤ Sides.price d P * A^n :=
    mul_nonneg (Sides.price_pos d P).le (pow_nonneg (zero_le_one.trans hA) n)
  refine ⟨mul_nonneg hf0 hg0, ?_⟩
  calc f d k A * g d k A ≤ (Sides.price d P * A^n) * (Sides.price d Q * A^m) :=
        mul_le_mul hf1 hg1 hg0 hX
    _ = Sides.price d (P+Q) * A^(n+m) := by
        rw [gr_price_add, pow_add]
        ring

private lemma gr_add {J n : ℕ} {f g : ℕ → ℕ → ℝ → ℝ} (hf : RDeg J n f) (hg : RDeg J n g) :
    RDeg J n (fun d k A => f d k A + g d k A) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  refine ⟨1+(P+Q), fun d k hk A hA => ?_⟩
  obtain ⟨hf0, hf1⟩ := hP d k hk A hA
  obtain ⟨hg0, hg1⟩ := hQ d k hk A hA
  have hA0 : 0 ≤ A^n := pow_nonneg (zero_le_one.trans hA) n
  have hsum : Sides.price d P + Sides.price d Q ≤ Sides.price d (1+(P+Q)) :=
    (Sides.Small.add (Sides.Small.paid d P) (Sides.Small.paid d Q)).2
  refine ⟨add_nonneg hf0 hg0, ?_⟩
  calc f d k A + g d k A ≤ Sides.price d P * A^n + Sides.price d Q * A^n :=
        add_le_add hf1 hg1
    _ = (Sides.price d P + Sides.price d Q) * A^n := by ring
    _ ≤ Sides.price d (1+(P+Q)) * A^n := mul_le_mul_of_nonneg_right hsum hA0

private lemma gr_sqrt {J n : ℕ} {f : ℕ → ℕ → ℝ → ℝ} (hf : RDeg J (2*n) f) :
    RDeg J n (fun d k A => √(f d k A)) := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨P, fun d k hk A hA => ?_⟩
  obtain ⟨_, hf1⟩ := hP d k hk A hA
  have hX1 : 1 ≤ Sides.price d P := one_le_pow₀ (by norm_num)
  have hX0 : 0 ≤ Sides.price d P := (Sides.price_pos d P).le
  have hAn : 0 ≤ A^n := pow_nonneg (zero_le_one.trans hA) n
  have hsq : A^(2*n) = (A^n)^2 := by
    rw [← pow_mul, mul_comm]
  have hroot : √(Sides.price d P) ≤ Sides.price d P := by
    calc √(Sides.price d P) ≤ √((Sides.price d P)^2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Sides.price d P := Real.sqrt_sq hX0
  have hle : f d k A ≤ Sides.price d P * (A^n)^2 := by
    rw [← hsq]
    exact hf1
  refine ⟨Real.sqrt_nonneg _, ?_⟩
  calc √(f d k A) ≤ √(Sides.price d P * (A^n)^2) := Real.sqrt_le_sqrt hle
    _ = √(Sides.price d P) * A^n := by
        rw [Real.sqrt_mul hX0, Real.sqrt_sq hAn]
    _ ≤ Sides.price d P * A^n := mul_le_mul_of_nonneg_right hroot hAn

private lemma gr_pow (J n : ℕ) : RDeg J n (fun _ _ A => A^n) := by
  refine ⟨0, fun d k _ A hA => ⟨pow_nonneg (zero_le_one.trans hA) n, ?_⟩⟩
  simp [Sides.price]

private lemma gr_const {J : ℕ} {c : ℝ} (hc : 0 ≤ c) : RDeg J 0 (fun _ _ _ => c) :=
  gr_stage (StageSmall.const J hc)

private lemma gr_congr {J n : ℕ} {f g : ℕ → ℕ → ℝ → ℝ} (hf : RDeg J n f)
    (he : ∀ d k : ℕ, ∀ A : ℝ, 1 ≤ A → f d k A = g d k A) : RDeg J n g := by
  obtain ⟨P, hP⟩ := hf
  refine ⟨P, fun d k hk A hA => ?_⟩
  rw [← he d k A hA]
  exact hP d k hk A hA

private lemma gr_growth {J n : ℕ} {u : ℝ} {f : ℕ → ℕ → ℝ → ℝ} (hu : u = (n:ℝ))
    (h : RDeg J n f) : SKSharp.GrowthDegree J u f := by
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun d k hk A hA => ?_⟩
  rw [hu, Real.rpow_natCast]
  exact hP d k hk A hA

private lemma gr_stage_side (s : UpperWeightedScales) (h : s.Positive) (J : ℕ) :
    StageSmall J (fun _ k => s.side k) := by
  obtain ⟨G, hG⟩ := StageSmall.moment_order (2*J) h.moments.le
  refine ⟨G, fun d k hk => hG d (2*k) ?_⟩
  linarith only [Nat.mul_le_mul_left 2 hk]

private lemma gr_stage_high (s : UpperWeightedScales) (h : s.Positive) (J : ℕ) :
    StageSmall J (fun _ k => s.sideHigh k) := by
  obtain ⟨G, hG⟩ := StageSmall.moment_order (10*J) h.moments.le
  refine ⟨G, fun d k hk => hG d (10*k) ?_⟩
  linarith only [Nat.mul_le_mul_left 10 hk]

private lemma gr_stem (s : UpperWeightedScales) (h : s.Positive) (J : ℕ) :
    RDeg J 2 (fun _ k A => s.stemPrice k A) := by
  have hc0 : 0 ≤ s.cutoffFactor := zero_le_one.trans h.cutoffFactor
  have hb0 : 0 ≤ s.β := h.β.le
  have hD0 : 0 ≤ s.stemDensity := zero_le_one.trans h.stemDensity
  have hW0 : 0 ≤ s.stemWidth := zero_le_one.trans h.stemWidth
  have hP0 : 0 ≤ √(s.stemPoint) := Real.sqrt_nonneg _
  have hQ : RDeg J 2 (fun _ _ A => (s.cdfLower*s.cutoff A)⁻¹) := by
    have h1 : RDeg J 2 (fun _ _ A => s.cdfLower⁻¹*s.cutoffFactor*A^2) :=
      gr_exp (gr_mul (gr_const (J := J) (mul_nonneg (inv_nonneg.mpr h.cdfLower.le) hc0))
        (gr_pow J 2)) (by norm_num)
    refine gr_congr h1 (fun d k A _ => ?_)
    simp only [UpperWeightedScales.cutoff]
    rw [gr_inv_aux]
    ring
  have hT1 : RDeg J 2 (fun d k A => √(s.stemPoint) * (s.cdfLower*s.cutoff A)⁻¹) :=
    gr_exp (gr_mul (gr_const (J := J) hP0) hQ) (by norm_num)
  have hU : RDeg J 0 (fun d k _ => 2*s.β*√(s.sideHigh k)) :=
    gr_stage ((gr_stage_high s h J).sqrt.const_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb0))
  have hT2 : RDeg J 2 (fun d k A =>
      √(s.stemPoint) * (s.cdfLower*s.cutoff A)⁻¹ + 2*s.β*√(s.sideHigh k)) :=
    gr_add hT1 (gr_mono hU (by norm_num))
  have hS1 : RDeg J 2 (fun d k A =>
      3*s.stemDensity*s.stemWidth*(√(s.stemPoint)*(s.cdfLower*s.cutoff A)⁻¹ + 2*s.β*√(s.sideHigh k))) :=
    gr_exp (gr_mul (gr_const (J := J)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hD0) hW0)) hT2) (by norm_num)
  have hSq : RDeg J 4 (fun _ _ A => (s.cdfLower*s.cutoff A)⁻¹ * (s.cdfLower*s.cutoff A)⁻¹) :=
    gr_exp (gr_mul hQ hQ) (by norm_num)
  have hI : RDeg J 0 (fun d k _ => 4320*√(s.side k)) :=
    gr_stage ((gr_stage_side s h J).sqrt.const_mul (by norm_num : (0:ℝ) ≤ 4320))
  have hIn : RDeg J 4 (fun d k A =>
      4320*√(s.side k) * ((s.cdfLower*s.cutoff A)⁻¹ * (s.cdfLower*s.cutoff A)⁻¹)) :=
    gr_exp (gr_mul hI hSq) (by norm_num)
  have hSqrt : RDeg J 2 (fun d k A =>
      √(4320*√(s.side k) * ((s.cdfLower*s.cutoff A)⁻¹ * (s.cdfLower*s.cutoff A)⁻¹))) :=
    gr_sqrt (gr_exp hIn (by norm_num))
  have hS2 : RDeg J 2 (fun d k A =>
      2*(3*s.stemDensity)*√(4320*√(s.side k) * ((s.cdfLower*s.cutoff A)⁻¹ * (s.cdfLower*s.cutoff A)⁻¹))) :=
    gr_exp (gr_mul (gr_const (J := J)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hD0))) hSqrt)
      (by norm_num)
  have hG := gr_add hS1 hS2
  refine gr_congr hG (fun d k A _ => ?_)
  have e : s.stemPrice k A = 3*s.stemDensity*s.stemWidth*(√(s.stemPoint)/(s.cdfLower*s.cutoff A)
      + 2*s.β*√(s.sideHigh k))
      + 2*(3*s.stemDensity)*√(4320*√(s.side k)/(s.cdfLower*s.cutoff A)^2) := rfl
  rw [e]
  simp only [div_eq_mul_inv, mul_inv, pow_two]

private lemma gr_ranked (s : UpperWeightedScales) (h : s.Positive) (J : ℕ) :
    RDeg J 5 (fun d k A => s.ranked d k A) := by
  have hM : 0 ≤ (s.moments*(8:ℝ)^7)^8*s.β^4 :=
    mul_nonneg (pow_nonneg (mul_nonneg h.moments.le (by norm_num)) 8) (by positivity)
  have hE : RDeg J 10 (fun _ _ A => (s.moments*(8:ℝ)^7)^8*s.β^4*A^10) :=
    gr_exp (gr_mul (gr_const (J := J) hM) (gr_pow J 10)) (by norm_num)
  have hX : RDeg J 5 (fun d k A => √(s.side k) * √(s.eighth A)) :=
    gr_exp (gr_mul (gr_stage ((gr_stage_side s h J).sqrt))
      (gr_sqrt (gr_exp hE (by norm_num : (10:ℕ) = 2*5)))) (by norm_num)
  have hC : StageSmall J (fun _ k => (2:ℝ)^(k+1)*s.β^8) := by
    simpa only [pow_succ] using ((StageSmall.two_pow_order J).mul_const
      (by norm_num : (0:ℝ) ≤ 2)).mul_const (by positivity : (0:ℝ) ≤ s.β^8)
  have hR : StageSmall J (fun _ k => s.β^2*(16*(1+s.side k)+64)) :=
    ((((StageSmall.const J zero_le_one).add (gr_stage_side s h J)).const_mul
      (by norm_num : (0:ℝ) ≤ 16)).add (StageSmall.const J (by norm_num : (0:ℝ) ≤ 64))).const_mul
      (sq_nonneg s.β)
  have hB : StageSmall J (fun d _ => 20*(Sides.price d s.budgetOrder*1+16*s.β^2)) :=
    (((StageSmall.price J s.budgetOrder).mul_const (by norm_num : (0:ℝ) ≤ 1)).add
      (StageSmall.const J (by positivity : (0:ℝ) ≤ 16*s.β^2))).const_mul
      (by norm_num : (0:ℝ) ≤ 20)
  have hInner : StageSmall J (fun d k => 4*(s.β^2*(16*(1+s.side k)+64))
      + 20*(Sides.price d s.budgetOrder*1+16*s.β^2)) :=
    (hR.const_mul (by norm_num : (0:ℝ) ≤ 4)).add hB
  have hb : StageSmall J (fun d k => 20480000*((2:ℝ)^(k+1)*s.β^8*(4*(s.β^2*(16*(1+s.side k)+64))
      + 20*(Sides.price d s.budgetOrder*1+16*s.β^2)))) :=
    (hC.mul hInner).const_mul (by norm_num : (0:ℝ) ≤ 20480000)
  have hA : RDeg J 0 (fun d k _ => (20480000*4)*((2:ℝ)^(k+1)*s.β^8)) :=
    gr_stage (hC.const_mul (by norm_num : (0:ℝ) ≤ 20480000*4))
  have hBr : RDeg J 0 (fun d k _ => 20480000*((2:ℝ)^(k+1)*s.β^8*(4*(s.β^2*(16*(1+s.side k)+64))
      + 20*(Sides.price d s.budgetOrder*1+16*s.β^2)))) :=
    gr_stage hb
  have hMain : RDeg J 5 (fun d k A =>
      (20480000*4)*((2:ℝ)^(k+1)*s.β^8) * (√(s.side k) * √(s.eighth A))
      + 20480000*((2:ℝ)^(k+1)*s.β^8*(4*(s.β^2*(16*(1+s.side k)+64))
      + 20*(Sides.price d s.budgetOrder*1+16*s.β^2)))) :=
    gr_add (gr_exp (gr_mul hA hX) (by norm_num)) (gr_mono hBr (by norm_num))
  refine gr_congr hMain (fun d k A _ => ?_)
  rw [show s.ranked d k A = 20480000*((2:ℝ)^(k+1)*s.β^8*(4*(√(s.side k)*√(s.eighth A)
      + s.β^2*(16*(1+s.side k)+64))
      + 20*(Sides.price d s.budgetOrder*1+16*s.β^2))) from rfl]
  ring

public theorem GrowthRankRates : SKSharp.GrowthRankRatesStatement := by
  unfold SKSharp.GrowthRankRatesStatement
  intro s hs J
  exact ⟨gr_growth (by norm_num) (gr_stage (gr_stage_side s hs J)),
    gr_growth (by norm_num) (gr_ranked s hs J),
    gr_growth (by norm_num) (gr_stem s hs J)⟩

end SKSharp.Short.Proofs
