module
public import SX.Short.Statements.TwigShift
import PathSpine
import PathPartner
import Direction
import LowerConditionalSquare
import EnergyRootConditional
import EnergyDetachedVariance
import EnergyCovarianceOperator
import EnergyMixedRead
import EnergyThermalConditional
import UQArmIncrement
import MovingProduct
import ExactOrder

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace
open SKSharp.Twig

set_option maxHeartbeats 400000

private theorem pair_integral_prod {D : Trial} (ν : Measure (Configuration D.N))
    [IsFiniteMeasure ν]
    (g : Configuration D.N × Configuration D.N → ℝ) :
    (∫ z, g z ∂(ν.prod ν)) = ∫ σ, ∫ τ, g (σ, τ) ∂ν ∂ν := by
  exact integral_prod _ Integrable.of_finite

private theorem pair_centered_mean (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level)
    (W : ℝ) :
    ∀ᵐ ω ∂Path.law D,
      ∫ z : Configuration D.N × Configuration D.N,
          (overlap D.N z.1 z.2 - expectedSelfOverlap D q) / W
            ∂((Path.draw D q ω).prod (Path.draw D q ω)) =
        (‖Path.x D q ω‖ ^ 2 - expectedSelfOverlap D q) / W := by
  have hmean := SKSharp.UpperFlank.draw_overlap_mean D hN hρ q
  have hspin := SKSharp.Energy.drawUnitSpin_eq_x D hρ q
  filter_upwards [hmean, hspin] with ω hmeanω hspinω
  have hov :
      ∫ z : Configuration D.N × Configuration D.N, overlap D.N z.1 z.2
          ∂((Path.draw D q ω).prod (Path.draw D q ω)) = ‖Path.x D q ω‖ ^ 2 := by
    have hinner :
        (∫ σ, inner ℝ (Path.unitSpin D σ) (Path.x D q ω) ∂Path.draw D q ω) =
          inner ℝ (∫ σ, Path.unitSpin D σ ∂Path.draw D q ω) (Path.x D q ω) := by
      calc
        _ = ∫ σ, inner ℝ (Path.x D q ω) (Path.unitSpin D σ) ∂Path.draw D q ω := by
          apply integral_congr_ae
          exact Eventually.of_forall fun σ => real_inner_comm _ _
        _ = inner ℝ (Path.x D q ω) (∫ σ, Path.unitSpin D σ ∂Path.draw D q ω) :=
          (innerSL ℝ (Path.x D q ω)).integral_comp_comm (μ := Path.draw D q ω)
            (φ := Path.unitSpin D) Integrable.of_finite
        _ = inner ℝ (∫ σ, Path.unitSpin D σ ∂Path.draw D q ω) (Path.x D q ω) :=
          real_inner_comm _ _
    calc
      _ = ∫ σ, ∫ τ, overlap D.N σ τ ∂Path.draw D q ω ∂Path.draw D q ω :=
        pair_integral_prod (Path.draw D q ω)
          (fun z => overlap D.N z.1 z.2)
      _ = ∫ σ, inner ℝ (Path.unitSpin D σ) (Path.x D q ω) ∂Path.draw D q ω := by
        apply integral_congr_ae
        filter_upwards [Eventually.of_forall fun σ => hmeanω σ] with σ hσ
        exact hσ
      _ = inner ℝ (∫ σ, Path.unitSpin D σ ∂Path.draw D q ω) (Path.x D q ω) := hinner
      _ = ‖Path.x D q ω‖ ^ 2 := by rw [hspinω, real_inner_self_eq_norm_sq]
  have hsub :
      (∫ z : Configuration D.N × Configuration D.N,
          (overlap D.N z.1 z.2 - expectedSelfOverlap D q) / W
            ∂((Path.draw D q ω).prod (Path.draw D q ω))) =
        ((∫ z : Configuration D.N × Configuration D.N,
          overlap D.N z.1 z.2 ∂((Path.draw D q ω).prod (Path.draw D q ω))) -
          expectedSelfOverlap D q) / W := by
    rw [show (fun z : Configuration D.N × Configuration D.N =>
        (overlap D.N z.1 z.2 - expectedSelfOverlap D q) / W) =
          fun z => W⁻¹ * (overlap D.N z.1 z.2 - expectedSelfOverlap D q) by
        funext z; rw [div_eq_mul_inv]; ring]
    rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul]
    rw [div_eq_mul_inv]
    ring
  rw [hsub, hov]

private theorem pair_centered_power_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level)
    (W : ℝ) (M : ℕ) :
    ∀ᵐ ω ∂Path.law D,
      |(‖Path.x D q ω‖ ^ 2 - expectedSelfOverlap D q) / W| ^ M ≤
        Path.sidePair D q W M ω := by
  have hmean := pair_centered_mean D hN hρ q W
  filter_upwards [hmean] with ω hω
  let μ := (Path.draw D q ω).prod (Path.draw D q ω)
  let F : Configuration D.N × Configuration D.N → ℝ :=
    fun z => (overlap D.N z.1 z.2 - expectedSelfOverlap D q) / W
  have hpow :
      |∫ z, F z ∂μ| ^ M ≤ ∫ z, |F z| ^ M ∂μ := by
    calc
      _ ≤ (∫ z, |F z| ∂μ) ^ M :=
        pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs M
      _ ≤ ∫ z, |F z| ^ M ∂μ := by
        exact (convexOn_pow (𝕜 := ℝ) M).map_integral_le (by fun_prop) isClosed_Ici
          (.of_forall fun _ => abs_nonneg _) Integrable.of_finite Integrable.of_finite
  have hmeanF : ∫ z, F z ∂μ =
      (‖Path.x D q ω‖ ^ 2 - expectedSelfOverlap D q) / W := by
    simpa [F, μ] using hω
  rw [hmeanF] at hpow
  rw [show (∫ z, |F z| ^ M ∂μ) = Path.sidePair D q W M ω by
    dsimp [F, μ, Path.sidePair]
    rw [pair_integral_prod]] at hpow
  exact hpow

private noncomputable def removeDirSq {l : ℕ} (D : Trial) (q : Level) (j : Bool)
    (v : Path.Point D → Field D.N) (ω : Path.Point D) (y : Record D l) : ℝ :=
  ⟪Path.unitSpin D (y.2 j) - Path.x D q ω, v ω⟫_ℝ ^ 2

private noncomputable def removePairPow {l : ℕ} (D : Trial) (τ : Fin l → Level) (i : Fin l)
    (W : ℝ) (M : ℕ) (y : Record D l) : ℝ :=
  (|Y D τ i y| / W) ^ M

private theorem remove_dir_marginal {l : ℕ} (D : Trial) (q : Level)
    (v : Path.Point D → Field D.N) (j : Bool) (ω : Path.Point D)
    (Kω : Measure (Record D l))
    (hMarg : Kω.map (fun y : Record D l => y.2 j) = Path.draw D q ω)
    (hCov : ∫ σ, ⟪Path.unitSpin D σ - Path.x D q ω, v ω⟫_ℝ ^ 2
        ∂Path.draw D q ω = Path.covarianceForm D q (v ω) ω) :
    ∫ y, removeDirSq D q j v ω y ∂Kω = Path.covarianceForm D q (v ω) ω := by
  let φ : Record D l → Configuration D.N := fun y => y.2 j
  let F : Configuration D.N → ℝ := fun σ =>
    ⟪Path.unitSpin D σ - Path.x D q ω, v ω⟫_ℝ ^ 2
  have hφ : Measurable φ := measurable_of_finite _
  have hF : Measurable F := measurable_of_finite _
  change ∫ y, F (φ y) ∂Kω = _
  rw [← integral_map hφ.aemeasurable hF.aestronglyMeasurable, hMarg]
  exact hCov

private theorem remove_pair_dir_marginal {l : ℕ} (D : Trial)
    (e : Arm l) (τ : Fin l → Level) (i : Fin l) (W : ℝ) (M : ℕ)
    (v : Path.Point D → Field D.N) (j : Bool) (ω : Path.Point D)
    (Kω : Measure (Record D l))
    (hMarg : Kω.map (fun y : Record D l =>
      (y.2 j, (y.1 (i, false), y.1 (i, true)))) =
        (Path.draw D (τ e.slot) ω).prod
          ((Path.draw D (τ i) ω).prod (Path.draw D (τ i) ω)))
    (hCov : ∫ σ, ⟪Path.unitSpin D σ - Path.x D (τ e.slot) ω, v ω⟫_ℝ ^ 2
        ∂Path.draw D (τ e.slot) ω = Path.covarianceForm D (τ e.slot) (v ω) ω)
    (hW : 0 < W) :
    ∫ y, removePairPow D τ i W M y * removeDirSq D (τ e.slot) j v ω y ∂Kω =
      Path.sidePair D (τ i) W M ω * Path.covarianceForm D (τ e.slot) (v ω) ω := by
  let φ : Record D l → Configuration D.N × (Configuration D.N × Configuration D.N) :=
    fun y => (y.2 j, (y.1 (i, false), y.1 (i, true)))
  let F : Configuration D.N × (Configuration D.N × Configuration D.N) → ℝ :=
    fun z => ⟪Path.unitSpin D z.1 - Path.x D (τ e.slot) ω, v ω⟫_ℝ ^ 2 *
      |(overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D (τ i)) / W| ^ M
  have hφ : Measurable φ := measurable_of_finite _
  have hF : Measurable F := measurable_of_finite _
  have hfun : (fun y : Record D l => F (φ y)) =
      fun y => removePairPow D τ i W M y * removeDirSq D (τ e.slot) j v ω y := by
    funext y
    simp [F, φ, removePairPow, removeDirSq, Y, abs_div, abs_of_pos hW]
    ring
  rw [← hfun, ← integral_map hφ.aemeasurable hF.aestronglyMeasurable, hMarg]
  change (∫ z : Configuration D.N × (Configuration D.N × Configuration D.N),
      ⟪Path.unitSpin D z.1 - Path.x D (τ e.slot) ω, v ω⟫_ℝ ^ 2 *
        |(overlap D.N z.2.1 z.2.2 - expectedSelfOverlap D (τ i)) / W| ^ M
        ∂((Path.draw D (τ e.slot) ω).prod
          ((Path.draw D (τ i) ω).prod (Path.draw D (τ i) ω)))) = _
  rw [integral_prod_mul
    (fun σ : Configuration D.N => ⟪Path.unitSpin D σ - Path.x D (τ e.slot) ω,
      v ω⟫_ℝ ^ 2)
    (fun z : Configuration D.N × Configuration D.N =>
      |(overlap D.N z.1 z.2 - expectedSelfOverlap D (τ i)) / W| ^ M)]
  unfold Path.sidePair
  rw [hCov, pair_integral_prod (Path.draw D (τ i) ω)
    (fun z => |(overlap D.N z.1 z.2 - expectedSelfOverlap D (τ i)) / W| ^ M)]
  ring

private theorem draw_directional_covariance (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (v : Path.Point D → Field D.N) :
    ∀ᵐ ω ∂Path.law D,
      ∫ σ, ⟪Path.unitSpin D σ - Path.x D q ω, v ω⟫_ℝ ^ 2 ∂Path.draw D q ω =
        Path.covarianceForm D q (v ω) ω := by
  have h := SKSharp.Energy.drawUnitSpin_projected_second D hρ q
  filter_upwards [h] with ω hω
  have hc : (fun σ => ⟪Path.unitSpin D σ - Path.x D q ω, v ω⟫_ℝ ^ 2) =
      fun σ => ⟪v ω, Path.unitSpin D σ - Path.x D q ω⟫_ℝ ^ 2 := by
    funext σ; rw [real_inner_comm]
  rw [hc, hω (v ω)]
  exact (SKSharp.Energy.covarianceForm_eq_inner D q (v ω) ω).symm

private noncomputable def xs {D : Trial} {l : ℕ} (τ : Fin l → Level) (s : Fin l) (W Bv : ℝ)
    (i : Fin l) (y : Record D l) : ℝ :=
  if i = s then |Bv| / W else |Y D τ i y| / W

private theorem xs_nonneg {D : Trial} {l : ℕ} (τ : Fin l → Level) (s : Fin l) {W : ℝ}
    (hW : 0 < W) (Bv : ℝ) (i : Fin l) (y : Record D l) : 0 ≤ xs τ s W Bv i y := by
  unfold xs
  split_ifs
  · exact div_nonneg (abs_nonneg _) hW.le
  · exact div_nonneg (abs_nonneg _) hW.le

private theorem word_point {f : Fixed} {l : ℕ} (b : Band f) (τ : Fin l → Level) (s : Fin l)
    (M : ℕ) (hM : 2 * l ≤ M) (hW : 0 < b.W) (Bv : ℝ) (y : Record b.D l) :
    Word b τ y ≤ 2 ^ (M+1) * (1 + ∑ i, xs τ s b.W Bv i y ^ M) +
      ((Y b.D τ s y - Bv) / b.W) ^ 2 := by
  have hx0 := xs_nonneg τ s hW Bv (D := b.D)
  have hrZ0 : 0 ≤ |Y b.D τ s y - Bv| / b.W := div_nonneg (abs_nonneg _) hW.le
  have h1 : Word b τ y ≤ ∏ i, ((1 + xs τ s b.W Bv i y) *
      (if i = s then 1 + |Y b.D τ s y - Bv| / b.W else 1)) := by
    unfold Word
    apply Finset.prod_le_prod₀ (fun i _ => add_nonneg zero_le_one
      (div_nonneg (abs_nonneg _) hW.le))
    intro i _
    by_cases hi : i = s
    · rw [hi]
      have e1 : xs τ s b.W Bv s y = |Bv| / b.W := by simp [xs]
      have e2 : (if s = s then 1 + |Y b.D τ s y - Bv| / b.W else (1:ℝ)) =
          1 + |Y b.D τ s y - Bv| / b.W := by simp
      rw [e1, e2]
      have ht : |Y b.D τ s y| ≤ |Bv| + |Y b.D τ s y - Bv| := by
        have := abs_sub_abs_le_abs_sub (Y b.D τ s y) Bv; linarith
      have ht' : |Y b.D τ s y| / b.W ≤ |Bv| / b.W + |Y b.D τ s y - Bv| / b.W := by
        rw [← add_div]; exact div_le_div_of_nonneg_right ht hW.le
      have hb0 : 0 ≤ |Bv| / b.W := div_nonneg (abs_nonneg _) hW.le
      nlinarith [mul_nonneg hb0 hrZ0]
    · have e1 : xs τ s b.W Bv i y = |Y b.D τ i y| / b.W := by simp [xs, hi]
      rw [e1]; simp only [hi, ↓reduceIte, mul_one, le_refl]
  have h2 : ∏ i, ((1 + xs τ s b.W Bv i y) *
      (if i = s then 1 + |Y b.D τ s y - Bv| / b.W else 1)) =
      (∏ i, (1 + xs τ s b.W Bv i y)) * (1 + |Y b.D τ s y - Bv| / b.W) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  have h3 : (∏ i, (1 + xs τ s b.W Bv i y)) ^ 2 ≤
      2 ^ M * (1 + ∑ i, xs τ s b.W Bv i y ^ M) := by
    have h := SKSharp.Moving.prod_moment_sq (s := (Finset.univ : Finset (Fin l))) (d := 1)
      (n := M) (fun i => xs τ s b.W Bv i y)
      (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have habs : ∀ i, |xs τ s b.W Bv i y| = xs τ s b.W Bv i y :=
      fun i => abs_of_nonneg (hx0 i y)
    simp only [pow_one, habs] at h
    exact h
  have hQ0 : 0 ≤ ∏ i, (1 + xs τ s b.W Bv i y) :=
    Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (hx0 i y)
  have hS1 : 1 ≤ 1 + ∑ i, xs τ s b.W Bv i y ^ M := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => pow_nonneg (hx0 i y) M)
    linarith
  have h2M : (1:ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
  have hsq : (|Y b.D τ s y - Bv| / b.W) ^ 2 = ((Y b.D τ s y - Bv) / b.W) ^ 2 := by
    rw [div_pow, div_pow, sq_abs]
  have hmul : (1:ℝ) * 1 ≤ 2 ^ M * (1 + ∑ i, xs τ s b.W Bv i y ^ M) :=
    mul_le_mul h2M hS1 zero_le_one (by positivity)
  set Q := ∏ i, (1 + xs τ s b.W Bv i y)
  set rZ := |Y b.D τ s y - Bv| / b.W
  set S := 1 + ∑ i, xs τ s b.W Bv i y ^ M
  calc Word b τ y ≤ Q * (1 + rZ) := h1.trans h2.le
    _ ≤ 1/2 + Q ^ 2 + rZ ^ 2 / 2 := by nlinarith [sq_nonneg (Q - 1), sq_nonneg (Q - rZ)]
    _ ≤ 2 ^ (M+1) * S + ((Y b.D τ s y - Bv) / b.W) ^ 2 := by
      rw [← hsq]
      have h2p : (2:ℝ) ^ (M+1) = 2 ^ M * 2 := pow_succ 2 M
      rw [h2p]
      nlinarith [h3, hmul]

private theorem local_int {f : Fixed} {l : ℕ} (b : Band f) (τ : Fin l → Level) (s : Fin l)
    (M : ℕ) (hM : 2 * l ≤ M) (hW : 0 < b.W) (Bv C : ℝ) (T : Fin l → ℝ)
    (μ : Measure (Record b.D l)) [IsFiniteMeasure μ] (d : Record b.D l → ℝ)
    (hd : ∀ y, 0 ≤ d y) (hdint : ∫ y, d y ∂μ = C) (hC : 0 ≤ C)
    (hpair : ∀ i, i ≠ s → ∫ y, (|Y b.D τ i y| / b.W) ^ M * d y ∂μ = T i * C)
    (hB : (|Bv| / b.W) ^ M ≤ T s) :
    ∫ y, Word b τ y * d y ∂μ ≤
      2 ^ (M+1) * ((1 + ∑ i, T i) * C) +
        ∫ y, ((Y b.D τ s y - Bv) / b.W) ^ 2 * d y ∂μ := by
  have hpt : ∀ y, Word b τ y * d y ≤
      2 ^ (M+1) * (d y + ∑ i, xs τ s b.W Bv i y ^ M * d y) +
        ((Y b.D τ s y - Bv) / b.W) ^ 2 * d y := by
    intro y
    have h := mul_le_mul_of_nonneg_right (word_point b τ s M hM hW Bv y) (hd y)
    have e : (1 + ∑ i, xs τ s b.W Bv i y ^ M) * d y =
        d y + ∑ i, xs τ s b.W Bv i y ^ M * d y := by
      rw [add_mul, one_mul, Finset.sum_mul]
    calc _ ≤ _ := h
      _ = _ := by rw [add_mul, mul_assoc, e]
  have hint : ∀ i, ∫ y, xs τ s b.W Bv i y ^ M * d y ∂μ ≤ T i * C := by
    intro i
    by_cases hi : i = s
    · have e : (fun y => xs τ s b.W Bv i y ^ M * d y) =
          fun y => (|Bv| / b.W) ^ M * d y := by
        funext y; simp [xs, hi]
      rw [e, integral_const_mul, hdint, hi]
      exact mul_le_mul_of_nonneg_right hB hC
    · have e : (fun y => xs τ s b.W Bv i y ^ M * d y) =
          fun y => (|Y b.D τ i y| / b.W) ^ M * d y := by
        funext y; simp [xs, hi]
      rw [e, hpair i hi]
  calc ∫ y, Word b τ y * d y ∂μ
      ≤ ∫ y, (2 ^ (M+1) * (d y + ∑ i, xs τ s b.W Bv i y ^ M * d y) +
          ((Y b.D τ s y - Bv) / b.W) ^ 2 * d y) ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = 2 ^ (M+1) * (C + ∑ i, ∫ y, xs τ s b.W Bv i y ^ M * d y ∂μ) +
          ∫ y, ((Y b.D τ s y - Bv) / b.W) ^ 2 * d y ∂μ := by
        rw [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
          integral_add Integrable.of_finite Integrable.of_finite,
          integral_finsetSum _ (fun i _ => Integrable.of_finite), hdint]
    _ ≤ 2 ^ (M+1) * (C + ∑ i, T i * C) +
          ∫ y, ((Y b.D τ s y - Bv) / b.W) ^ 2 * d y ∂μ := by
        have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hint i)
        have h2 : (0:ℝ) ≤ 2 ^ (M+1) := by positivity
        have := mul_le_mul_of_nonneg_left (add_le_add_left hs C) h2
        linarith
    _ = _ := by
        congr 1
        rw [add_mul, one_mul, Finset.sum_mul]

private theorem inner_sq_le {N : ℕ} (u v : Field N) (hu : ‖u‖ ≤ 2) (hv : ‖v‖ ≤ 2) :
    ⟪u, v⟫_ℝ ^ 2 ≤ 16 := by
  have h1 := abs_real_inner_le_norm u v
  have h2 : ‖u‖ * ‖v‖ ≤ 4 := by nlinarith [norm_nonneg u, norm_nonneg v]
  have h3 : |⟪u, v⟫_ℝ| ≤ 4 := h1.trans h2
  nlinarith [sq_abs ⟪u, v⟫_ℝ, abs_nonneg ⟪u, v⟫_ℝ]

private theorem spin_sub_norm (D : Trial) (q : Level) (σ : Configuration D.N)
    (ω : Path.Point D) : ‖Path.unitSpin D σ - Path.x D q ω‖ ≤ 2 := by
  have h := norm_sub_le (Path.unitSpin D σ) (Path.x D q ω)
  rw [Path.unitSpin_norm] at h
  linarith [Path.meanNorm D q ω]

private theorem sidePair_meas_at (D : Trial) (q : Level) (w : ℝ) (M : ℕ) :
    Measurable fun ω => Path.sidePair D q w M ω :=
  Measurable.comp (g := fun z : Level × Path.Point D => Path.sidePair D z.1 w M z.2)
    (f := fun ω : Path.Point D => ((q : Level), ω))
    (Path.sidePair_meas D w M) (measurable_const.prodMk measurable_id)

private theorem covForm_meas_at (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (v : Path.Point D → Field D.N) (hvm : Measurable v) :
    Measurable fun ω => Path.covarianceForm D q (v ω) ω :=
  Measurable.comp (g := fun z : Level × Field D.N × Path.Point D =>
      Path.covarianceForm D z.1 z.2.1 z.2.2)
    (f := fun ω : Path.Point D => ((q : Level), v ω, ω))
    (Path.covarianceForm_uncurry D hρ) (measurable_const.prodMk (hvm.prodMk measurable_id))

private theorem psiC_integrable {f : Fixed} {l : ℕ} (b : Band f) (hρ : 0 < b.D.ρ)
    (τ : Fin l → Level) (q : Level) (M : ℕ)
    (v : Path.Point b.D → Field b.D.N) (hvm : Measurable v) (hv2 : ∀ ω, ‖v ω‖ ≤ 2) :
    Integrable (fun ω => (1 + ∑ i, Path.sidePair b.D (τ i) b.W M ω) *
      Path.covarianceForm b.D q (v ω) ω) (Path.law b.D) := by
  have hsp : ∀ i, Measurable fun ω => Path.sidePair b.D (τ i) b.W M ω := fun i =>
    sidePair_meas_at b.D (τ i) b.W M
  have hCm : Measurable fun ω => Path.covarianceForm b.D q (v ω) ω :=
    covForm_meas_at b.D hρ q v hvm
  have hm : Measurable fun ω => (1 + ∑ i, Path.sidePair b.D (τ i) b.W M ω) *
      Path.covarianceForm b.D q (v ω) ω :=
    (measurable_const.add (Finset.measurable_sum _ fun i _ => hsp i)).mul hCm
  refine Integrable.of_bound hm.aestronglyMeasurable
    ((1 + ∑ _i : Fin l, (2 / |b.W|) ^ M) * 16) ?_
  filter_upwards [draw_directional_covariance b.D hρ q v] with ω hc
  have hC0 : 0 ≤ Path.covarianceForm b.D q (v ω) ω := by
    rw [← hc]; exact integral_nonneg fun σ => sq_nonneg _
  have hC16 : Path.covarianceForm b.D q (v ω) ω ≤ 16 := by
    rw [← hc]
    exact (integral_mono (μ := Path.draw b.D q ω) Integrable.of_finite (integrable_const _)
      (fun σ => inner_sq_le _ _ (spin_sub_norm b.D q σ ω) (hv2 ω))).trans_eq (by simp)
  have hψ0 : 0 ≤ 1 + ∑ i, Path.sidePair b.D (τ i) b.W M ω :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => Path.sidePair_nonneg _ _ _ _ _)
  have hψ : 1 + ∑ i, Path.sidePair b.D (τ i) b.W M ω ≤ 1 + ∑ _i : Fin l, (2 / |b.W|) ^ M :=
    by
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l)))
        fun i _ => Path.sidePair_bound b.D (τ i) b.W M ω
      linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hψ0 hC0)]
  exact mul_le_mul hψ hC16 hC0 (hψ0.trans hψ)

private theorem resid_integrable {f : Fixed} {l : ℕ} (b : Band f)
    (τ : Fin l → Level) (s : Fin l) (q : Level) (j : Bool)
    (K : Weight b.D l) [IsMarkovKernel K]
    (hKm : ∀ y, Measurable fun ω => (K ω).real {y})
    (hxm : Measurable (Path.x b.D q))
    (v : Path.Point b.D → Field b.D.N) (hvm : Measurable v) (hv2 : ∀ ω, ‖v ω‖ ≤ 2) :
    Integrable (fun ω => ∫ y, ((Y b.D τ s y - (‖Path.x b.D q ω‖^2 -
        expectedSelfOverlap b.D q))/b.W)^2 * removeDirSq b.D q j v ω y ∂K ω)
      (Path.law b.D) := by
  have he : (fun ω => ∫ y, ((Y b.D τ s y - (‖Path.x b.D q ω‖^2 -
        expectedSelfOverlap b.D q))/b.W)^2 * removeDirSq b.D q j v ω y ∂K ω) =
      fun ω => ∑ y, (K ω).real {y} * (((Y b.D τ s y - (‖Path.x b.D q ω‖^2 -
        expectedSelfOverlap b.D q))/b.W)^2 * removeDirSq b.D q j v ω y) := by
    funext ω
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
  rw [he]
  refine integrable_finsetSum _ fun y _ => ?_
  have hm : Measurable fun ω => (K ω).real {y} * (((Y b.D τ s y - (‖Path.x b.D q ω‖^2 -
        expectedSelfOverlap b.D q))/b.W)^2 * removeDirSq b.D q j v ω y) := by
    unfold removeDirSq
    exact (hKm y).mul ((((measurable_const.sub ((hxm.norm.pow_const 2).sub
      measurable_const)).div_const _).pow_const 2).mul
        (((measurable_const.sub hxm).inner hvm).pow_const 2))
  set a := |Y b.D τ s y| + 1 + |expectedSelfOverlap b.D q|
  refine Integrable.of_bound hm.aestronglyMeasurable (a ^ 2 / b.W ^ 2 * 16)
    (Eventually.of_forall fun ω => ?_)
  have hK1 : (K ω).real {y} ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hK0 : 0 ≤ (K ω).real {y} := measureReal_nonneg
  have hX : ‖Path.x b.D q ω‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (Path.meanNorm b.D q ω)
  have hX0 : 0 ≤ ‖Path.x b.D q ω‖ ^ 2 := sq_nonneg _
  have hdev : |Y b.D τ s y - (‖Path.x b.D q ω‖^2 - expectedSelfOverlap b.D q)| ≤ a := by
    have h1 := abs_sub (Y b.D τ s y) (‖Path.x b.D q ω‖^2 - expectedSelfOverlap b.D q)
    have h2 := abs_sub (‖Path.x b.D q ω‖^2) (expectedSelfOverlap b.D q)
    rw [abs_of_nonneg hX0] at h2
    simp only [a]
    linarith
  have hZ : ((Y b.D τ s y - (‖Path.x b.D q ω‖^2 - expectedSelfOverlap b.D q))/b.W)^2 ≤
      a ^ 2 / b.W ^ 2 := by
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hdev 2
  have hD : removeDirSq b.D q j v ω y ≤ 16 :=
    inner_sq_le _ _ (spin_sub_norm b.D q _ ω) (hv2 ω)
  have hD0 : 0 ≤ removeDirSq b.D q j v ω y := sq_nonneg _
  have hZ0 : 0 ≤ ((Y b.D τ s y - (‖Path.x b.D q ω‖^2 -
      expectedSelfOverlap b.D q))/b.W)^2 := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 (mul_nonneg hZ0 hD0))]
  have h1 := mul_le_mul hZ hD hD0 (hZ0.trans hZ)
  calc _ ≤ 1 * (a ^ 2 / b.W ^ 2 * 16) :=
        mul_le_mul hK1 h1 (mul_nonneg hZ0 hD0) zero_le_one
    _ = _ := one_mul _

private theorem kernel_bound {f : Fixed} {l m : ℕ} (b : Band f)
    (hN : 2 ≤ b.D.N) (hρ : 0 < b.D.ρ) (hm : l ≤ m + 2)
    (e : Arm l) (τ : Fin l → Level) (hW : 0 < b.W)
    (K : Weight b.D l) (hK : PastLaw b.D e τ K) (j : Bool)
    (v : Path.Point b.D → Field b.D.N) (hvm : Measurable v) (hv2 : ∀ ω, ‖v ω‖ ≤ 2)
    (hKm : ∀ y, Measurable fun ω => (K ω).real {y})
    (hxm : Measurable (Path.x b.D (τ e.slot))) :
    ∫ ω, ∫ y, Word b τ y * removeDirSq b.D (τ e.slot) j v ω y ∂K ω ∂Path.law b.D ≤
      (2:ℝ) ^ (2*(m+2)+1) *
          ∫ ω, (1 + ∑ i, Path.sidePair b.D (τ i) b.W (2*(m+2)) ω) *
            Path.covarianceForm b.D (τ e.slot) (v ω) ω ∂Path.law b.D +
        ∫ ω, ∫ y, ((Y b.D τ e.slot y - (‖Path.x b.D (τ e.slot) ω‖^2 -
            expectedSelfOverlap b.D (τ e.slot)))/b.W)^2 *
              removeDirSq b.D (τ e.slot) j v ω y ∂K ω ∂Path.law b.D := by
  have := hK.1
  have hCov := draw_directional_covariance b.D hρ (τ e.slot) v
  have hBPow := pair_centered_power_le b.D hN hρ (τ e.slot) b.W (2*(m+2))
  have hloc : ∀ᵐ ω ∂Path.law b.D,
      ∫ y, Word b τ y * removeDirSq b.D (τ e.slot) j v ω y ∂K ω ≤
        2 ^ (2*(m+2)+1) * ((1 + ∑ i, Path.sidePair b.D (τ i) b.W (2*(m+2)) ω) *
          Path.covarianceForm b.D (τ e.slot) (v ω) ω) +
        ∫ y, ((Y b.D τ e.slot y - (‖Path.x b.D (τ e.slot) ω‖^2 -
            expectedSelfOverlap b.D (τ e.slot)))/b.W)^2 *
              removeDirSq b.D (τ e.slot) j v ω y ∂K ω := by
    filter_upwards [hK.2.2, hCov, hBPow] with ω hω hc hb
    have hC : 0 ≤ Path.covarianceForm b.D (τ e.slot) (v ω) ω := by
      rw [← hc]; exact integral_nonneg fun σ => sq_nonneg _
    refine local_int b τ e.slot (2*(m+2)) (by omega) hW _ _
      (fun i => Path.sidePair b.D (τ i) b.W (2*(m+2)) ω) (K ω)
      (removeDirSq b.D (τ e.slot) j v ω) (fun y => sq_nonneg _)
      (remove_dir_marginal b.D _ v j ω (K ω) (hω.1 j) hc) hC ?_ ?_
    · intro i hi
      exact remove_pair_dir_marginal b.D e τ i b.W _ v j ω (K ω) (hω.2.2 i hi j) hc hW
    · rw [abs_div, abs_of_pos hW] at hb
      exact hb
  have hI1 := psiC_integrable b hρ τ (τ e.slot) (2*(m+2)) v hvm hv2
  have hI2 := resid_integrable b τ e.slot (τ e.slot) j K hKm hxm v hvm hv2
  calc _ ≤ ∫ ω, (2 ^ (2*(m+2)+1) * ((1 + ∑ i, Path.sidePair b.D (τ i) b.W (2*(m+2)) ω) *
          Path.covarianceForm b.D (τ e.slot) (v ω) ω) +
        ∫ y, ((Y b.D τ e.slot y - (‖Path.x b.D (τ e.slot) ω‖^2 -
            expectedSelfOverlap b.D (τ e.slot)))/b.W)^2 *
              removeDirSq b.D (τ e.slot) j v ω y ∂K ω) ∂Path.law b.D := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_)
          ((hI1.const_mul _).add hI2) hloc
        exact integral_nonneg fun y => mul_nonneg
          (Finset.prod_nonneg fun i _ => add_nonneg zero_le_one
            (div_nonneg (abs_nonneg _) hW.le)) (sq_nonneg _)
    _ = _ := by
        rw [integral_add (hI1.const_mul _) hI2, integral_const_mul]

private theorem band_width_pos (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    0 < SKSharp.UpperFlank.width (SKSharp.radius D.N) (D.ρ / SKUpper.hardStart D.N) := by
  have hN0 : (0:ℕ) < D.N := by omega
  have hr : 0 < SKSharp.radius D.N := SKSharp.radius_pos hN0
  have hH0 : 0 < SKUpper.hardStart D.N := by
    unfold SKUpper.hardStart SKUpper.endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN0) _) 2
  have hA0 : 0 < D.ρ / SKUpper.hardStart D.N := div_pos hρ hH0
  unfold SKSharp.UpperFlank.width
  exact mul_pos hr (Real.rpow_pos_of_pos hA0 _)

private theorem rate_ge (m : ℕ) : (2:ℝ) ^ (2*(m+2)+1) ≤ rate 5 m := by
  unfold rate
  apply pow_le_pow_right₀ (by norm_num)
  nlinarith

public theorem TwigRemove : SKSharp.Twig.RemoveStatement := by
  refine ⟨5, ?_⟩
  intro f b Z _ a s _
  have hN : 2 ≤ b.D.N := by
    have h2 : b.D.N = b.row + 1 := b.hN
    have h1 := b.hr
    omega
  have hρ : 0 < b.D.ρ := b.ht.1
  have hW : 0 < b.W := band_width_pos b.D hN hρ
  have hsp := s.span
  dsimp only at hsp
  unfold Remove
  filter_upwards [hsp] with z hz
  obtain ⟨hmono, -⟩ := hz
  have hle : ∀ i : Fin s.l, i ≤ s.last := fun i => by
    rw [Fin.le_def]
    change (i:ℕ) ≤ s.l - 1
    have := i.isLt
    omega
  have hτ : ∀ i, s.τ z i ≤ s.t z := fun i => hmono (hle i)
  intro K hK j
  have hKm : ∀ y, Measurable fun ω => (K ω).real {y} := fun y =>
    (hK.2.1 (s.t z) hτ y).mono (SKSharp.Path.pastLe hN hρ _) le_rfl
  have hxm : ∀ q, Measurable (Path.x b.D q) := fun q =>
    (SKSharp.Energy.x_past b.D hN hρ q).mono (SKSharp.Path.pastLe hN hρ _) le_rfl
  have hvm : Measurable (dx s z) := (hxm _).sub (hxm _)
  have hv2 : ∀ ω, ‖dx s z ω‖ ≤ 2 := fun ω => by
    have h := norm_sub_le (Path.x b.D (s.p' z) ω) (Path.x b.D (s.p z) ω)
    linarith [Path.meanNorm b.D (s.p' z) ω, Path.meanNorm b.D (s.p z) ω]
  have hmain := kernel_bound b hN hρ s.hl s.e (s.τ z) hW K hK j (dx s z) hvm hv2 hKm
    (hxm _)
  have hcov := draw_directional_covariance b.D hρ (s.o z) (dx s z)
  have hcent : 0 ≤ centeredTerm s z := by
    unfold centeredTerm
    apply integral_nonneg_of_ae
    filter_upwards [hcov] with ω hω
    have hC : 0 ≤ Path.covarianceForm b.D (s.o z) (dx s z ω) ω := by
      rw [← hω]; exact integral_nonneg fun σ => sq_nonneg _
    have hψ : 0 ≤ psi s z ω := by
      unfold psi
      exact add_nonneg zero_le_one
        (Finset.sum_nonneg fun i _ => Path.sidePair_nonneg b.D _ _ _ ω)
    exact mul_nonneg hψ hC
  have hrate := mul_le_mul_of_nonneg_right (rate_ge s.m) hcent
  have heq1 : payDir s z K (rest s z j) =
      ∫ ω, ∫ y, Word b (s.τ z) y *
        removeDirSq b.D (s.τ z s.e.slot) j (dx s z) ω y ∂K ω ∂Path.law b.D := rfl
  have heq2 : centeredTerm s z =
      ∫ ω, (1 + ∑ i, Path.sidePair b.D (s.τ z i) b.W (2*(s.m+2)) ω) *
        Path.covarianceForm b.D (s.τ z s.e.slot) (dx s z ω) ω ∂Path.law b.D := rfl
  have heq3 : residualTerm s z K j =
      ∫ ω, ∫ y, ((Y b.D (s.τ z) s.e.slot y - (‖Path.x b.D (s.τ z s.e.slot) ω‖^2 -
        expectedSelfOverlap b.D (s.τ z s.e.slot)))/b.W)^2 *
          removeDirSq b.D (s.τ z s.e.slot) j (dx s z) ω y ∂K ω ∂Path.law b.D := rfl
  rw [heq1, heq2, heq3]
  rw [heq2] at hrate
  linarith

end SKSharp.Short.Proofs
