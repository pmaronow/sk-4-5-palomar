module
public import SX.Short.Statements.TwigShift
public import LowerConditionalSquare

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter
open SKUpper QuantitativePaper QuantitativeFollowup

private theorem prod_one_add_le (n N : ℕ) (hn : n ≤ N) (a : Fin n → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    ∏ i, (1 + a i) ≤ 2 ^ n * (1 + ∑ i, a i ^ N) := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, one_mul, Finset.sum_empty, add_zero]
    rfl
  · have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    set u : Fin n → ℝ := fun i => max 1 (a i) with hu
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ u Finset.univ_nonempty
    have hu1 : ∀ i, 1 ≤ u i := fun i => le_max_left _ _
    have hua : ∀ i, a i ≤ u i := fun i => le_max_right _ _
    have h1 : ∏ i, (1 + a i) ≤ ∏ i, (2 * u i) :=
      Finset.prod_le_prod₀ (fun i _ => by linarith [ha i])
        (fun i _ => by linarith [hu1 i, hua i])
    have h2 : ∏ i, (2 * u i) = 2 ^ n * ∏ i, u i := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h3 : ∏ i, u i ≤ ∏ _i : Fin n, u j :=
      Finset.prod_le_prod₀ (fun i _ => by linarith [hu1 i])
        (fun i _ => hj i (Finset.mem_univ i))
    have h4 : ∏ _i : Fin n, u j = u j ^ n := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h5 : u j ^ n ≤ u j ^ N := pow_le_pow_right₀ (hu1 j) hn
    have hujeq : u j = max 1 (a j) := rfl
    have h6 : u j ^ N ≤ 1 + a j ^ N := by
      rcases le_total 1 (a j) with h | h
      · rw [hujeq, show max 1 (a j) = a j from max_eq_right h]
        linarith [pow_nonneg (ha j) N]
      · rw [hujeq, show max 1 (a j) = 1 from max_eq_left h, one_pow]
        linarith [pow_nonneg (ha j) N]
    have h7 : 1 + a j ^ N ≤ 1 + ∑ i, a i ^ N := by
      have := Finset.single_le_sum (f := fun i => a i ^ N)
        (fun i _ => pow_nonneg (ha i) N) (Finset.mem_univ j)
      linarith
    have hpos2 : (0:ℝ) ≤ 2 ^ n := by positivity
    calc ∏ i, (1 + a i) ≤ ∏ i, (2 * u i) := h1
      _ = 2 ^ n * ∏ i, u i := h2
      _ ≤ 2 ^ n * (u j ^ n) := by
          apply mul_le_mul_of_nonneg_left _ hpos2
          exact h3.trans h4.le
      _ ≤ 2 ^ n * (u j ^ N) := mul_le_mul_of_nonneg_left h5 hpos2
      _ ≤ 2 ^ n * (1 + ∑ i, a i ^ N) :=
          mul_le_mul_of_nonneg_left (h6.trans h7) hpos2

private theorem pull_out {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X h : Ω → ℝ} (hX : Integrable X μ) (hh : StronglyMeasurable[m] h) (C : ℝ)
    (hC : ∀ ω, |h ω| ≤ C) :
    ∫ ω, h ω * X ω ∂μ = ∫ ω, h ω * (μ[X|m]) ω ∂μ := by
  have hbdd : Integrable (fun ω => h ω * X ω) μ := by
    refine hX.bdd_mul (c := C) ?_ ?_
    · exact (hh.mono hm).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hC ω
  have h1 : μ[fun ω => h ω * X ω|m] =ᵐ[μ] fun ω => h ω * (μ[X|m]) ω :=
    condExp_mul_of_stronglyMeasurable_left hh hbdd hX
  calc ∫ ω, h ω * X ω ∂μ = ∫ ω, (μ[fun ω => h ω * X ω|m]) ω ∂μ :=
        (integral_condExp hm).symm
    _ = ∫ ω, h ω * (μ[X|m]) ω ∂μ := integral_congr_ae h1

private theorem pair_pow_integral (D : SKUpper.Trial) (q : SKUpper.Level) (W : ℝ) (M : ℕ)
    (ν : Measure (Configuration D.N)) [IsProbabilityMeasure ν] :
    ∫ z, |(overlap D.N z.1 z.2 - expectedSelfOverlap D q) / W| ^ M ∂(ν.prod ν) =
      ∫ σ, ∫ τ, |(overlap D.N σ τ - expectedSelfOverlap D q) / W| ^ M ∂ν ∂ν := by
  exact integral_prod _ (Integrable.of_finite)

private theorem word_kernel_bound (D : SKUpper.Trial) {l : ℕ} (W : ℝ) (hW : 0 < W) (M : ℕ)
    (hlM : l ≤ M) (τ : Fin l → SKUpper.Level)
    (K : Kernel (SKSharp.Path.Point D) (SKSharp.Twig.Record D l)) [IsMarkovKernel K]
    (hK : ∀ᵐ ω ∂(SKSharp.Path.law D), ∀ i : Fin l,
      (K ω).map (fun y => (y.1 (i, false), y.1 (i, true))) =
        (SKSharp.Path.draw D (τ i) ω).prod (SKSharp.Path.draw D (τ i) ω)) :
    ∀ᵐ ω ∂(SKSharp.Path.law D), ∫ y, ∏ i, (1 + |SKSharp.Twig.Y D τ i y| / W) ∂(K ω) ≤
      2 ^ l * (1 + ∑ i, SKSharp.Path.sidePair D (τ i) W M ω) := by
  filter_upwards [hK] with ω hω
  have hsum_le : ∀ y, ∏ i, (1 + |SKSharp.Twig.Y D τ i y| / W) ≤
      2 ^ l * (1 + ∑ i, (|SKSharp.Twig.Y D τ i y| / W) ^ M) := fun y =>
    prod_one_add_le l M hlM (fun i => |SKSharp.Twig.Y D τ i y| / W)
      (fun i => div_nonneg (abs_nonneg _) hW.le)
  have hint : ∀ i : Fin l, ∫ y, (|SKSharp.Twig.Y D τ i y| / W) ^ M ∂(K ω) =
      SKSharp.Path.sidePair D (τ i) W M ω := by
    intro i
    let φ : SKSharp.Twig.Record D l → Configuration D.N × Configuration D.N :=
      fun y => (y.1 (i, false), y.1 (i, true))
    let G : Configuration D.N × Configuration D.N → ℝ :=
      fun z => |(overlap D.N z.1 z.2 - expectedSelfOverlap D (τ i)) / W| ^ M
    have hφ : Measurable φ := measurable_of_finite _
    have hG : Measurable G := measurable_of_finite _
    have hfun : (fun y : SKSharp.Twig.Record D l => (|SKSharp.Twig.Y D τ i y| / W) ^ M) =
        fun y => G (φ y) := by
      funext y
      simp only [G, φ, SKSharp.Twig.Y, abs_div, abs_of_pos hW]
    rw [hfun, ← integral_map (μ := K ω) hφ.aemeasurable hG.aestronglyMeasurable, hω i]
    exact pair_pow_integral D (τ i) W M (SKSharp.Path.draw D (τ i) ω)
  calc ∫ y, ∏ i, (1 + |SKSharp.Twig.Y D τ i y| / W) ∂(K ω)
      ≤ ∫ y, 2 ^ l * (1 + ∑ i, (|SKSharp.Twig.Y D τ i y| / W) ^ M) ∂(K ω) :=
        integral_mono Integrable.of_finite Integrable.of_finite hsum_le
    _ = 2 ^ l * (1 + ∑ i, ∫ y, (|SKSharp.Twig.Y D τ i y| / W) ^ M ∂(K ω)) := by
        rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
          integral_const, integral_finsetSum _ (fun i _ => Integrable.of_finite)]
        simp
    _ = 2 ^ l * (1 + ∑ i, SKSharp.Path.sidePair D (τ i) W M ω) := by
        simp only [hint]

private theorem spin_meas (D : SKUpper.Trial) :
    Measurable (SKSharp.Path.spin D) :=
  (measurable_of_finite (fun σ : Configuration D.N => (Real.sqrt (D.N:ℝ))⁻¹ • spinVector σ)).comp
    (measurable_snd.comp (SKSharp.Path.measurable_sample D))

private theorem integrable_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

private theorem law_prob (D : SKUpper.Trial) : IsProbabilityMeasure (SKSharp.Path.law D) := by
  unfold SKSharp.Path.law
  infer_instance

private theorem coord_condExp (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q : SKUpper.Level) (i : Fin D.N) :
    (SKSharp.Path.law D)[fun ω => SKSharp.Path.spin D ω i | SKSharp.Path.past D q] =ᵐ[SKSharp.Path.law D]
      fun ω => SKSharp.Path.x D q ω i := by
  have := law_prob D
  have hiV : Integrable (SKSharp.Path.spin D) (SKSharp.Path.law D) :=
    Integrable.of_bound (spin_meas D).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => (SKSharp.Path.spinNorm D ω).le)
  have h0 := (EuclideanSpace.proj i).comp_condExp_comm (m := SKSharp.Path.past D q)
    (μ := SKSharp.Path.law D) hiV
  filter_upwards [h0, SKSharp.Energy.spin_condExp D hN hρ q] with ω h0ω h1ω
  show (SKSharp.Path.law D)[(EuclideanSpace.proj i) ∘ SKSharp.Path.spin D | SKSharp.Path.past D q] ω
    = SKSharp.Path.x D q ω i
  rw [← h0ω]
  show ((SKSharp.Path.law D)[SKSharp.Path.spin D | SKSharp.Path.past D q] ω) i = _
  rw [h1ω]

private theorem abs_coord_le {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    |v i| ≤ ‖v‖ := by
  have h1 := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h1

private theorem orth_residual (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (q : SKUpper.Level) {h : SKSharp.Path.Point D → ℝ}
    (hh : Measurable[SKSharp.Path.past D q] h) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ω, |h ω| ≤ C)
    {u : SKSharp.Path.Point D → EuclideanSpace ℝ (Fin D.N)}
    (hu : Measurable[SKSharp.Path.past D q] u) (hu1 : ∀ ω, ‖u ω‖ ≤ 1) :
    ∫ ω, h ω * inner ℝ (u ω) (SKSharp.Path.residual D q ω) ∂(SKSharp.Path.law D) = 0 := by
  have := law_prob D
  have hmono : SKSharp.Path.past D q ≤ (inferInstance : MeasurableSpace (SKSharp.Path.Point D)) :=
    SKSharp.Path.pastLe hN hρ q
  have hmh : Measurable h := hh.mono hmono le_rfl
  have hmu : Measurable u := hu.mono hmono le_rfl
  have hxm : Measurable[SKSharp.Path.past D q] (SKSharp.Path.x D q) :=
    SKSharp.Path.x_past D hN hρ (le_refl q)
  have hmx : Measurable (SKSharp.Path.x D q) := hxm.mono hmono le_rfl
  have hspin_i : ∀ i : Fin D.N, Measurable (fun ω => SKSharp.Path.spin D ω i) := fun i =>
    (EuclideanSpace.proj i).continuous.measurable.comp (spin_meas D)
  have hx_i : ∀ i : Fin D.N, Measurable (fun ω => SKSharp.Path.x D q ω i) := fun i =>
    (EuclideanSpace.proj i).continuous.measurable.comp hmx
  have hu_i : ∀ i : Fin D.N, Measurable (fun ω => u ω i) := fun i =>
    (EuclideanSpace.proj i).continuous.measurable.comp hmu
  have hspin_le : ∀ (i : Fin D.N) (ω : SKSharp.Path.Point D), |SKSharp.Path.spin D ω i| ≤ 1 :=
    fun i ω => (abs_coord_le _ i).trans (SKSharp.Path.spinNorm D ω).le
  have hx_le : ∀ (i : Fin D.N) (ω : SKSharp.Path.Point D), |SKSharp.Path.x D q ω i| ≤ 1 :=
    fun i ω => (abs_coord_le _ i).trans (SKSharp.Path.meanNorm D q ω)
  have hu_le : ∀ (i : Fin D.N) (ω : SKSharp.Path.Point D), |u ω i| ≤ 1 :=
    fun i ω => (abs_coord_le _ i).trans (hu1 ω)
  have hexp : ∀ ω, h ω * inner ℝ (u ω) (SKSharp.Path.residual D q ω) =
      ∑ i, (h ω * u ω i) * (SKSharp.Path.spin D ω i - SKSharp.Path.x D q ω i) := by
    intro ω
    simp only [SKSharp.Path.residual, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply,
      conj_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hbd : ∀ (i : Fin D.N) (ω : SKSharp.Path.Point D),
      |h ω * u ω i| ≤ C := fun i ω => by
    rw [abs_mul]
    calc |h ω| * |u ω i| ≤ C * 1 := mul_le_mul (hC ω) (hu_le i ω) (abs_nonneg _) hC0
      _ = C := mul_one C
  have hkey : ∀ i : Fin D.N,
      ∫ ω, (h ω * u ω i) * (SKSharp.Path.spin D ω i - SKSharp.Path.x D q ω i)
        ∂(SKSharp.Path.law D) = 0 := by
    intro i
    have hf : Measurable[SKSharp.Path.past D q] (fun ω => h ω * u ω i) :=
      hh.mul ((EuclideanSpace.proj i).continuous.measurable.comp hu)
    have hsI : Integrable (fun ω => SKSharp.Path.spin D ω i) (SKSharp.Path.law D) :=
      integrable_bdd (hspin_i i) 1 (hspin_le i)
    have hpull : ∫ ω, (h ω * u ω i) * SKSharp.Path.spin D ω i ∂(SKSharp.Path.law D) =
        ∫ ω, (h ω * u ω i) * SKSharp.Path.x D q ω i ∂(SKSharp.Path.law D) := by
      have hp := pull_out (h := fun ω => h ω * u ω i) (X := fun ω => SKSharp.Path.spin D ω i)
        hmono hsI hf.stronglyMeasurable C (hbd i)
      rw [show (fun ω => (h ω * u ω i) * SKSharp.Path.spin D ω i) =
          fun ω => h ω * u ω i * SKSharp.Path.spin D ω i from rfl] at hp
      refine hp.trans (integral_congr_ae ?_)
      filter_upwards [coord_condExp D hN hρ q i] with ω hω
      simp only [hω]
    have hI1 : Integrable (fun ω => (h ω * u ω i) * SKSharp.Path.spin D ω i) (SKSharp.Path.law D) :=
      integrable_bdd ((hmh.mul (hu_i i)).mul (hspin_i i)) (C * 1) (fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hbd i ω) (hspin_le i ω) (abs_nonneg _) hC0)
    have hI2 : Integrable (fun ω => (h ω * u ω i) * SKSharp.Path.x D q ω i) (SKSharp.Path.law D) :=
      integrable_bdd ((hmh.mul (hu_i i)).mul (hx_i i)) (C * 1) (fun ω => by
        rw [abs_mul]
        exact mul_le_mul (hbd i ω) (hx_le i ω) (abs_nonneg _) hC0)
    calc ∫ ω, (h ω * u ω i) * (SKSharp.Path.spin D ω i - SKSharp.Path.x D q ω i)
          ∂(SKSharp.Path.law D)
        = ∫ ω, ((h ω * u ω i) * SKSharp.Path.spin D ω i -
            (h ω * u ω i) * SKSharp.Path.x D q ω i) ∂(SKSharp.Path.law D) :=
          integral_congr_ae (ae_of_all _ fun ω => mul_sub _ _ _)
      _ = ∫ ω, (h ω * u ω i) * SKSharp.Path.spin D ω i ∂(SKSharp.Path.law D) -
          ∫ ω, (h ω * u ω i) * SKSharp.Path.x D q ω i ∂(SKSharp.Path.law D) :=
          integral_sub hI1 hI2
      _ = 0 := by rw [hpull, sub_self]
  have hint : ∀ i : Fin D.N, Integrable (fun ω =>
      (h ω * u ω i) * (SKSharp.Path.spin D ω i - SKSharp.Path.x D q ω i))
      (SKSharp.Path.law D) := by
    intro i
    refine integrable_bdd ((hmh.mul (hu_i i)).mul ((hspin_i i).sub (hx_i i))) (C * 2) ?_
    intro ω
    rw [abs_mul]
    refine mul_le_mul (hbd i ω) ?_ (abs_nonneg _) hC0
    have := abs_sub (SKSharp.Path.spin D ω i) (SKSharp.Path.x D q ω i)
    linarith [hspin_le i ω, hx_le i ω]
  rw [integral_congr_ae (ae_of_all _ hexp), integral_finsetSum _ (fun i _ => hint i)]
  exact Finset.sum_eq_zero fun i _ => hkey i

private theorem past_mono (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {a b : SKUpper.Level} (hab : a ≤ b) :
    SKSharp.Path.past D a ≤ SKSharp.Path.past D b := by
  obtain ⟨F, hF, -⟩ := SKSharp.Path.martingale hN hρ
  rw [← hF a, ← hF b]
  exact F.mono hab

private theorem sq_add_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ψ A B : Ω → ℝ} {c a b : ℝ} (hc0 : 0 ≤ c) (ha0 : 0 ≤ a)
    (hb0 : 0 ≤ b) (hψm : Measurable ψ) (hAm : Measurable A) (hBm : Measurable B)
    (hψ0 : ∀ ω, 0 ≤ ψ ω) (hψc : ∀ ω, |ψ ω| ≤ c)
    (hAb : ∀ ω, |A ω| ≤ a) (hBb : ∀ ω, |B ω| ≤ b)
    (hcross : ∫ ω, ψ ω * A ω * B ω ∂μ = 0) :
    ∫ ω, ψ ω * A ω ^ 2 ∂μ ≤ ∫ ω, ψ ω * (A ω + B ω) ^ 2 ∂μ := by
  have hA2 : ∀ ω, |A ω ^ 2| ≤ a ^ 2 := fun ω => by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (A ω), hAb ω, sq_abs (A ω)]
  have hB2 : ∀ ω, |B ω ^ 2| ≤ b ^ 2 := fun ω => by
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (B ω), hBb ω, sq_abs (B ω)]
  have hiA : Integrable (fun ω => ψ ω * A ω ^ 2) μ :=
    integrable_bdd (hψm.mul (hAm.pow_const 2)) (c * a ^ 2) (fun ω => by
      rw [abs_mul]; exact mul_le_mul (hψc ω) (hA2 ω) (abs_nonneg _) hc0)
  have hiB : Integrable (fun ω => ψ ω * B ω ^ 2) μ :=
    integrable_bdd (hψm.mul (hBm.pow_const 2)) (c * b ^ 2) (fun ω => by
      rw [abs_mul]; exact mul_le_mul (hψc ω) (hB2 ω) (abs_nonneg _) hc0)
  have hiC : Integrable (fun ω => ψ ω * A ω * B ω) μ :=
    integrable_bdd ((hψm.mul hAm).mul hBm) (c * a * b) (fun ω => by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hψc ω) (hAb ω) (abs_nonneg _) hc0) (hBb ω) (abs_nonneg _)
        (mul_nonneg hc0 ha0))
  have eq : ∀ ω, ψ ω * (A ω + B ω) ^ 2 =
      (ψ ω * A ω ^ 2 + 2 * (ψ ω * A ω * B ω)) + ψ ω * B ω ^ 2 := fun ω => by ring
  have hiAC : Integrable (fun ω => ψ ω * A ω ^ 2 + 2 * (ψ ω * A ω * B ω)) μ :=
    hiA.add (hiC.const_mul 2)
  have hsplit : ∫ ω, ψ ω * (A ω + B ω) ^ 2 ∂μ =
      ∫ ω, ψ ω * A ω ^ 2 ∂μ + 2 * ∫ ω, ψ ω * A ω * B ω ∂μ + ∫ ω, ψ ω * B ω ^ 2 ∂μ := by
    rw [integral_congr_ae (ae_of_all _ eq), integral_add hiAC hiB,
      integral_add hiA (hiC.const_mul 2), integral_const_mul]
  have hnn : 0 ≤ ∫ ω, ψ ω * B ω ^ 2 ∂μ :=
    integral_nonneg fun ω => mul_nonneg (hψ0 ω) (sq_nonneg _)
  rw [hsplit, hcross]
  linarith

private theorem abs_mul_le' {x y c d : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ d) (hc : 0 ≤ c) :
    |x * y| ≤ c * d := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) hc

private theorem inner_bound {N : ℕ} (v w : EuclideanSpace ℝ (Fin N)) {a b : ℝ}
    (hv : ‖v‖ ≤ a) (hw : ‖w‖ ≤ b) (ha : 0 ≤ a) (_hb : 0 ≤ b) :
    |inner ℝ v w| ≤ a * b :=
  (abs_real_inner_le_norm v w).trans (mul_le_mul hv hw (norm_nonneg _) ha)

private theorem chain_core (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {t p p' : SKUpper.Level} (htp : t ≤ p) (hpp' : p ≤ p')
    {ψ : SKSharp.Path.Point D → ℝ} {c : ℝ} (hc0 : 0 ≤ c)
    (hψm : Measurable[SKSharp.Path.past D t] ψ) (hψ0 : ∀ ω, 0 ≤ ψ ω) (hψc : ∀ ω, |ψ ω| ≤ c) :
    ∫ ω, ψ ω * (inner ℝ (SKSharp.Path.x D t ω)
        (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2 ∂(SKSharp.Path.law D) ≤
      ∫ ω, ψ ω * SKSharp.Path.covarianceForm D t (SKSharp.Path.x D t ω) ω
        ∂(SKSharp.Path.law D) := by
  have := law_prob D
  have hmt_p : SKSharp.Path.past D t ≤ SKSharp.Path.past D p := past_mono D hN hρ htp
  have hmp_p' : SKSharp.Path.past D p ≤ SKSharp.Path.past D p' := past_mono D hN hρ hpp'
  have hmt_p' : SKSharp.Path.past D t ≤ SKSharp.Path.past D p' := hmt_p.trans hmp_p'
  have hamb := SKSharp.Path.pastLe hN hρ
  have hvt : Measurable[SKSharp.Path.past D t] (SKSharp.Path.x D t) :=
    SKSharp.Path.x_past D hN hρ (le_refl t)
  have hvp : Measurable[SKSharp.Path.past D p] (SKSharp.Path.x D t) :=
    SKSharp.Path.x_past D hN hρ htp
  have hvp' : Measurable[SKSharp.Path.past D p'] (SKSharp.Path.x D t) :=
    SKSharp.Path.x_past D hN hρ (htp.trans hpp')
  have hxp : Measurable[SKSharp.Path.past D p] (SKSharp.Path.x D p) :=
    SKSharp.Path.x_past D hN hρ (le_refl p)
  have hxp' : Measurable[SKSharp.Path.past D p'] (SKSharp.Path.x D p) :=
    SKSharp.Path.x_past D hN hρ hpp'
  have hxp'' : Measurable[SKSharp.Path.past D p'] (SKSharp.Path.x D p') :=
    SKSharp.Path.x_past D hN hρ (le_refl p')
  have hxtn : ∀ ω, ‖SKSharp.Path.x D t ω‖ ≤ 1 := fun ω => SKSharp.Path.meanNorm D t ω
  have hxn : ∀ (q : SKUpper.Level) ω, ‖SKSharp.Path.x D q ω‖ ≤ 1 :=
    fun q ω => SKSharp.Path.meanNorm D q ω
  have hres : ∀ (q : SKUpper.Level) ω, ‖SKSharp.Path.residual D q ω‖ ≤ 2 := fun q ω => by
    unfold SKSharp.Path.residual
    have h1 := norm_sub_le (SKSharp.Path.spin D ω) (SKSharp.Path.x D q ω)
    linarith [SKSharp.Path.spinNorm D ω, hxn q ω]
  have hdiff : ∀ (q q' : SKUpper.Level) ω, ‖SKSharp.Path.x D q' ω - SKSharp.Path.x D q ω‖ ≤ 2 :=
    fun q q' ω => by
      have h1 := norm_sub_le (SKSharp.Path.x D q' ω) (SKSharp.Path.x D q ω)
      linarith [hxn q' ω, hxn q ω]
  have hdec : ∀ ω, SKSharp.Path.residual D p ω =
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) + SKSharp.Path.residual D p' ω := fun ω => by
    unfold SKSharp.Path.residual; abel
  have hdect : ∀ ω, SKSharp.Path.residual D t ω =
      (SKSharp.Path.x D p ω - SKSharp.Path.x D t ω) + SKSharp.Path.residual D p ω := fun ω => by
    unfold SKSharp.Path.residual; abel

  have hψamb : Measurable ψ := hψm.mono (hamb t) le_rfl
  have hxt_amb : Measurable (SKSharp.Path.x D t) := hvt.mono (hamb t) le_rfl
  have hxp_amb : Measurable (SKSharp.Path.x D p) := hxp.mono (hamb p) le_rfl
  have hxp'_amb : Measurable (SKSharp.Path.x D p') := hxp''.mono (hamb p') le_rfl
  have hres_meas : ∀ q : SKUpper.Level, Measurable (SKSharp.Path.residual D q) := fun q =>
    (spin_meas D).sub ((SKSharp.Path.x_past D hN hρ (le_refl q)).mono (hamb q) le_rfl)
  have hA_amb : Measurable (fun ω => inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) :=
    hxt_amb.inner (hxp'_amb.sub hxp_amb)
  have hB_amb : Measurable (fun ω => inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.residual D p' ω)) :=
    hxt_amb.inner (hres_meas p')
  have hR_amb : Measurable (fun ω => inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.residual D p ω)) :=
    hxt_amb.inner (hres_meas p)
  have hg_amb : Measurable (fun ω => inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p ω - SKSharp.Path.x D t ω)) :=
    hxt_amb.inner (hxp_amb.sub hxt_amb)
  have hT_amb : Measurable (fun ω => inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.residual D t ω)) :=
    hxt_amb.inner (hres_meas t)

  have hA_le : ∀ ω, |inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)| ≤ 1 * 2 :=
    fun ω => inner_bound _ _ (hxtn ω) (hdiff p p' ω) zero_le_one zero_le_two
  have hB_le : ∀ ω, |inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p' ω)| ≤ 1 * 2 :=
    fun ω => inner_bound _ _ (hxtn ω) (hres p' ω) zero_le_one zero_le_two
  have hR_le : ∀ ω, |inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p ω)| ≤ 1 * 2 :=
    fun ω => inner_bound _ _ (hxtn ω) (hres p ω) zero_le_one zero_le_two
  have hg_le : ∀ ω, |inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p ω - SKSharp.Path.x D t ω)| ≤ 1 * 2 :=
    fun ω => inner_bound _ _ (hxtn ω) (hdiff t p ω) zero_le_one zero_le_two

  have hψA : Measurable[SKSharp.Path.past D p'] (fun ω => ψ ω * inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) :=
    (hψm.mono hmt_p' le_rfl).mul (hvp'.inner (hxp''.sub hxp'))
  have hcross1 : ∫ ω, ψ ω * inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) *
      inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p' ω)
      ∂(SKSharp.Path.law D) = 0 :=
    orth_residual D hN hρ p' hψA (mul_nonneg hc0 (by norm_num))
      (fun ω => abs_mul_le' (hψc ω) (hA_le ω) hc0) hvp' hxtn

  have hstep2 := sq_add_ge (μ := SKSharp.Path.law D) (ψ := ψ)
    (A := fun ω => inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω))
    (B := fun ω => inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p' ω))
    (c := c) (a := 1 * 2) (b := 1 * 2) hc0 (by norm_num) (by norm_num) hψamb hA_amb hB_amb
    hψ0 hψc hA_le hB_le hcross1
  have hAB : ∀ ω, inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) +
      inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p' ω) =
      inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p ω) := fun ω => by
    rw [hdec ω, inner_add_right]
  have hstep2' : ∫ ω, ψ ω * (inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2 ∂(SKSharp.Path.law D) ≤
      ∫ ω, ψ ω * (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p ω)) ^ 2
        ∂(SKSharp.Path.law D) := by
    refine hstep2.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_)))
    simp only [hAB ω]

  have hcross2 : ∫ ω, ψ ω * inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p ω) *
      inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.x D p ω - SKSharp.Path.x D t ω)
      ∂(SKSharp.Path.law D) = 0 := by
    have hψg : Measurable[SKSharp.Path.past D p] (fun ω => ψ ω *
        inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.x D p ω - SKSharp.Path.x D t ω)) :=
      (hψm.mono hmt_p le_rfl).mul (hvp.inner (hxp.sub hvp))
    have h2 := orth_residual D hN hρ p hψg (mul_nonneg hc0 (by norm_num))
      (fun ω => abs_mul_le' (hψc ω) (hg_le ω) hc0) hvp hxtn
    calc ∫ ω, ψ ω * inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p ω) *
          inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.x D p ω - SKSharp.Path.x D t ω)
          ∂(SKSharp.Path.law D)
        = ∫ ω, ψ ω * inner ℝ (SKSharp.Path.x D t ω)
            (SKSharp.Path.x D p ω - SKSharp.Path.x D t ω) *
            inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p ω)
            ∂(SKSharp.Path.law D) :=
          integral_congr_ae (ae_of_all _ fun ω => by ring)
      _ = 0 := h2
  have hstep3 := sq_add_ge (μ := SKSharp.Path.law D) (ψ := ψ)
    (A := fun ω => inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p ω))
    (B := fun ω => inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p ω - SKSharp.Path.x D t ω))
    (c := c) (a := 1 * 2) (b := 1 * 2) hc0 (by norm_num) (by norm_num) hψamb hR_amb hg_amb
    hψ0 hψc hR_le hg_le hcross2
  have hstep3' : ∫ ω, ψ ω * (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p ω)) ^ 2
      ∂(SKSharp.Path.law D) ≤
      ∫ ω, ψ ω * (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D t ω)) ^ 2
        ∂(SKSharp.Path.law D) := by
    refine hstep3.trans (le_of_eq (integral_congr_ae (ae_of_all _ fun ω => ?_)))
    simp only [hdect ω, inner_add_right]
    ring

  have hXint : Integrable (fun ω => inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.residual D t ω) ^ 2) (SKSharp.Path.law D) := by
    refine integrable_bdd (hT_amb.pow_const 2) 4 (fun ω => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := inner_bound (SKSharp.Path.x D t ω) (SKSharp.Path.residual D t ω) (hxtn ω)
      (hres t ω) zero_le_one zero_le_two
    nlinarith [abs_nonneg (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D t ω)),
      sq_abs (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D t ω))]
  have hpull := pull_out (μ := SKSharp.Path.law D) (hm := hamb t) hXint
    hψm.stronglyMeasurable c hψc
  have hcond := SKSharp.Path.condExp_projected_square hN hρ (V := SKSharp.Path.x D t) hvt hxtn
  have hcongr : ∫ ω, ψ ω * ((SKSharp.Path.law D)[fun ω => inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.residual D t ω) ^ 2 | SKSharp.Path.past D t]) ω ∂(SKSharp.Path.law D) =
      ∫ ω, ψ ω * SKSharp.Path.covarianceForm D t (SKSharp.Path.x D t ω) ω
        ∂(SKSharp.Path.law D) :=
    integral_congr_ae (by
      filter_upwards [hcond] with ω hω
      rw [hω])
  calc ∫ ω, ψ ω * (inner ℝ (SKSharp.Path.x D t ω)
        (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2 ∂(SKSharp.Path.law D)
      ≤ ∫ ω, ψ ω * (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D p ω)) ^ 2
          ∂(SKSharp.Path.law D) := hstep2'
    _ ≤ ∫ ω, ψ ω * (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.residual D t ω)) ^ 2
          ∂(SKSharp.Path.law D) := hstep3'
    _ = ∫ ω, ψ ω * ((SKSharp.Path.law D)[fun ω => inner ℝ (SKSharp.Path.x D t ω)
          (SKSharp.Path.residual D t ω) ^ 2 | SKSharp.Path.past D t]) ω ∂(SKSharp.Path.law D) := hpull
    _ = ∫ ω, ψ ω * SKSharp.Path.covarianceForm D t (SKSharp.Path.x D t ω) ω
          ∂(SKSharp.Path.law D) := hcongr

private theorem pair_meas (D : SKUpper.Trial) (q : SKUpper.Level) :
    Measurable (fun ω : SKSharp.Path.Point D => ((q : SKUpper.Level), ω)) :=
  measurable_const.prodMk measurable_id

private theorem V_le_four (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : SKUpper.Level) :
    ∀ᵐ ω ∂(SKSharp.Path.law D), SKSharp.Energy.V D q ω ≤ 4 := by
  have hb : ∀ᵐ z ∂(SKUpper.physicalLaw D), ∀ i j : Fin D.N,
      ‖spinCovariance D q z.1 i j‖ ≤ 2 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    exact SKSharp.Thermal.spinCovariance_entry_bound_ae D hN hρ q i j
  have hb' : ∀ᵐ ω ∂(SKSharp.Path.law D), ∀ i j : Fin D.N,
      ‖spinCovariance D q ω.1 i j‖ ≤ 2 := by
    unfold SKSharp.Path.law
    rw [Measure.ae_completion]
    exact hb
  filter_upwards [hb'] with ω hω
  rw [SKSharp.Energy.V_eq_sum]
  have hN0 : (0:ℝ) < D.N := by exact_mod_cast (show 0 < D.N by omega)
  have hterm : ∀ i j : Fin D.N,
      (SKSharp.Energy.covarianceMatrix D q ω i j) ^ 2 ≤ 4 / (D.N : ℝ) ^ 2 := by
    intro i j
    have h1 : SKSharp.Energy.covarianceMatrix D q ω i j =
        (D.N : ℝ)⁻¹ * spinCovariance D q ω.1 i j := rfl
    rw [h1]
    have h2 : |spinCovariance D q ω.1 i j| ≤ 2 := by
      have := hω i j
      rwa [Real.norm_eq_abs] at this
    have h3 : |(D.N : ℝ)⁻¹ * spinCovariance D q ω.1 i j| ≤ 2 / (D.N : ℝ) := by
      rw [abs_mul, abs_inv, abs_of_pos hN0, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hN0.le)
    calc ((D.N : ℝ)⁻¹ * spinCovariance D q ω.1 i j) ^ 2
        = |(D.N : ℝ)⁻¹ * spinCovariance D q ω.1 i j| ^ 2 := (sq_abs _).symm
      _ ≤ (2 / (D.N : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = 4 / (D.N : ℝ) ^ 2 := by ring
  calc ∑ i : Fin D.N, ∑ j : Fin D.N, (SKSharp.Energy.covarianceMatrix D q ω i j) ^ 2
      ≤ ∑ _i : Fin D.N, ∑ _j : Fin D.N, 4 / (D.N : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = 4 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

set_option maxHeartbeats 1000000 in
private theorem V_integrable (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : SKUpper.Level) :
    Integrable (fun ω => SKSharp.Energy.V D q ω) (SKSharp.Path.law D) := by
  have := law_prob D
  have hm : Measurable (fun ω : SKSharp.Path.Point D => SKSharp.Energy.V D q ω) :=
    Measurable.comp (g := fun z : SKUpper.Level × SKSharp.Path.Point D => SKSharp.Energy.V D z.1 z.2)
      (f := fun ω : SKSharp.Path.Point D => ((q : SKUpper.Level), ω))
      (SKSharp.Energy.measurable_V D hρ) (pair_meas D q)
  refine Integrable.of_bound hm.aestronglyMeasurable 4 ?_
  filter_upwards [V_le_four D hN hρ q] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (SKSharp.Energy.V_nonneg D q ω)]
  exact hω

private theorem band_W_pos {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) : 0 < b.W := by
  have hN : 0 < b.D.N := by
    have h1 : b.D.N = b.row + 1 := b.hN
    omega
  have hρ : 0 < b.D.ρ := b.ht.1
  have hNr : (0:ℝ) < (b.D.N : ℝ) := by exact_mod_cast hN
  have hr : 0 < b.r := SKSharp.radius_pos hN
  have hd : 0 < SKUpper.hardStart b.D.N := by
    unfold SKUpper.hardStart SKUpper.endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos hNr _) 2
  have hA : 0 < b.A := div_pos hρ hd
  show 0 < SKSharp.UpperFlank.width b.r b.A
  unfold SKSharp.UpperFlank.width
  exact mul_pos hr (Real.rpow_pos_of_pos hA _)

private noncomputable def psiW (D : SKUpper.Trial) {l : ℕ} (τ : Fin l → SKUpper.Level) (W : ℝ) (M : ℕ)
    (ω : SKSharp.Path.Point D) : ℝ :=
  1 + ∑ i, SKSharp.Path.sidePair D (τ i) W M ω

private theorem xmeas (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : SKUpper.Level) :
    Measurable (SKSharp.Path.x D q) :=
  (SKSharp.Path.x_past D hN hρ (le_refl q)).mono (SKSharp.Path.pastLe hN hρ q) le_rfl

set_option maxHeartbeats 1000000 in
private theorem axial_core (D : SKUpper.Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {W : ℝ} (hW : 0 < W) {m l : ℕ} (hl : l ≤ m + 2) {τ : Fin l → SKUpper.Level}
    {t p p' : SKUpper.Level} (htp : t ≤ p) (hpp' : p ≤ p') (hτt : ∀ i, τ i ≤ t)
    (K : Kernel (SKSharp.Path.Point D) (SKSharp.Twig.Record D l)) [IsMarkovKernel K]
    (hK : ∀ᵐ ω ∂(SKSharp.Path.law D), ∀ i : Fin l,
      (K ω).map (fun y => (y.1 (i, false), y.1 (i, true))) =
        (SKSharp.Path.draw D (τ i) ω).prod (SKSharp.Path.draw D (τ i) ω)) :
    ∫ ω, (∫ y, ∏ i, (1 + |SKSharp.Twig.Y D τ i y| / W) ∂(K ω)) *
        (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2
        ∂(SKSharp.Path.law D) ≤
      2 ^ l * ∫ ω, (1 + ∑ i, SKSharp.Path.sidePair D (τ i) W (2 * (m + 2)) ω) *
        SKSharp.Path.covarianceForm D t (SKSharp.Path.x D t ω) ω ∂(SKSharp.Path.law D) := by
  have := law_prob D
  have hlM : l ≤ 2 * (m + 2) := by omega
  have hψ0 : ∀ ω, 0 ≤ psiW D τ W (2 * (m + 2)) ω := fun ω =>
    add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => SKSharp.Path.sidePair_nonneg D _ W _ ω)
  obtain ⟨c, hc0, hψc0⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ ω, psiW D τ W (2 * (m + 2)) ω ≤ c :=
    ⟨1 + ∑ _i : Fin l, (2 / |W|) ^ (2 * (m + 2)), by positivity, fun ω => by
      unfold psiW
      have : ∑ i, SKSharp.Path.sidePair D (τ i) W (2 * (m + 2)) ω ≤
          ∑ _i : Fin l, (2 / |W|) ^ (2 * (m + 2)) :=
        Finset.sum_le_sum fun i _ => SKSharp.Path.sidePair_bound D _ W _ ω
      linarith⟩
  have hψabs : ∀ ω, |psiW D τ W (2 * (m + 2)) ω| ≤ c := fun ω => by
    rw [abs_of_nonneg (hψ0 ω)]
    exact hψc0 ω

  have hex : ∀ i : Fin l, ∃ g : SKSharp.Path.Point D → ℝ, Measurable[SKSharp.Path.past D t] g ∧
      SKSharp.Path.sidePair D (τ i) W (2 * (m + 2)) =ᵐ[SKSharp.Path.law D] g := by
    intro i
    exact ⟨_, ((stronglyMeasurable_condExp).mono (past_mono D hN hρ (hτt i))).measurable,
      SKSharp.Path.sidePair_cond hN hρ (τ i) W (2 * (m + 2))⟩
  choose g hgm hgeq using hex
  have hψ'm : Measurable[SKSharp.Path.past D t] (fun ω => 1 + ∑ i, g i ω) :=
    measurable_const.add (Finset.measurable_sum _ fun i _ => hgm i)
  have hall : ∀ᵐ ω ∂(SKSharp.Path.law D), ∀ i, SKSharp.Path.sidePair D (τ i) W (2 * (m + 2)) ω = g i ω :=
    ae_all_iff.2 fun i => hgeq i
  obtain ⟨ψ2, hψ2def⟩ : ∃ ψ2 : SKSharp.Path.Point D → ℝ,
      ψ2 = fun ω => min (max (1 + ∑ i, g i ω) 0) c := ⟨_, rfl⟩
  have hψ2m : Measurable[SKSharp.Path.past D t] ψ2 := by
    rw [hψ2def]
    exact (hψ'm.max measurable_const).min measurable_const
  have hψ2_0 : ∀ ω, 0 ≤ ψ2 ω := fun ω => by
    rw [hψ2def]
    exact le_min (le_max_right _ _) hc0
  have hψ2_c : ∀ ω, |ψ2 ω| ≤ c := fun ω => by
    rw [abs_of_nonneg (hψ2_0 ω), hψ2def]
    exact min_le_right _ _
  have hψ2_eq : ∀ᵐ ω ∂(SKSharp.Path.law D), ψ2 ω = psiW D τ W (2 * (m + 2)) ω := by
    filter_upwards [hall] with ω hω
    have hs : 1 + ∑ i, g i ω = psiW D τ W (2 * (m + 2)) ω := by
      unfold psiW
      congr 1
      exact Finset.sum_congr rfl fun i _ => (hω i).symm
    rw [hψ2def]
    show min (max (1 + ∑ i, g i ω) 0) c = _
    rw [hs, max_eq_left (hψ0 ω), min_eq_left (hψc0 ω)]

  have hchain := chain_core D hN hρ htp hpp' hc0 hψ2m hψ2_0 hψ2_c

  have hword : ∀ᵐ ω ∂(SKSharp.Path.law D),
      (∫ y, ∏ i, (1 + |SKSharp.Twig.Y D τ i y| / W) ∂(K ω)) ≤ 2 ^ l * ψ2 ω := by
    filter_upwards [word_kernel_bound D W hW (2 * (m + 2)) hlM τ K hK, hψ2_eq] with ω hω1 hω2
    rw [hω2]
    exact hω1
  have hWn : ∀ ω, 0 ≤ ∫ y, ∏ i, (1 + |SKSharp.Twig.Y D τ i y| / W) ∂(K ω) := fun ω =>
    integral_nonneg fun y => Finset.prod_nonneg fun i _ =>
      add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hW.le)
  have hA_meas : Measurable (fun ω => inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) :=
    (xmeas D hN hρ t).inner ((xmeas D hN hρ p').sub (xmeas D hN hρ p))
  have hA2 : ∀ ω, inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) ^ 2 ≤ 4 := fun ω => by
    have hd : ‖SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω‖ ≤ 2 := by
      have h1 := norm_sub_le (SKSharp.Path.x D p' ω) (SKSharp.Path.x D p ω)
      linarith [SKSharp.Path.meanNorm D p' ω, SKSharp.Path.meanNorm D p ω]
    have h := inner_bound (SKSharp.Path.x D t ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)
      (SKSharp.Path.meanNorm D t ω) hd zero_le_one zero_le_two
    nlinarith [abs_nonneg (inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)),
      sq_abs (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω))]
  have hψ2amb : Measurable ψ2 := hψ2m.mono (SKSharp.Path.pastLe hN hρ t) le_rfl
  have hgi : Integrable (fun ω => 2 ^ l * ψ2 ω * (inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2) (SKSharp.Path.law D) := by
    refine integrable_bdd (((measurable_const.mul hψ2amb)).mul (hA_meas.pow_const 2))
      (2 ^ l * c * 4) (fun ω => ?_)
    have h1 : |2 ^ l * ψ2 ω| ≤ 2 ^ l * c := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ l)]
      exact mul_le_mul_of_nonneg_left (hψ2_c ω) (by positivity)
    have h2 : |inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) ^ 2| ≤ 4 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact hA2 ω
    calc |2 ^ l * ψ2 ω * (inner ℝ (SKSharp.Path.x D t ω)
          (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2|
        = |2 ^ l * ψ2 ω| * |inner ℝ (SKSharp.Path.x D t ω)
          (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω) ^ 2| := abs_mul _ _
      _ ≤ (2 ^ l * c) * 4 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = 2 ^ l * c * 4 := by ring
  have hmono := integral_mono_of_nonneg
    (f := fun ω => (∫ y, ∏ i, (1 + |SKSharp.Twig.Y D τ i y| / W) ∂(K ω)) *
      (inner ℝ (SKSharp.Path.x D t ω) (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2)
    (g := fun ω => 2 ^ l * ψ2 ω * (inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2)
    (Filter.Eventually.of_forall fun ω => mul_nonneg (hWn ω) (sq_nonneg _)) hgi
    (hword.mono fun ω hω => mul_le_mul_of_nonneg_right hω (sq_nonneg _))
  have hreassoc : ∫ ω, 2 ^ l * ψ2 ω * (inner ℝ (SKSharp.Path.x D t ω)
      (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2 ∂(SKSharp.Path.law D) =
      2 ^ l * ∫ ω, ψ2 ω * (inner ℝ (SKSharp.Path.x D t ω)
        (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2 ∂(SKSharp.Path.law D) := by
    rw [← integral_const_mul]
    congr 1
    funext ω
    ring
  have hfin : ∫ ω, ψ2 ω * SKSharp.Path.covarianceForm D t (SKSharp.Path.x D t ω) ω
      ∂(SKSharp.Path.law D) = ∫ ω, psiW D τ W (2 * (m + 2)) ω *
        SKSharp.Path.covarianceForm D t (SKSharp.Path.x D t ω) ω ∂(SKSharp.Path.law D) :=
    integral_congr_ae (hψ2_eq.mono fun ω hω => by simp only [hω])
  calc _ ≤ ∫ ω, 2 ^ l * ψ2 ω * (inner ℝ (SKSharp.Path.x D t ω)
          (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2 ∂(SKSharp.Path.law D) := hmono
    _ = 2 ^ l * ∫ ω, ψ2 ω * (inner ℝ (SKSharp.Path.x D t ω)
          (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)) ^ 2 ∂(SKSharp.Path.law D) := hreassoc
    _ ≤ 2 ^ l * ∫ ω, ψ2 ω * SKSharp.Path.covarianceForm D t (SKSharp.Path.x D t ω) ω
          ∂(SKSharp.Path.law D) :=
        mul_le_mul_of_nonneg_left hchain (by positivity)
    _ = _ := by rw [hfin]; rfl

private theorem psiW_meas (D : SKUpper.Trial) {l : ℕ} (τ : Fin l → SKUpper.Level) (W : ℝ)
    (M : ℕ) : Measurable (psiW D τ W M) := by
  unfold psiW
  refine measurable_const.add (Finset.measurable_sum _ fun i _ => ?_)
  exact Measurable.comp (g := fun z : SKUpper.Level × SKSharp.Path.Point D =>
      SKSharp.Path.sidePair D z.1 W M z.2)
    (f := fun ω : SKSharp.Path.Point D => ((τ i : SKUpper.Level), ω))
    (SKSharp.Path.sidePair_meas D W M) (pair_meas D (τ i))

private theorem psiW_bound (D : SKUpper.Trial) {l : ℕ} (τ : Fin l → SKUpper.Level) {W : ℝ}
    (M : ℕ) (ω : SKSharp.Path.Point D) :
    0 ≤ psiW D τ W M ω ∧ |psiW D τ W M ω| ≤ 1 + ∑ _i : Fin l, (2 / |W|) ^ M := by
  have h0 : 0 ≤ psiW D τ W M ω := add_nonneg zero_le_one
    (Finset.sum_nonneg fun i _ => SKSharp.Path.sidePair_nonneg D _ W _ ω)
  have hle : psiW D τ W M ω ≤ 1 + ∑ _i : Fin l, (2 / |W|) ^ M := by
    unfold psiW
    have : ∑ i, SKSharp.Path.sidePair D (τ i) W M ω ≤ ∑ _i : Fin l, (2 / |W|) ^ M :=
      Finset.sum_le_sum fun i _ => SKSharp.Path.sidePair_bound D _ W _ ω
    linarith
  exact ⟨h0, by rw [abs_of_nonneg h0]; exact hle⟩

private theorem integrable_mul_bdd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} (hg : Integrable g μ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ ω, |f ω| ≤ C) : Integrable (fun ω => f ω * g ω) μ :=
  hg.bdd_mul (c := C) hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hC ω)

public theorem TwigAxial : SKSharp.Twig.AxialStatement := by
  refine ⟨2, fun f b Z _ a s hready => ?_⟩
  unfold SKSharp.Twig.Ready at hready
  obtain ⟨-, -, -, -, -, -, hae⟩ := hready
  have hN : 2 ≤ b.D.N := by
    have h1 : b.D.N = b.row + 1 := b.hN
    have h2 := b.hr
    omega
  have hρ : 0 < b.D.ρ := b.ht.1
  have hW : 0 < b.W := band_W_pos b
  unfold SKSharp.Twig.Axial
  filter_upwards [hae, s.span] with z hz hspan
  intro K hK
  obtain ⟨hMk, -, hKae⟩ := hK
  have : IsMarkovKernel K := hMk
  have hKpair : ∀ᵐ ω ∂(SKSharp.Path.law b.D), ∀ i : Fin s.l,
      (K ω).map (fun y => (y.1 (i, false), y.1 (i, true))) =
        (SKSharp.Path.draw b.D (s.τ z i) ω).prod (SKSharp.Path.draw b.D (s.τ z i) ω) :=
    hKae.mono fun ω hω => hω.2.1
  have hmono : Monotone (s.τ z) := hspan.1
  have hτt : ∀ i, s.τ z i ≤ s.t z := fun i =>
    hmono (show i ≤ s.last from Fin.le_def.mpr (by
      have := i.isLt
      show (i : ℕ) ≤ s.l - 1
      omega))
  have htp : s.t z ≤ s.p z := hz.2.2.1.le
  have hpp' : s.p z ≤ s.p' z := hz.2.1.le

  have hLHS : SKSharp.Twig.payDir s z K (SKSharp.Twig.along s z) =
      ∫ ω, (∫ y, SKSharp.Twig.Word b (s.τ z) y ∂(K ω)) *
        (inner ℝ (SKSharp.Path.x b.D (s.t z) ω)
          (SKSharp.Path.x b.D (s.p' z) ω - SKSharp.Path.x b.D (s.p z) ω)) ^ 2
        ∂(SKSharp.Path.law b.D) := by
    show ∫ ω, ∫ y, SKSharp.Twig.Word b (s.τ z) y *
        (inner ℝ (SKSharp.Path.x b.D (s.t z) ω)
          (SKSharp.Path.x b.D (s.p' z) ω - SKSharp.Path.x b.D (s.p z) ω)) ^ 2 ∂(K ω)
        ∂(SKSharp.Path.law b.D) = _
    exact integral_congr_ae (ae_of_all _ fun ω => integral_mul_const _ _)
  have hcore := axial_core b.D hN hρ hW s.hl htp hpp' hτt K hKpair

  have hvt : Measurable[SKSharp.Path.past b.D (s.t z)] (SKSharp.Path.x b.D (s.t z)) :=
    SKSharp.Path.x_past b.D hN hρ (le_refl _)
  have hxb : ∀ ω, ‖SKSharp.Path.x b.D (s.t z) ω‖ ≤ 1 := fun ω => SKSharp.Path.meanNorm b.D _ ω
  have hcond := SKSharp.Path.condExp_projected_square hN hρ (V := SKSharp.Path.x b.D (s.t z)) hvt hxb
  have hJint : Integrable (fun ω => SKSharp.Path.covarianceForm b.D (s.t z)
      (SKSharp.Path.x b.D (s.t z) ω) ω) (SKSharp.Path.law b.D) :=
    (integrable_condExp).congr hcond
  have hψm := psiW_meas b.D (s.τ z) b.W (2 * (s.m + 2))
  obtain ⟨C, hCψ⟩ : ∃ C : ℝ, ∀ ω, |psiW b.D (s.τ z) b.W (2 * (s.m + 2)) ω| ≤ C :=
    ⟨1 + ∑ _i : Fin s.l, (2 / |b.W|) ^ (2 * (s.m + 2)), fun ω => (psiW_bound b.D (s.τ z) _ ω).2⟩
  have hψJ := integrable_mul_bdd hJint hψm C hCψ
  have hψV := integrable_mul_bdd (V_integrable b.D hN hρ (s.t z)) hψm C hCψ
  have hEsplit : SKSharp.Twig.energy s z (s.t z) =
      ∫ ω, psiW b.D (s.τ z) b.W (2 * (s.m + 2)) ω *
          SKSharp.Path.covarianceForm b.D (s.t z) (SKSharp.Path.x b.D (s.t z) ω) ω ∂(SKSharp.Path.law b.D) +
        ∫ ω, psiW b.D (s.τ z) b.W (2 * (s.m + 2)) ω * SKSharp.Energy.V b.D (s.t z) ω
          ∂(SKSharp.Path.law b.D) := by
    rw [← integral_add hψJ hψV]
    exact integral_congr_ae (ae_of_all _ fun ω => by
      show psiW b.D (s.τ z) b.W (2 * (s.m + 2)) ω *
          (SKSharp.Path.covarianceForm b.D (s.t z) (SKSharp.Path.x b.D (s.t z) ω) ω +
            SKSharp.Energy.V b.D (s.t z) ω) = _
      ring)
  have hVnn : 0 ≤ ∫ ω, psiW b.D (s.τ z) b.W (2 * (s.m + 2)) ω * SKSharp.Energy.V b.D (s.t z) ω
      ∂(SKSharp.Path.law b.D) :=
    integral_nonneg fun ω => mul_nonneg (psiW_bound b.D (s.τ z) _ ω).1
      (SKSharp.Energy.V_nonneg b.D _ ω)
  have hEge : ∫ ω, psiW b.D (s.τ z) b.W (2 * (s.m + 2)) ω *
      SKSharp.Path.covarianceForm b.D (s.t z) (SKSharp.Path.x b.D (s.t z) ω) ω
        ∂(SKSharp.Path.law b.D) ≤ SKSharp.Twig.energy s z (s.t z) := by
    rw [hEsplit]
    linarith
  have hpay0 : 0 ≤ SKSharp.Twig.payDir s z K (SKSharp.Twig.along s z) := by
    rw [hLHS]
    exact integral_nonneg fun ω => mul_nonneg
      (integral_nonneg fun y => Finset.prod_nonneg fun i _ =>
        add_nonneg zero_le_one (div_nonneg (abs_nonneg _) hW.le))
      (sq_nonneg _)
  have hcore' : SKSharp.Twig.payDir s z K (SKSharp.Twig.along s z) ≤
      2 ^ s.l * ∫ ω, psiW b.D (s.τ z) b.W (2 * (s.m + 2)) ω *
        SKSharp.Path.covarianceForm b.D (s.t z) (SKSharp.Path.x b.D (s.t z) ω) ω
          ∂(SKSharp.Path.law b.D) := by
    rw [hLHS]
    exact hcore
  have hEJnn : 0 ≤ ∫ ω, psiW b.D (s.τ z) b.W (2 * (s.m + 2)) ω *
      SKSharp.Path.covarianceForm b.D (s.t z) (SKSharp.Path.x b.D (s.t z) ω) ω
        ∂(SKSharp.Path.law b.D) :=
    (mul_nonneg_iff_of_pos_left (by positivity)).mp (le_trans hpay0 hcore')
  have hle : s.l ≤ 2 * (s.m + 1) ^ 2 := by
    have := s.hl
    nlinarith
  have hrate : (2:ℝ) ^ s.l ≤ (2:ℝ) ^ (2 * (s.m + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hle
  show SKSharp.Twig.payDir s z K (SKSharp.Twig.along s z) ≤
    (2:ℝ) ^ (2 * (s.m + 1) ^ 2) * SKSharp.Twig.energy s z (s.t z)
  calc SKSharp.Twig.payDir s z K (SKSharp.Twig.along s z)
      ≤ 2 ^ s.l * ∫ ω, psiW b.D (s.τ z) b.W (2 * (s.m + 2)) ω *
        SKSharp.Path.covarianceForm b.D (s.t z) (SKSharp.Path.x b.D (s.t z) ω) ω
          ∂(SKSharp.Path.law b.D) := hcore'
    _ ≤ 2 ^ s.l * SKSharp.Twig.energy s z (s.t z) :=
        mul_le_mul_of_nonneg_left (hEge) (by positivity)
    _ ≤ (2:ℝ) ^ (2 * (s.m + 1) ^ 2) * SKSharp.Twig.energy s z (s.t z) :=
        mul_le_mul_of_nonneg_right hrate (le_trans hEJnn hEge)

end SKSharp.Short.Proofs
