module
public import SX.Lower.Statements.Off
public import Curvature
public import ExactOrder
public import KTrialStability
public import EnergyTailClock
public import EnergyThermalSignedGeometry
public import ShortMixedEarlierDirect
public import EnergyRootConditional
public import EnergyThermalRank
public import SitesStemBudget
public import MovingWeight

namespace SKSharp.Lower.Proofs

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

private instance lawProb (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  unfold Path.law
  infer_instance

private noncomputable def pred (D : Trial) (u : Field D.N) (t : Level) (ω : Path.Point D) : ℝ :=
  ⟪u, Path.x D t ω⟫_ℝ

private lemma pred_meas {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Field D.N) (t : Level) :
    Measurable[Path.past D t] (pred D u t) :=
  (innerSL ℝ u).continuous.measurable.comp (Energy.x_past D hN hρ t)

private lemma pred_abs {D : Trial} (u : Field D.N) (hu : ‖u‖ ≤ 1) (t : Level) (ω : Path.Point D) :
    |pred D u t ω| ≤ 1 :=
  (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul hu (Path.meanNorm D t ω) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma pred_memLp {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Field D.N) (hu : ‖u‖ ≤ 1)
    (t : Level) : MemLp (pred D u t) ⊤ (Path.law D) :=
  MemLp.of_bound (((pred_meas hN hρ u t).mono (Path.pastLe hN hρ t) le_rfl).aestronglyMeasurable) 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (pred_abs u hu t ω))

private lemma orth {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {t t' : Level} (htt : t ≤ t')
    (u : Field D.N) (hu : ‖u‖ ≤ 1) {Y : Path.Point D → ℝ}
    (hY : StronglyMeasurable[Path.past D t] Y) (hYb : MemLp Y ⊤ (Path.law D)) :
    ∫ ω, Y ω * (pred D u t' ω - pred D u t ω) ∂Path.law D = 0 := by
  obtain ⟨F, hF, hM⟩ := Path.martingale (D := D) hN hρ
  let μ := Path.law D
  have hYF : StronglyMeasurable[F t] Y := by rw [hF t]; exact hY
  have hx (q : Level) : Integrable (Path.x D q) μ :=
    Integrable.of_bound (((hM.stronglyMeasurable q).mono (F.le q)).aestronglyMeasurable) 1
      (.of_forall (Path.meanNorm D q))
  have hp (q : Level) : Integrable (pred D u q) μ := (pred_memLp hN hρ u hu q).integrable le_top
  have hYp (q : Level) : Integrable (fun ω => Y ω * pred D u q ω) μ :=
    (Delay.bounded_mul hYb (pred_memLp hN hρ u hu q)).integrable le_top
  have hce : μ[pred D u t' | F t] =ᵐ[μ] pred D u t := by
    have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (m := F t) (innerSL ℝ)
      (f := fun _ => u) (g := Path.x D t') stronglyMeasurable_const (hp t') (hx t')
    filter_upwards [h1, hM.condExp_ae_eq htt] with ω h1 h2
    change μ[pred D u t'|F t] ω = innerSL ℝ u (μ[Path.x D t'|F t] ω) at h1
    rw [h1, h2]
    rfl
  have hmul : μ[fun ω => Y ω * pred D u t' ω | F t] =ᵐ[μ] fun ω => Y ω * pred D u t ω := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := F t) hYF (hYp t') (hp t'),
      hce] with ω h1 h2
    change μ[fun ω => Y ω * pred D u t' ω | F t] ω = Y ω * μ[pred D u t' | F t] ω at h1
    rw [h1, h2]
  have he : ∫ ω, Y ω * pred D u t' ω ∂μ = ∫ ω, Y ω * pred D u t ω ∂μ := by
    rw [← integral_condExp (F.le t) (f := fun ω => Y ω * pred D u t' ω)]
    exact integral_congr_ae hmul
  rw [show (fun ω => Y ω * (pred D u t' ω - pred D u t ω)) =
      fun ω => Y ω * pred D u t' ω - Y ω * pred D u t ω from funext fun ω => mul_sub _ _ _,
    integral_sub (hYp t') (hYp t), he, sub_self]

private lemma pyth {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {b p p' e : Level}
    (hbp : b ≤ p) (hpp : p ≤ p') (hpe : p' ≤ e) (u : Field D.N) (hu : ‖u‖ ≤ 1)
    {Y : Path.Point D → ℝ} (hY : StronglyMeasurable[Path.past D p] Y)
    (hYb : MemLp Y ⊤ (Path.law D)) (hY0 : ∀ ω, 0 ≤ Y ω) :
    ∫ ω, Y ω * (pred D u p' ω - pred D u p ω)^2 ∂Path.law D ≤
      ∫ ω, Y ω * (pred D u e ω - pred D u b ω)^2 ∂Path.law D := by
  let μ := Path.law D
  let A := fun ω => pred D u e ω - pred D u p' ω
  let B := fun ω => pred D u p' ω - pred D u p ω
  let C := fun ω => pred D u p ω - pred D u b ω
  have hm (q : Level) := pred_memLp hN hρ u hu q
  have hA : MemLp A ⊤ μ := (hm e).sub (hm p')
  have hB : MemLp B ⊤ μ := (hm p').sub (hm p)
  have hC : MemLp C ⊤ μ := (hm p).sub (hm b)
  have hmp (q : Level) (h : q ≤ p) : StronglyMeasurable[Path.past D p] (pred D u q) :=
    ((pred_meas hN hρ u q).mono (Path.pastMono D h) le_rfl).stronglyMeasurable
  have hmp' (q : Level) (h : q ≤ p') : StronglyMeasurable[Path.past D p'] (pred D u q) :=
    ((pred_meas hN hρ u q).mono (Path.pastMono D h) le_rfl).stronglyMeasurable
  have hYp' : StronglyMeasurable[Path.past D p'] Y := hY.mono (Path.pastMono D hpp)

  let Y₁ := fun ω => 2 * Y ω * (B ω + C ω)
  let Y₂ := fun ω => 2 * Y ω * C ω
  have hY₁ : StronglyMeasurable[Path.past D p'] Y₁ :=
    (hYp'.const_mul 2).mul (((hmp' p' le_rfl).sub (hmp' p hpp)).add
      ((hmp' p hpp).sub (hmp' b (hbp.trans hpp))))
  have hY₂ : StronglyMeasurable[Path.past D p] Y₂ :=
    (hY.const_mul 2).mul ((hmp p le_rfl).sub (hmp b hbp))
  have hY₁b : MemLp Y₁ ⊤ μ := Delay.bounded_mul (hYb.const_mul 2) (hB.add hC)
  have hY₂b : MemLp Y₂ ⊤ μ := Delay.bounded_mul (hYb.const_mul 2) hC
  have h₁ := orth hN hρ hpe u hu hY₁ hY₁b
  have h₂ := orth hN hρ hpp u hu hY₂ hY₂b
  have hI (f : Path.Point D → ℝ) (hf : MemLp f ⊤ μ) : Integrable f μ := hf.integrable le_top
  have iB : Integrable (fun ω => Y ω * B ω ^ 2) μ :=
    hI _ (Delay.bounded_mul hYb (Power.boundedPow hB 2))
  have iA : Integrable (fun ω => Y ω * A ω ^ 2) μ :=
    hI _ (Delay.bounded_mul hYb (Power.boundedPow hA 2))
  have iC : Integrable (fun ω => Y ω * C ω ^ 2) μ :=
    hI _ (Delay.bounded_mul hYb (Power.boundedPow hC 2))
  have i₁ : Integrable (fun ω => Y₁ ω * A ω) μ := hI _ (Delay.bounded_mul hY₁b hA)
  have i₂ : Integrable (fun ω => Y₂ ω * B ω) μ := hI _ (Delay.bounded_mul hY₂b hB)
  have hsplit : (fun ω => Y ω * (pred D u e ω - pred D u b ω)^2) =
      fun ω => Y ω * B ω ^ 2 + (Y ω * A ω ^ 2 + Y ω * C ω ^ 2) +
        (Y₁ ω * A ω + Y₂ ω * B ω) := by
    funext ω
    simp only [A, B, C, Y₁, Y₂]
    ring
  have i₃ : Integrable (fun ω => Y ω * B ω ^ 2 + (Y ω * A ω ^ 2 + Y ω * C ω ^ 2)) μ :=
    iB.add (iA.add iC)
  have i₄ : Integrable (fun ω => Y ω * A ω ^ 2 + Y ω * C ω ^ 2) μ := iA.add iC
  have i₅ : Integrable (fun ω => Y₁ ω * A ω + Y₂ ω * B ω) μ := i₁.add i₂
  rw [hsplit, integral_add i₃ i₅, integral_add iB i₄, integral_add i₁ i₂]
  change _ ≤ _ + _ + ((∫ ω, Y₁ ω * (pred D u e ω - pred D u p' ω) ∂μ) +
    ∫ ω, Y₂ ω * (pred D u p' ω - pred D u p ω) ∂μ)
  rw [h₁, h₂, add_zero, add_zero]
  have h0 : 0 ≤ ∫ ω, Y ω * A ω ^ 2 + Y ω * C ω ^ 2 ∂μ :=
    integral_nonneg fun ω => add_nonneg (mul_nonneg (hY0 ω) (sq_nonneg _))
      (mul_nonneg (hY0 ω) (sq_nonneg _))
  exact le_add_of_nonneg_right h0

private lemma inc_pred (D : Trial) (q p : Level) (ω : Path.Point D) (σ : Configuration D.N) :
    UpperFlank.terminalIncrement D q p (ω, σ) =
      pred D (Path.unitSpin D σ) p ω - pred D (Path.unitSpin D σ) q ω := by
  unfold UpperFlank.terminalIncrement pred
  rw [real_inner_comm, inner_sub_right]

private lemma fresh {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {z b p p' e : Level}
    (hzp : z ≤ p) (hbp : b ≤ p) (hpp : p ≤ p') (hpe : p' ≤ e)
    {W : Path.Point D → ℝ} (hW : StronglyMeasurable[Path.past D p] W)
    (hWb : MemLp W ⊤ (Path.law D)) (hW0 : ∀ ω, 0 ≤ W ω) :
    ∫ ω, W ω * Path.read D z (fun y => (UpperFlank.terminalIncrement D p p' y)^2) ω
        ∂Path.law D ≤
      ∫ ω, W ω * Path.read D z (fun y => (UpperFlank.terminalIncrement D b e y)^2) ω
        ∂Path.law D := by
  have hY (σ : Configuration D.N) :
      StronglyMeasurable[Path.past D p] (fun ω => W ω * Path.weight D z σ ω) :=
    hW.mul ((Path.weight_known hN hρ z σ).mono (Path.pastMono D hzp))
  have hYb (σ : Configuration D.N) :
      MemLp (fun ω => W ω * Path.weight D z σ ω) ⊤ (Path.law D) :=
    Delay.bounded_mul hWb (Path.weight_bound D z σ)
  have hY0 (σ : Configuration D.N) (ω : Path.Point D) : 0 ≤ W ω * Path.weight D z σ ω :=
    mul_nonneg (hW0 ω) (Path.weight_nonneg D z σ ω)
  have hexp (q q' : Level) :
      (fun ω => W ω * Path.read D z (fun y => (UpperFlank.terminalIncrement D q q' y)^2) ω) =
        fun ω => ∑ σ, (W ω * Path.weight D z σ ω) *
          (pred D (Path.unitSpin D σ) q' ω - pred D (Path.unitSpin D σ) q ω)^2 := by
    funext ω
    rw [Path.read_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [inc_pred]
    ring
  have hint (q q' : Level) (σ : Configuration D.N) :
      Integrable (fun ω => (W ω * Path.weight D z σ ω) *
        (pred D (Path.unitSpin D σ) q' ω - pred D (Path.unitSpin D σ) q ω)^2) (Path.law D) :=
    (Delay.bounded_mul (hYb σ) (Power.boundedPow
      ((pred_memLp hN hρ _ (Path.unitSpin_norm D σ).le q').sub
        (pred_memLp hN hρ _ (Path.unitSpin_norm D σ).le q)) 2)).integrable le_top
  rw [hexp, hexp, integral_finsetSum _ (fun σ _ => hint _ _ σ),
    integral_finsetSum _ (fun σ _ => hint _ _ σ)]
  exact Finset.sum_le_sum fun σ _ =>
    pyth hN hρ hbp hpp hpe _ (Path.unitSpin_norm D σ).le (hY σ) (hYb σ) (hY0 σ)

private lemma inc_sq_le (D : Trial) (q p : Level) (y : Path.Branch D) :
    (UpperFlank.terminalIncrement D q p y)^2 ≤ 4 := by
  obtain ⟨ω, σ⟩ := y
  rw [inc_pred]
  have h₁ := abs_le.mp (pred_abs (Path.unitSpin D σ) (Path.unitSpin_norm D σ).le p ω)
  have h₂ := abs_le.mp (pred_abs (Path.unitSpin D σ) (Path.unitSpin_norm D σ).le q ω)
  nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

private lemma inc_meas (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q p : Level) :
    Measurable (fun y : Path.Branch D => (UpperFlank.terminalIncrement D q p y)^2) := by
  have h : (fun y : Path.Branch D => (UpperFlank.terminalIncrement D q p y)^2) =
      fun y => (Path.partner D q y - Path.partner D p y)^2 :=
    funext fun y => by rw [UpperFlank.terminalIncrement_eq]
  rw [h]
  exact ((SKSharp.Energy.partner_measurable D q hN hρ).sub
    (SKSharp.Energy.partner_measurable D p hN hρ)).pow_const 2

private lemma read_mark {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (z b e : Level) :
    Delay.Mark (Path.law D)
      (Path.read D z (fun y => (UpperFlank.terminalIncrement D b e y)^2)) 4 := by
  have hf : Path.read D z (fun y => (UpperFlank.terminalIncrement D b e y)^2) =
      fun ω => ∑ σ, Path.weight D z σ ω * (UpperFlank.terminalIncrement D b e (ω, σ))^2 :=
    funext fun ω => Path.read_sum D z _ ω
  refine ⟨by norm_num, ?_, .of_forall fun ω => ⟨?_, ?_⟩⟩
  · rw [hf]
    refine (Finset.measurable_sum _ fun σ _ => ?_).aestronglyMeasurable
    exact ((Path.weight_known hN hρ z σ).measurable.mono (Path.pastLe hN hρ z) le_rfl).mul
      ((inc_meas D hN hρ b e).comp (measurable_id.prodMk measurable_const))
  · rw [hf]
    exact Finset.sum_nonneg fun σ _ => mul_nonneg (Path.weight_nonneg D z σ ω) (sq_nonneg _)
  · rw [hf]
    calc _ ≤ ∑ σ, Path.weight D z σ ω * 4 :=
          Finset.sum_le_sum fun σ _ =>
            mul_le_mul_of_nonneg_left (inc_sq_le D b e _) (Path.weight_nonneg D z σ ω)
      _ = 4 := by rw [← Finset.sum_mul, Path.weight_sum, one_mul]

private lemma read_integral {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (z b e : Level) :
    ∫ ω, Path.read D z (fun y => (UpperFlank.terminalIncrement D b e y)^2) ω ∂Path.law D =
      ∫ y, (UpperFlank.terminalIncrement D b e y)^2 ∂Path.branchLaw D z := by
  have : IsProbabilityMeasure (Path.branchLaw D z) := by unfold Path.branchLaw; infer_instance
  have hi : Integrable (fun y : Path.Branch D => (UpperFlank.terminalIncrement D b e y)^2)
      (Path.branchLaw D z) :=
    Integrable.of_bound (inc_meas D hN hρ b e).aestronglyMeasurable 4 (.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact inc_sq_le D b e y)
  rw [Measure.integral_compProd hi]
  rfl

private lemma inc_split {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (z q p : Level) :
    ∫ y, (UpperFlank.terminalIncrement D q p y)^2 ∂Path.branchLaw D z ≤
      2 * (∫ y, (Path.partner D q y)^2 ∂Path.branchLaw D z) +
        2 * ∫ y, (Path.partner D p y)^2 ∂Path.branchLaw D z := by
  have : IsProbabilityMeasure (Path.branchLaw D z) := by unfold Path.branchLaw; infer_instance
  have hi (s : Level) : Integrable (fun y => (Path.partner D s y)^2) (Path.branchLaw D z) := by
    apply Integrable.of_bound
      ((SKSharp.Energy.partner_measurable D s hN hρ).pow_const 2).aestronglyMeasurable 4
    refine .of_forall fun y => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (SKSharp.Energy.partner_abs_le D s y) 2).trans_eq
      (by norm_num)
  have hj : Integrable (fun y => 2 * (Path.partner D q y)^2 + 2 * (Path.partner D p y)^2)
      (Path.branchLaw D z) := ((hi q).const_mul 2).add ((hi p).const_mul 2)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hj
    (.of_forall fun y => ?_)).trans ?_
  · change (UpperFlank.terminalIncrement D q p y)^2 ≤ _
    rw [UpperFlank.terminalIncrement_eq]
    nlinarith [sq_nonneg (Path.partner D q y + Path.partner D p y)]
  · rw [integral_add ((hi q).const_mul 2) ((hi p).const_mul 2), integral_const_mul,
      integral_const_mul]

private lemma shift_mono_aux {r : ℝ} (hr : 0 ≤ r) {i d : ℕ} (h : i ≤ d) :
    SKSharp.LowerFork.shift r i ≤ SKSharp.LowerFork.shift r d := by
  unfold SKSharp.LowerFork.shift
  have hexp : 32 * (i + 1) ^ 2 ≤ 32 * (d + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)
  have h2 : (2:ℝ) ^ (32 * (i + 1) ^ 2) ≤ (2:ℝ) ^ (32 * (d + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hr)

private lemma shift_nonneg_aux {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    0 ≤ SKSharp.LowerFork.shift r j := by
  unfold SKSharp.LowerFork.shift
  exact mul_nonneg (mul_nonneg (by norm_num) hr) (by positivity)

private lemma stage_window {r u W : ℝ} {j d : ℕ} (hr : 0 ≤ r) (hjd : j ≤ d)
    (h : SKSharp.Sides.Stage r j u W) :
    0 ≤ u ∧ u ≤ 2 * SKSharp.LowerFork.shift r d := by
  unfold SKSharp.Sides.Stage at h
  rcases h with ⟨hu, _⟩ | ⟨i, hi, hu, _⟩
  · subst hu
    exact ⟨le_rfl, by linarith [shift_nonneg_aux hr d]⟩
  · have hm := shift_mono_aux hr (hi.trans hjd)
    exact ⟨hu.1, hu.2.trans (by linarith)⟩

private lemma translated_val {u x : ℝ} (h : x + u ∈ Icc (0:ℝ) 1) :
    (SKSharp.LowerFork.translatedMark u x : ℝ) = x + u := by
  unfold SKSharp.LowerFork.translatedMark SKSharp.Path.level
  exact congrArg Subtype.val (projIcc_of_mem _ h)

private lemma div_clock_le {K G M r B : ℝ} (hM : 0 < M) (hMr : M * r ^ 3 = B)
    (hK : K ≤ G * B) : K / M ≤ G * r ^ 3 := by
  rw [div_le_iff₀ hM]
  have h : G * r ^ 3 * M = G * B := by rw [← hMr]; ring
  linarith

private lemma earlier_const {E M W B r : ℝ} (hW : 0 < W) (hM : 0 < M) (hr : 0 < r)
    (hMr : M * r ^ 3 = B) (hE : M * W ≤ E) :
    8640 / E ≤ (8640 / (B * W)) * r ^ 3 := by
  have hMW : 0 < M * W := mul_pos hM hW
  have h1 : 8640 / E ≤ 8640 / (M * W) := div_le_div_of_nonneg_left (by norm_num) hMW hE
  have hr3 : r ^ 3 ≠ 0 := pow_ne_zero 3 hr.ne'
  have h2 : 8640 / (M * W) = (8640 / (B * W)) * r ^ 3 := by
    rw [← hMr, div_mul_eq_mul_div, div_eq_div_iff hMW.ne'
      (mul_ne_zero (mul_ne_zero hM.ne' hr3) hW.ne')]
    ring
  linarith

private lemma offset_le {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P) (hr : 0 ≤ X.r)
    (w : SKSharp.History.Word) : X.offset w false ≤ X.offset w true := by
  cases w with
  | nil => exact le_rfl
  | cons a t =>
    simp only [SKSharp.Low.Sample.offset, ite_true, Bool.false_eq_true, ite_false]
    linarith [shift_nonneg_aux hr t.length]

private lemma price_le (n w G : ℕ) :
    SKSharp.Sides.price n w * 2 ^ G ≤ SKSharp.Sides.price n (w + G) := by
  unfold SKSharp.Sides.price
  rw [← pow_add]
  refine pow_le_pow_right₀ (by norm_num) ?_
  have h : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  nlinarith

public theorem OffFresh : SKSharp.Low.OffFreshStatement := by
  intro P g w
  obtain ⟨M₀, hm⟩ := SKSharp.shapeBound
  have ha0 : 0 < P.J.a := P.J.start
  have hac : P.J.a < P.J.c := P.J.width
  have hcq : P.J.c < P.J.q := P.J.interior
  have hq1 : P.J.q < 1 := P.J.top.2
  have hβ0 : 0 < P.β := by linarith [P.hβ]
  have hβ2 : 0 < P.β ^ 2 := pow_pos hβ0 2
  have hv0 : 0 < P.J.a / 2 := half_pos ha0
  have hv1 : P.J.a / 2 ≤ 1 := by linarith
  obtain ⟨A, C₁, d₁, Q₁, S₁, K₁, H₁, hA, hC₁, hd₁, hQ₁, hS₁, hK₁, hH₁, hE⟩ :=
    SKSharp.Energy.signedThermalData_eventually P.hβ P.J hm P.hA hv0 hv1
  have hWpos : 0 < P.β ^ 2 * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2)) :=
    mul_pos hβ2 (mul_pos (pow_pos (mul_pos hA hv0) 2) hv0)
  set K₀ := 8640 / (P.β ^ 2 * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2))) with hK₀
  have hK₀0 : 0 ≤ K₀ := div_nonneg (by norm_num) hWpos.le
  obtain ⟨G, hG⟩ := pow_unbounded_of_one_lt (4 * 2 ^ w + 4 * K₀ + 4 : ℝ)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨w + G, ?_⟩
  unfold SKSharp.Low.Along
  filter_upwards [hE] with b hEb
  filter_upwards [hEb] with n hEn
  intro X hXb hXn
  subst hXb
  subst hXn
  intro hGeo hCh hOW s hs
  have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr0 : 0 < X.r := SKSharp.radius_pos hn0
  have hrr : 0 ≤ X.r := hr0.le
  have hM0 : 0 < clockMass X.D.N X.D.β X.D.ρ := SKSharp.Energy.clockMass_pos X.D X.ht.1
  have hr5 : (X.n : ℝ) * X.r ^ 5 = 1 := by
    have h := SKSharp.radius_five X.n
    have hn : (X.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
    show (X.n : ℝ) * (SKSharp.radius X.n) ^ 5 = 1
    rw [h, mul_inv_cancel₀ hn]
  have hM : clockMass X.D.N X.D.β X.D.ρ * X.r ^ 3 = P.β ^ 2 := by
    unfold clockMass fieldSpeed
    rw [X.hN, X.hβ, X.hρ]
    show (X.n : ℝ) * (P.β ^ 2 * (X.r ^ 2)) * X.r ^ 3 = P.β ^ 2
    linear_combination P.β ^ 2 * hr5
  have hSTDf := hEn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small

  have hdep : SKSharp.Low.depth (SKSharp.Low.row s) ≤ X.d := by
    unfold SKSharp.Low.depth SKSharp.Low.row
    simp only [List.length_append, List.length_singleton]
    omega
  have hmark : ∀ x ∈ X.region, P.J.a ≤ (X.offEnd s false x : ℝ) := by
    intro x hx
    obtain ⟨h0, h1⟩ := stage_window hrr hdep ((hCh.stages _ hdep).2 false)
    obtain ⟨hz, -⟩ := hGeo.supp x hx (x + X.offset (SKSharp.Low.row s) false)
      ⟨by linarith, by linarith⟩
    have h01 : x + X.offset (SKSharp.Low.row s) false ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
    show P.J.a ≤ (SKSharp.LowerFork.translatedMark (X.offset (SKSharp.Low.row s) false) x : ℝ)
    rw [translated_val h01]
    exact hz.1.le
  have horder : ∀ x, X.offEnd s false x ≤ X.offEnd s true x := by
    intro x
    show SKSharp.LowerFork.translatedMark (X.offset (SKSharp.Low.row s) false) x ≤
      SKSharp.LowerFork.translatedMark (X.offset (SKSharp.Low.row s) true) x
    unfold SKSharp.LowerFork.translatedMark
    exact SKSharp.Path.level_mono (by linarith [offset_le X hrr (SKSharp.Low.row s)])

  have hearly : ∀ z p : Level, (z : ℝ) < P.J.a / 2 → P.J.a ≤ (p : ℝ) →
      (∫ y, (SKSharp.Path.partner X.D p y) ^ 2 ∂SKSharp.Path.branchLaw X.D z)
        ≤ K₀ * X.r ^ 3 := by
    intro z p hz hp
    let s : Level := ⟨P.J.a / 2, hv0.le, hv1⟩
    have hsv : (s : ℝ) = P.J.a / 2 := rfl
    have hzs : z ≤ s := by
      show (z : ℝ) ≤ (s : ℝ)
      rw [hsv]; exact hz.le
    have hsp : s < p := by
      show (s : ℝ) < (p : ℝ)
      rw [hsv]; linarith
    have h1 := SKSharp.Path.retainedExterior_prediction_delayed (D := X.D) hN2 X.ht.1 hzs hsp
    have hc : A * (P.J.a / 2) ≤ SKUpper.cdf X.D (P.J.a / 2) :=
      hSTDf.cdf (P.J.a / 2) ⟨by linarith, hv1⟩
    have hV : 0 ≤ A * (P.J.a / 2) := (mul_pos hA hv0).le
    have hEc := SKSharp.Energy.elapsedClock_lower X.D X.ht.1 hV s p hsp.le hc
    have hgap : P.J.a / 2 ≤ (p : ℝ) - (s : ℝ) := by rw [hsv]; linarith
    have hMV : 0 ≤ clockMass X.D.N X.D.β X.D.ρ * (A * (P.J.a / 2)) ^ 2 :=
      mul_nonneg hM0.le (sq_nonneg _)
    have hEb : clockMass X.D.N X.D.β X.D.ρ * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2))
        ≤ elapsedClock X.D s p := by
      have h3 := mul_le_mul_of_nonneg_left hgap hMV
      calc clockMass X.D.N X.D.β X.D.ρ * ((A * (P.J.a / 2)) ^ 2 * (P.J.a / 2))
          = clockMass X.D.N X.D.β X.D.ρ * (A * (P.J.a / 2)) ^ 2 * (P.J.a / 2) := by ring
        _ ≤ clockMass X.D.N X.D.β X.D.ρ * (A * (P.J.a / 2)) ^ 2 * ((p : ℝ) - (s : ℝ)) := h3
        _ ≤ elapsedClock X.D s p := hEc
    have hbound := earlier_const (E := elapsedClock X.D s p)
      (mul_pos (pow_pos (mul_pos hA hv0) 2) hv0) hM0 hr0 hM hEb
    exact h1.trans hbound

  obtain ⟨hW, hlist⟩ := hOW.list s hs
  set c := SKSharp.Sides.price s.length w with hc
  have hc0 : 0 ≤ c := by rw [hc]; unfold SKSharp.Sides.price; positivity
  let la : Level := ⟨P.J.a, ha0.le, by linarith⟩
  let e : Level := ⟨1, zero_le_one, le_rfl⟩
  have hle (q : Level) : q ≤ e := Subtype.coe_le_coe.mp q.2.2
  let base : Level → Level := fun z => if P.J.a / 2 ≤ (z : ℝ) then z else la
  let Z : Level → SKSharp.Path.Point X.D → ℝ := fun z =>
    SKSharp.Path.read X.D z (fun y => (SKSharp.UpperFlank.terminalIncrement X.D (base z) e y)^2)
  let band := SKSharp.Thermal.cutoffBand (P.J.a / 2)
  have hband : MeasurableSet band := measurableSet_le measurable_const measurable_subtype_coe
  let T : Level → ℝ := band.indicator (physicalThermalSquare X.D)
  have hT0 (z : Level) : 0 ≤ T z :=
    Set.indicator_nonneg (fun q _ => (SKSharp.Energy.physicalThermalSquare_mem X.D q).1) z
  have hEZ (z : Level) : ∫ ω, Z z ω ∂SKSharp.Path.law X.D ≤ 4 * T z + 4 * K₀ * X.r ^ 3 := by
    change ∫ ω, SKSharp.Path.read X.D z
      (fun y => (SKSharp.UpperFlank.terminalIncrement X.D (base z) e y)^2) ω
        ∂SKSharp.Path.law X.D ≤ _
    rw [read_integral hN2 hρ]
    have hK : 0 ≤ 4 * K₀ * X.r ^ 3 := by positivity
    by_cases hz : P.J.a / 2 ≤ (z : ℝ)
    · have hb : base z = z := by simp only [base, hz, ite_true]
      have hTz : T z = physicalThermalSquare X.D z :=
        Set.indicator_of_mem (show z ∈ band from hz) _
      rw [hb, hTz]
      exact (SKSharp.UpperFlank.terminalIncrement_thermal X.D hN2 hρ (hle z)).trans
        (le_add_of_nonneg_right hK)
    · have hb : base z = la := by simp only [base, hz, ite_false]
      rw [hb]
      have h₁ := hearly z la (lt_of_not_ge hz) le_rfl
      have h₂ := hearly z e (lt_of_not_ge hz) (show P.J.a ≤ 1 by linarith)
      have h₃ := inc_split hN2 hρ z la e
      linarith [hT0 z]
  let J : Level → ℝ := fun z => c * (4 * T z + 4 * K₀ * X.r ^ 3) + c * X.r ^ 3 * 4
  have : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  have hmass : (freeMeasure X.D).real univ ≤ 1 := SKSharp.Heat.Sites.free_le (D := X.D)
  have hTi : Integrable T (freeMeasure X.D) :=
    (SKSharp.Energy.physicalThermalSquare_integrable X.D hN2 hρ _).indicator hband
  have hJi : Integrable J (freeMeasure X.D) :=
    ((((hTi.const_mul 4).add (integrable_const _)).const_mul c)).add (integrable_const _)
  refine ⟨J, hJi, fun z => by have := hT0 z; positivity, ?_, fun z => ?_⟩
  ·
    have hTint : ∫ z, T z ∂freeMeasure X.D ≤ 2 ^ w * X.r ^ 3 := by
      rw [integral_indicator hband]
      exact hOW.tail
    have hm0 : 0 ≤ (freeMeasure X.D).real univ := measureReal_nonneg
    have hJ : ∫ z, J z ∂freeMeasure X.D =
        c * (4 * ∫ z, T z ∂freeMeasure X.D + (freeMeasure X.D).real univ * (4 * K₀ * X.r ^ 3)) +
          (freeMeasure X.D).real univ * (c * X.r ^ 3 * 4) := by
      have h₁ : Integrable (fun z => 4 * T z + 4 * K₀ * X.r ^ 3) (freeMeasure X.D) :=
        (hTi.const_mul 4).add (integrable_const _)
      have h₂ : Integrable (fun z => c * (4 * T z + 4 * K₀ * X.r ^ 3)) (freeMeasure X.D) :=
        h₁.const_mul c
      change ∫ z, c * (4 * T z + 4 * K₀ * X.r ^ 3) + c * X.r ^ 3 * 4 ∂freeMeasure X.D = _
      rw [integral_add h₂ (integrable_const _), integral_const_mul,
        integral_add (hTi.const_mul 4) (integrable_const _), integral_const_mul,
        integral_const, integral_const, smul_eq_mul, smul_eq_mul]
    have hr3 : 0 ≤ X.r ^ 3 := by positivity
    have hP := price_le s.length w G
    rw [← hc] at hP
    have hGr : (4 * 2 ^ w + 4 * K₀ + 4) * X.r ^ 3 ≤ 2 ^ G * X.r ^ 3 :=
      mul_le_mul_of_nonneg_right hG.le hr3
    have hA1 : (freeMeasure X.D).real univ * (4 * K₀ * X.r ^ 3) ≤ 4 * K₀ * X.r ^ 3 :=
      mul_le_of_le_one_left (by positivity) hmass
    have hA2 : (freeMeasure X.D).real univ * (c * X.r ^ 3 * 4) ≤ c * X.r ^ 3 * 4 :=
      mul_le_of_le_one_left (by positivity) hmass
    have hB : 4 * ∫ z, T z ∂freeMeasure X.D + (freeMeasure X.D).real univ * (4 * K₀ * X.r ^ 3)
        ≤ (4 * 2 ^ w + 4 * K₀) * X.r ^ 3 := by nlinarith
    rw [hJ]
    calc _ ≤ c * ((4 * 2 ^ w + 4 * K₀) * X.r ^ 3) + c * X.r ^ 3 * 4 :=
          add_le_add (mul_le_mul_of_nonneg_left hB hc0) hA2
      _ = c * ((4 * 2 ^ w + 4 * K₀ + 4) * X.r ^ 3) := by ring
      _ ≤ c * (2 ^ G * X.r ^ 3) := mul_le_mul_of_nonneg_left hGr hc0
      _ = (c * 2 ^ G) * X.r ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hP hr3
  ·
    have hmk := read_mark hN2 hρ z (base z) e
    have hfix := hW.fixed hmk
    refine (hfix.mono ?_).enlarge ?_
    · have hreg : ∀ᵐ x ∂X.χ, x ∈ X.region :=
        ae_restrict_mem (SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
      filter_upwards [hreg] with x hx
      have hW0 (ω : SKSharp.Path.Point X.D) : 0 ≤ X.offWeight s x ω := by
        unfold SKSharp.Low.Sample.offWeight SKSharp.jointSideAverage
        exact integral_nonneg fun _ => by positivity
      have hsq : (fun ω => Real.sqrt (X.offWeight s x ω) ^ 2 * Z z ω) =
          fun ω => X.offWeight s x ω * Z z ω :=
        funext fun ω => by rw [Real.sq_sqrt (hW0 ω)]
      change SKSharp.Low.Sample.offFresh X s z x ≤
        ∫ ω, Real.sqrt (X.offWeight s x ω) ^ 2 * Z z ω ∂SKSharp.Path.law X.D
      rw [hsq]
      obtain ⟨hWb, -, hHm, -⟩ := hlist x hx
      unfold SKSharp.Low.Sample.offFresh
      split_ifs with hzp
      · have hWm : StronglyMeasurable[SKSharp.Path.past X.D (X.offEnd s false x)]
            (X.offWeight s x) := by
          have h := hHm.pow 2
          convert h using 1
          funext ω
          simp only [Pi.pow_apply]
          rw [Real.sq_sqrt (hW0 ω)]
        have hbp : base z ≤ X.offEnd s false x := by
          by_cases hz : P.J.a / 2 ≤ (z : ℝ)
          · have hb : base z = z := by simp only [base, hz, ite_true]
            rw [hb]; exact hzp
          · have hb : base z = la := by simp only [base, hz, ite_false]
            rw [hb]; exact Subtype.coe_le_coe.mp (hmark x hx)
        exact fresh hN2 hρ hzp hbp (horder x) (hle _) hWm hWb hW0
      · exact integral_nonneg fun ω =>
          mul_nonneg (hW0 ω) (integral_nonneg fun _ => sq_nonneg _)
    · exact add_le_add (mul_le_mul_of_nonneg_left (hEZ z) hc0) le_rfl

end SKSharp.Lower.Proofs
