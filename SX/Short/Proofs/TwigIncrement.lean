module
public import SX.Short.Statements.TwigCore
public import Direction
public import PathDraw
public import PathPartner

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace

private theorem wcd {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {F G W : Ω → ℝ} (hF : Integrable F P) (hG : Integrable G P)
    (hGm : StronglyMeasurable[m] G) (hW : StronglyMeasurable[m] W)
    {C : ℝ} (hWB : ∀ ω, ‖W ω‖ ≤ C) (hCE : P[F | m] =ᵐ[P] G) :
    (∫ ω, W ω * (F ω - G ω) ∂P) = 0 := by
  have hmW := (hW.mono hm).aestronglyMeasurable (μ := P)
  have hi : Integrable (W*(F-G)) P := (hF.sub hG).bdd_mul hmW (.of_forall hWB)
  have hCE' : P[F-G | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub hF hG m, hCE] with ω he hω
    rw [condExp_of_stronglyMeasurable hm hGm hG] at he
    change P[F-G | m] ω = 0
    simp only [Pi.sub_apply] at he
    linarith only [he, hω]
  change (∫ ω, (W*(F-G)) ω ∂P) = 0
  rw [← integral_condExp hm]
  have h0 : P[W*(F-G) | m] =ᵐ[P] (fun _ => 0) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hW hi (hF.sub hG), hCE'] with ω hh hω
    simp only [Pi.mul_apply, hω, Pi.zero_apply, mul_zero] at hh
    exact hh
  rw [integral_congr_ae h0, integral_zero]

private theorem abs_triple_le {g a b G A B : ℝ} (hg : |g| ≤ G) (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hG : 0 ≤ G) (hA : 0 ≤ A) : |g * a * b| ≤ G * A * B := by
  rw [abs_mul, abs_mul]
  exact mul_le_mul (mul_le_mul hg ha (abs_nonneg _) hG) hb (abs_nonneg _) (mul_nonneg hG hA)

private theorem mul_int {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f g : Ω → ℝ} (hf : Measurable f) {C : ℝ} (hfb : ∀ ω, |f ω| ≤ C)
    (hg : Measurable g) {C' : ℝ} (hgb : ∀ ω, |g ω| ≤ C') :
    Integrable (fun ω => f ω * g ω) P := by
  refine Integrable.of_bound (hf.mul hg).aestronglyMeasurable (C * C') (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hfb ω) (hgb ω) (abs_nonneg _) ((abs_nonneg _).trans (hfb ω))

private theorem ip_bound (D : Trial) (σ : Configuration D.N) (s : Level) (ω : Path.Point D) :
    |⟪Path.unitSpin D σ, Path.x D s ω⟫_ℝ| ≤ 1 := by
  have h1 := abs_real_inner_le_norm (Path.unitSpin D σ) (Path.x D s ω)
  rw [Path.unitSpin_norm, one_mul] at h1
  exact h1.trans (Path.meanNorm D s ω)

private theorem proj_bound {l : ℕ} (D : Trial) (q s : Level) (j : Bool) (ω : Path.Point D)
    (y : SKSharp.Twig.Record D l) :
    |SKSharp.Twig.proj D q s j ω y| ≤ 2 + |expectedSelfOverlap D q| := by
  have h := abs_le.mp (ip_bound D (y.2 j) s ω)
  show |⟪Path.unitSpin D (y.2 j), Path.x D s ω⟫_ℝ - expectedSelfOverlap D q| ≤
    2 + |expectedSelfOverlap D q|
  rw [abs_le]
  constructor <;>
    linarith [h.1, h.2, le_abs_self (expectedSelfOverlap D q), neg_abs_le (expectedSelfOverlap D q)]

private theorem sig_bound (D : Trial) (σ : Configuration D.N) (s s' : Level) (ω : Path.Point D) :
    |⟪Path.unitSpin D σ, Path.x D s' ω - Path.x D s ω⟫_ℝ| ≤ 2 := by
  rw [inner_sub_right]
  have h1 := abs_le.mp (ip_bound D σ s' ω)
  have h2 := abs_le.mp (ip_bound D σ s ω)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private theorem incr_vanish {D : Trial}
    {F : Filtration Level (inferInstance : MeasurableSpace (Path.Point D))}
    (hF : ∀ q, F q = Path.past D q) (hM : Martingale (Path.x D) F (Path.law D))
    (σ : Configuration D.N) {p p' : Level} (hpp : p ≤ p')
    {W : Path.Point D → ℝ} (hW : Measurable[Path.past D p] W) {C : ℝ}
    (hWB : ∀ ω, ‖W ω‖ ≤ C) :
    ∫ ω, W ω * ⟪Path.unitSpin D σ, Path.x D p' ω - Path.x D p ω⟫_ℝ ∂Path.law D = 0 := by
  have hS : ∀ s, Measurable (Path.x D s) := fun s =>
    ((hM.stronglyMeasurable s).mono (F.le s)).measurable
  have hIm : ∀ s, Measurable (fun ω => ⟪Path.unitSpin D σ, Path.x D s ω⟫_ℝ) := fun s =>
    (innerSL ℝ (Path.unitSpin D σ)).continuous.measurable.comp (hS s)
  have hII : ∀ s, Integrable (fun ω => ⟪Path.unitSpin D σ, Path.x D s ω⟫_ℝ) (Path.law D) :=
    fun s => Integrable.of_bound (hIm s).aestronglyMeasurable 1
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact ip_bound D σ s ω)
  have hce : (Path.law D)[fun ω => ⟪Path.unitSpin D σ, Path.x D p' ω⟫_ℝ | F p] =ᵐ[Path.law D]
      fun ω => ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ := by
    have hh := (innerSL ℝ (Path.unitSpin D σ)).comp_condExp_comm (μ := Path.law D) (m := F p)
      (hM.integrable p')
    have e : (fun ω => ⟪Path.unitSpin D σ, Path.x D p' ω⟫_ℝ) =
        (innerSL ℝ (Path.unitSpin D σ)) ∘ Path.x D p' := rfl
    rw [e]
    filter_upwards [hh, hM.condExp_ae_eq hpp] with ω h1 h2
    simp only [Function.comp_apply] at h1
    rw [h2] at h1
    exact h1.symm
  have hGm : StronglyMeasurable[F p] (fun ω => ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ) :=
    ((innerSL ℝ (Path.unitSpin D σ)).continuous.measurable.comp
      (hM.stronglyMeasurable p).measurable).stronglyMeasurable
  have hWm : StronglyMeasurable[F p] W := by
    rw [hF p]; exact hW.stronglyMeasurable
  simp only [inner_sub_right]
  exact wcd (m := F p) (F.le p) (hII p') (hII p) hGm hWm hWB hce

private theorem sum_form {D : Trial} {l : ℕ}
    (K : Kernel (Path.Point D) (SKSharp.Twig.Record D l)) [IsMarkovKernel K]
    (hw : ∀ y, Measurable fun ω => (K ω).real {y})
    (Ψ : Path.Point D → SKSharp.Twig.Record D l → ℝ)
    (hΨ : ∀ y, Measurable fun ω => Ψ ω y) (hΨb : ∀ y, ∃ C : ℝ, ∀ ω, |Ψ ω y| ≤ C) :
    (∫ ω, ∫ y, Ψ ω y ∂K ω ∂Path.law D) =
      ∑ y, ∫ ω, (K ω).real {y} * Ψ ω y ∂Path.law D := by
  have hA : ∀ ω, (∫ y, Ψ ω y ∂K ω) = ∑ y, (K ω).real {y} * Ψ ω y := by
    intro ω
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
  have hI : ∀ y, Integrable (fun ω => (K ω).real {y} * Ψ ω y) (Path.law D) := by
    intro y
    obtain ⟨C, hC⟩ := hΨb y
    exact mul_int (P := Path.law D) (hw y) (C := 1)
      (fun ω => by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one) (hΨ y) hC
  calc (∫ ω, ∫ y, Ψ ω y ∂K ω ∂Path.law D)
      = ∫ ω, ∑ y, (K ω).real {y} * Ψ ω y ∂Path.law D :=
        integral_congr_ae (Filter.Eventually.of_forall hA)
    _ = ∑ y, ∫ ω, (K ω).real {y} * Ψ ω y ∂Path.law D :=
        integral_finsetSum _ (fun y _ => hI y)

private theorem increment_general {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {l : ℕ}
    (e : SKSharp.Twig.Arm l) (τ : Fin l → Level) (K : SKSharp.Twig.Weight D l)
    (hK : SKSharp.Twig.PastLaw D e τ K) (G : SKSharp.JointTest l D.N) (p p' : Level)
    (hp : ∀ i, τ i ≤ p) (hpp : p ≤ p') :
    (∫ ω, ∫ y, G (SKSharp.Twig.lifted y) * SKSharp.Twig.proj D (τ e.slot) p' false ω y *
        SKSharp.Twig.proj D (τ e.slot) p' true ω y ∂K ω ∂Path.law D) -
      (∫ ω, ∫ y, G (SKSharp.Twig.lifted y) * SKSharp.Twig.proj D (τ e.slot) p false ω y *
        SKSharp.Twig.proj D (τ e.slot) p true ω y ∂K ω ∂Path.law D) =
    ∫ ω, ∫ y, G (SKSharp.Twig.lifted y) *
        ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ *
        ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ ∂K ω ∂Path.law D := by
  have : IsMarkovKernel K := hK.1
  obtain ⟨F, hF, hM⟩ := Path.martingale hN hρ
  have hS : ∀ s, Measurable (Path.x D s) := fun s =>
    ((hM.stronglyMeasurable s).mono (F.le s)).measurable
  have hXp : Measurable[Path.past D p] (Path.x D p) := by
    rw [← hF p]; exact (hM.stronglyMeasurable p).measurable
  have hIm : ∀ (σ : Configuration D.N) (s : Level),
      Measurable (fun ω => ⟪Path.unitSpin D σ, Path.x D s ω⟫_ℝ) := fun σ s =>
    (innerSL ℝ (Path.unitSpin D σ)).continuous.measurable.comp (hS s)
  have hIpast : ∀ (σ : Configuration D.N),
      Measurable[Path.past D p] (fun ω => ⟪Path.unitSpin D σ, Path.x D p ω⟫_ℝ) := fun σ =>
    (innerSL ℝ (Path.unitSpin D σ)).continuous.measurable.comp hXp
  have hw : ∀ y, Measurable fun ω => (K ω).real {y} := fun y =>
    (hK.2.1 p hp y).mono (Path.pastLe hN hρ p) le_rfl
  have hwb : ∀ (y : SKSharp.Twig.Record D l) (ω : Path.Point D), |(K ω).real {y}| ≤ 1 :=
    fun y ω => by rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hpm : ∀ (s : Level) (y : SKSharp.Twig.Record D l) (j : Bool),
      Measurable fun ω => SKSharp.Twig.proj D (τ e.slot) s j ω y := fun s y j =>
    (hIm (y.2 j) s).sub measurable_const
  have hpb : ∀ (s : Level) (y : SKSharp.Twig.Record D l) (j : Bool) (ω : Path.Point D),
      |SKSharp.Twig.proj D (τ e.slot) s j ω y| ≤ 2 + |expectedSelfOverlap D (τ e.slot)| :=
    fun s y j ω => proj_bound D (τ e.slot) s j ω y
  have hσm : ∀ (σ : Configuration D.N) (s s' : Level),
      Measurable (fun ω => ⟪Path.unitSpin D σ, Path.x D s' ω - Path.x D s ω⟫_ℝ) := fun σ s s' =>
    (innerSL ℝ (Path.unitSpin D σ)).continuous.measurable.comp ((hS s').sub (hS s))
  have hΨm : ∀ (s : Level) (y : SKSharp.Twig.Record D l),
      Measurable fun ω => G (SKSharp.Twig.lifted y) * SKSharp.Twig.proj D (τ e.slot) s false ω y *
        SKSharp.Twig.proj D (τ e.slot) s true ω y := fun s y =>
    (measurable_const.mul (hpm s y false)).mul (hpm s y true)
  have hΨbP : ∀ (s : Level) (y : SKSharp.Twig.Record D l) (ω : Path.Point D),
      |G (SKSharp.Twig.lifted y) * SKSharp.Twig.proj D (τ e.slot) s false ω y *
        SKSharp.Twig.proj D (τ e.slot) s true ω y| ≤
        |G (SKSharp.Twig.lifted y)| * (2 + |expectedSelfOverlap D (τ e.slot)|) *
          (2 + |expectedSelfOverlap D (τ e.slot)|) := fun s y ω =>
    abs_triple_le le_rfl (hpb s y false ω) (hpb s y true ω) (abs_nonneg _) (by positivity)
  have hΨbE : ∀ (s : Level) (y : SKSharp.Twig.Record D l), ∃ C : ℝ, ∀ ω,
      |G (SKSharp.Twig.lifted y) * SKSharp.Twig.proj D (τ e.slot) s false ω y *
        SKSharp.Twig.proj D (τ e.slot) s true ω y| ≤ C := fun s y =>
    ⟨_, hΨbP s y⟩
  have hRm : ∀ y : SKSharp.Twig.Record D l,
      Measurable fun ω => G (SKSharp.Twig.lifted y) *
        ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ *
        ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ := fun y =>
    (measurable_const.mul (hσm (y.2 false) p p')).mul (hσm (y.2 true) p p')
  have hRbP : ∀ (y : SKSharp.Twig.Record D l) (ω : Path.Point D),
      |G (SKSharp.Twig.lifted y) *
        ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ *
        ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ| ≤
        |G (SKSharp.Twig.lifted y)| * 2 * 2 := fun y ω =>
    abs_triple_le le_rfl (sig_bound D (y.2 false) p p' ω)
      (sig_bound D (y.2 true) p p' ω) (abs_nonneg _) (by norm_num)
  have hRbE : ∀ y : SKSharp.Twig.Record D l, ∃ C : ℝ, ∀ ω,
      |G (SKSharp.Twig.lifted y) *
        ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ *
        ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ| ≤ C := fun y =>
    ⟨_, hRbP y⟩

  have hf : ∀ (y : SKSharp.Twig.Record D l) (j : Bool) (ω : Path.Point D),
      SKSharp.Twig.proj D (τ e.slot) p' j ω y = SKSharp.Twig.proj D (τ e.slot) p j ω y +
        ⟪Path.unitSpin D (y.2 j), Path.x D p' ω - Path.x D p ω⟫_ℝ := by
    intro y j ω
    show ⟪Path.unitSpin D (y.2 j), Path.x D p' ω⟫_ℝ - expectedSelfOverlap D (τ e.slot) =
      (⟪Path.unitSpin D (y.2 j), Path.x D p ω⟫_ℝ - expectedSelfOverlap D (τ e.slot)) +
        ⟪Path.unitSpin D (y.2 j), Path.x D p' ω - Path.x D p ω⟫_ℝ
    rw [inner_sub_right]
    ring
  have hsP' := sum_form K hw (fun ω y => G (SKSharp.Twig.lifted y) *
      SKSharp.Twig.proj D (τ e.slot) p' false ω y * SKSharp.Twig.proj D (τ e.slot) p' true ω y)
    (hΨm p') (hΨbE p')
  have hsP := sum_form K hw (fun ω y => G (SKSharp.Twig.lifted y) *
      SKSharp.Twig.proj D (τ e.slot) p false ω y * SKSharp.Twig.proj D (τ e.slot) p true ω y)
    (hΨm p) (hΨbE p)
  have hsR := sum_form K hw (fun ω y => G (SKSharp.Twig.lifted y) *
      ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ *
      ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ) hRm hRbE

  have hWp : ∀ (j : Bool) (y : SKSharp.Twig.Record D l),
      Measurable[Path.past D p] (fun ω => (K ω).real {y} * G (SKSharp.Twig.lifted y) *
        SKSharp.Twig.proj D (τ e.slot) p j ω y) := fun j y =>
    ((hK.2.1 p hp y).mul measurable_const).mul ((hIpast (y.2 j)).sub measurable_const)
  have hWBa : ∀ (j : Bool) (y : SKSharp.Twig.Record D l) (ω : Path.Point D),
      |(K ω).real {y} * G (SKSharp.Twig.lifted y) *
        SKSharp.Twig.proj D (τ e.slot) p j ω y| ≤
        1 * |G (SKSharp.Twig.lifted y)| * (2 + |expectedSelfOverlap D (τ e.slot)|) := fun j y ω =>
    abs_triple_le (hwb y ω) le_rfl (hpb p y j ω) zero_le_one (abs_nonneg _)
  have hWB : ∀ (j : Bool) (y : SKSharp.Twig.Record D l) (ω : Path.Point D),
      ‖(K ω).real {y} * G (SKSharp.Twig.lifted y) *
        SKSharp.Twig.proj D (τ e.slot) p j ω y‖ ≤
        1 * |G (SKSharp.Twig.lifted y)| * (2 + |expectedSelfOverlap D (τ e.slot)|) := fun j y ω => by
    rw [Real.norm_eq_abs]
    exact hWBa j y ω
  have hX1 : ∀ y : SKSharp.Twig.Record D l,
      ∫ ω, ((K ω).real {y} * G (SKSharp.Twig.lifted y) *
        SKSharp.Twig.proj D (τ e.slot) p false ω y) *
        ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ ∂Path.law D = 0 := fun y =>
    incr_vanish hF hM (y.2 true) hpp (hWp false y) (hWB false y)
  have hX2 : ∀ y : SKSharp.Twig.Record D l,
      ∫ ω, ((K ω).real {y} * G (SKSharp.Twig.lifted y) *
        SKSharp.Twig.proj D (τ e.slot) p true ω y) *
        ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ ∂Path.law D = 0 := fun y =>
    incr_vanish hF hM (y.2 false) hpp (hWp true y) (hWB true y)

  have hper : ∀ y : SKSharp.Twig.Record D l,
      (∫ ω, (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
          SKSharp.Twig.proj D (τ e.slot) p' false ω y * SKSharp.Twig.proj D (τ e.slot) p' true ω y)
        ∂Path.law D) -
      (∫ ω, (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
          SKSharp.Twig.proj D (τ e.slot) p false ω y * SKSharp.Twig.proj D (τ e.slot) p true ω y)
        ∂Path.law D) =
      ∫ ω, (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
          ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ *
          ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ) ∂Path.law D := by
    intro y
    have iP' := mul_int (P := Path.law D) (hw y) (hwb y) (hΨm p' y) (hΨbP p' y)
    have iP := mul_int (P := Path.law D) (hw y) (hwb y) (hΨm p y) (hΨbP p y)
    have iR := mul_int (P := Path.law D) (hw y) (hwb y) (hRm y) (hRbP y)
    have iX1 : Integrable (fun ω => ((K ω).real {y} * G (SKSharp.Twig.lifted y) *
        SKSharp.Twig.proj D (τ e.slot) p false ω y) *
          ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ) (Path.law D) :=
      mul_int (P := Path.law D) (((hw y).mul measurable_const).mul (hpm p y false))
        (hWBa false y) (hσm (y.2 true) p p') (sig_bound D (y.2 true) p p')
    have iX2 : Integrable (fun ω => ((K ω).real {y} * G (SKSharp.Twig.lifted y) *
        SKSharp.Twig.proj D (τ e.slot) p true ω y) *
          ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ) (Path.law D) :=
      mul_int (P := Path.law D) (((hw y).mul measurable_const).mul (hpm p y true))
        (hWBa true y) (hσm (y.2 false) p p') (sig_bound D (y.2 false) p p')
    have iX12 : Integrable (fun ω => ((K ω).real {y} * G (SKSharp.Twig.lifted y) *
        SKSharp.Twig.proj D (τ e.slot) p false ω y) *
          ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ +
        ((K ω).real {y} * G (SKSharp.Twig.lifted y) *
          SKSharp.Twig.proj D (τ e.slot) p true ω y) *
          ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ) (Path.law D) :=
      iX1.add iX2
    have hint : ∀ ω, (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
          SKSharp.Twig.proj D (τ e.slot) p' false ω y * SKSharp.Twig.proj D (τ e.slot) p' true ω y) -
        (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
          SKSharp.Twig.proj D (τ e.slot) p false ω y * SKSharp.Twig.proj D (τ e.slot) p true ω y) =
        (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
          ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ *
          ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ) +
        (((K ω).real {y} * G (SKSharp.Twig.lifted y) *
            SKSharp.Twig.proj D (τ e.slot) p false ω y) *
          ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ +
         ((K ω).real {y} * G (SKSharp.Twig.lifted y) *
            SKSharp.Twig.proj D (τ e.slot) p true ω y) *
          ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ) := by
      intro ω
      rw [hf y false ω, hf y true ω]
      ring
    calc (∫ ω, (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
              SKSharp.Twig.proj D (τ e.slot) p' false ω y *
              SKSharp.Twig.proj D (τ e.slot) p' true ω y) ∂Path.law D) -
          (∫ ω, (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
              SKSharp.Twig.proj D (τ e.slot) p false ω y *
              SKSharp.Twig.proj D (τ e.slot) p true ω y) ∂Path.law D)
        = ∫ ω, ((K ω).real {y} * (G (SKSharp.Twig.lifted y) *
              SKSharp.Twig.proj D (τ e.slot) p' false ω y *
              SKSharp.Twig.proj D (τ e.slot) p' true ω y) -
            (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
              SKSharp.Twig.proj D (τ e.slot) p false ω y *
              SKSharp.Twig.proj D (τ e.slot) p true ω y)) ∂Path.law D :=
          (integral_sub iP' iP).symm
      _ = ∫ ω, ((K ω).real {y} * (G (SKSharp.Twig.lifted y) *
              ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ *
              ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ) +
            ((((K ω).real {y} * G (SKSharp.Twig.lifted y) *
                SKSharp.Twig.proj D (τ e.slot) p false ω y) *
                ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ) +
              (((K ω).real {y} * G (SKSharp.Twig.lifted y) *
                SKSharp.Twig.proj D (τ e.slot) p true ω y) *
                ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ))) ∂Path.law D :=
          integral_congr_ae (Filter.Eventually.of_forall hint)
      _ = (∫ ω, (K ω).real {y} * (G (SKSharp.Twig.lifted y) *
              ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ *
              ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ) ∂Path.law D) +
          ((∫ ω, ((K ω).real {y} * G (SKSharp.Twig.lifted y) *
                SKSharp.Twig.proj D (τ e.slot) p false ω y) *
                ⟪Path.unitSpin D (y.2 true), Path.x D p' ω - Path.x D p ω⟫_ℝ ∂Path.law D) +
            (∫ ω, ((K ω).real {y} * G (SKSharp.Twig.lifted y) *
                SKSharp.Twig.proj D (τ e.slot) p true ω y) *
                ⟪Path.unitSpin D (y.2 false), Path.x D p' ω - Path.x D p ω⟫_ℝ ∂Path.law D)) := by
          rw [integral_add iR iX12, integral_add iX1 iX2]
      _ = _ := by rw [hX1 y, hX2 y, add_zero, add_zero]
  rw [hsP', hsP, hsR, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun y _ => hper y)

public theorem TwigIncrement : SKSharp.Twig.IncrementStatement := by
  intro f b l e τ K hK G p p' hp hpp
  have hN : 2 ≤ b.D.N := by
    have h : b.D.N = b.row + 1 := b.hN
    have h2 := b.hr
    omega
  exact increment_general hN b.ht.1 e τ K hK G p p' hp hpp

end SKSharp.Short.Proofs
