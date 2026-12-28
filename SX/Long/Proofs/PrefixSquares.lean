module
public import SX.Long.Statements.Fresh
import ShortThermalPairing
import LowerWindowScore
import ShortThermalPath

namespace SKSharp.Long.Proofs

open MeasureTheory SKUpper

private instance instFiniteFreeMeasure (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s

private lemma sq_comb_le (a b : ℝ) : (a - 2 * b) ^ 2 ≤ 2 * a ^ 2 + 8 * b ^ 2 := by
  nlinarith [sq_nonneg (a + 2 * b)]

private lemma pow_six_ge (t : ℝ) (ht : 64 ≤ t) : 2 * (16 * t) + 8 * t ^ 4 ≤ t ^ 6 := by
  have h0 : (0:ℝ) ≤ t := by linarith
  have h2 : (16:ℝ) ≤ t ^ 2 := by nlinarith
  have h4 : (0:ℝ) ≤ t ^ 4 := by positivity
  have h3 : (4:ℝ) ≤ t ^ 3 := by
    nlinarith [mul_nonneg h0 (show (0:ℝ) ≤ t ^ 2 - 1 by linarith)]
  have h5 : 4 * t ≤ t ^ 4 := by
    nlinarith [mul_nonneg h0 (show (0:ℝ) ≤ t ^ 3 - 4 by linarith)]
  nlinarith [mul_nonneg h4 (show (0:ℝ) ≤ t ^ 2 - 16 by linarith)]

private lemma pow_four_le_six (t : ℝ) (ht : 64 ≤ t) : t ^ 4 ≤ t ^ 6 := by
  have h0 : (0:ℝ) ≤ t ^ 4 := by positivity
  nlinarith [mul_nonneg h0 (show (0:ℝ) ≤ t ^ 2 - 1 by nlinarith)]

private lemma squares_mono {D : Trial} {A : Level → Path.Point D → ℝ} {a b : ℝ}
    (h : Squares D (freeMeasure D) A a) (hab : a ≤ b) :
    Squares D (freeMeasure D) A b := by
  intro ι _ S hS
  exact ⟨(h ι S hS).1, (h ι S hS).2.trans hab⟩

private lemma sum_combine {ι : Type} [Fintype ι] (a b c : ι → ℝ) (x y K : ℝ)
    (hx : ∑ j, a j ≤ x) (hy : ∑ j, b j ≤ y) (hab : ∀ j, c j ≤ 2 * a j + 8 * b j)
    (hK : 2 * x + 8 * y ≤ K) : ∑ j, c j ≤ K := by
  have h1 : ∑ j, c j ≤ ∑ j, (2 * a j + 8 * b j) := Finset.sum_le_sum fun j _ => hab j
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  linarith

private lemma planted_section (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ω : Path.Point D) :
    Measurable (fun q : Level => SKSharp.Thermal.planted D q ω) := by
  have hf : Measurable (fun q : Level => (q, ω)) := measurable_id.prodMk measurable_const
  have h := (SKSharp.Thermal.planted_joint_measurable D hN hρ).comp hf
  simpa only [Function.comp_def] using h

private lemma residual_section (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (ω : Path.Point D) :
    Measurable (fun q : Level => SKSharp.Thermal.longitudinalResidual D q ω) :=
  (SKSharp.Path.xi_cont D hN hρ ω).measurable

private lemma residual_joint (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    Measurable (fun z : Level × Path.Point D => SKSharp.Thermal.longitudinalResidual D z.1 z.2) :=
  measurable_uncurry_of_continuous_of_measurable
    (u := fun (q : Level) (ω : Path.Point D) => SKSharp.Thermal.longitudinalResidual D q ω)
    (fun ω => SKSharp.Path.xi_cont D hN hρ ω)
    (fun q => SKSharp.Thermal.directionMeasurable hN hρ q q)

private lemma centered_joint (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    Measurable (fun z : Level × Path.Point D => centeredSelf D z.1 z.2) := by
  have heq : (fun z : Level × Path.Point D => centeredSelf D z.1 z.2) =
      fun z => SKSharp.Thermal.planted D z.1 z.2 -
        2 * SKSharp.Thermal.longitudinalResidual D z.1 z.2 := by
    funext z
    linarith [SKSharp.Thermal.planted_eq_residual D z.1 z.2]
  rw [heq]
  exact (SKSharp.Thermal.planted_joint_measurable D hN hρ).sub ((residual_joint D hN hρ).const_mul 2)

private lemma centered_piece (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (S : Set Level) :
    Measurable (fun ω : Path.Point D => ∫ q in S, centeredSelf D q ω ∂freeMeasure D) :=
  (StronglyMeasurable.integral_prod_right' (ν := (freeMeasure D).restrict S)
    (f := fun z : Path.Point D × Level => centeredSelf D z.2 z.1)
    ((centered_joint D hN hρ).comp measurable_swap).stronglyMeasurable).measurable

private lemma centered_identity (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (ω : Path.Point D) (S : Set Level) :
    (∫ q in S, centeredSelf D q ω ∂freeMeasure D) =
      (∫ q in S, SKSharp.Thermal.planted D q ω ∂freeMeasure D) -
        2 * ∫ q in S, SKSharp.Thermal.longitudinalResidual D q ω ∂freeMeasure D := by
  have hp : Integrable (fun q : Level => SKSharp.Thermal.planted D q ω)
      ((freeMeasure D).restrict S) :=
    Integrable.of_bound (planted_section D hN hρ ω).aestronglyMeasurable 4
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs]
        exact SKSharp.Thermal.planted_abs_le D q ω)
  have hr : Integrable (fun q : Level => SKSharp.Thermal.longitudinalResidual D q ω)
      ((freeMeasure D).restrict S) :=
    Integrable.of_bound (residual_section D hN hρ ω).aestronglyMeasurable 2
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs]
        exact SKSharp.Thermal.directionBound D q q ω)
  have hc : (∫ q in S, centeredSelf D q ω ∂freeMeasure D) =
      ∫ q in S, (SKSharp.Thermal.planted D q ω -
        2 * SKSharp.Thermal.longitudinalResidual D q ω) ∂freeMeasure D :=
    integral_congr_ae (ae_of_all _ fun q => by
      linarith [SKSharp.Thermal.planted_eq_residual D q ω])
  rw [hc, integral_sub hp (hr.const_mul 2), integral_const_mul]

private lemma squares_centered (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (hm : 0 < mass D)
    (t : ℝ) (ht : 64 ≤ t)
    (hP : Squares D (freeMeasure D) (SKSharp.Thermal.planted D) (16 * t / mass D))
    (hR : Squares D (freeMeasure D) (SKSharp.Thermal.longitudinalResidual D)
      (t ^ 4 / mass D)) :
    Squares D (freeMeasure D) (fun y ω => centeredSelf D y ω) (t ^ 6 / mass D) := by
  intro ι _ S hS
  show (∀ j : ι, Integrable (fun ω : Path.Point D =>
      (∫ q in S j, centeredSelf D q ω ∂freeMeasure D) ^ 2) (Path.law D)) ∧
    (∑ j : ι, ∫ ω : Path.Point D,
      (∫ q in S j, centeredSelf D q ω ∂freeMeasure D) ^ 2 ∂Path.law D) ≤ t ^ 6 / mass D
  have hPi := hP ι S hS
  have hRi := hR ι S hS
  have hbd : ∀ j : ι, ∀ ω : Path.Point D,
      (∫ q in S j, centeredSelf D q ω ∂freeMeasure D) ^ 2 ≤
        2 * (∫ q in S j, SKSharp.Thermal.planted D q ω ∂freeMeasure D) ^ 2 +
          8 * (∫ q in S j, SKSharp.Thermal.longitudinalResidual D q ω ∂freeMeasure D) ^ 2 := by
    intro j ω
    rw [centered_identity D hN hρ ω (S j)]
    exact sq_comb_le _ _
  have hg : ∀ j : ι, Integrable (fun ω : Path.Point D =>
      2 * (∫ q in S j, SKSharp.Thermal.planted D q ω ∂freeMeasure D) ^ 2 +
        8 * (∫ q in S j, SKSharp.Thermal.longitudinalResidual D q ω ∂freeMeasure D) ^ 2)
      (Path.law D) :=
    fun j => ((hPi.1 j).const_mul 2).add ((hRi.1 j).const_mul 8)
  have hIc : ∀ j : ι, Integrable (fun ω : Path.Point D =>
      (∫ q in S j, centeredSelf D q ω ∂freeMeasure D) ^ 2) (Path.law D) := by
    intro j
    refine Integrable.mono' (hg j)
      ((centered_piece D hN hρ (S j)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    show ‖(∫ q in S j, centeredSelf D q ω ∂freeMeasure D) ^ 2‖ ≤
      2 * (∫ q in S j, SKSharp.Thermal.planted D q ω ∂freeMeasure D) ^ 2 +
        8 * (∫ q in S j, SKSharp.Thermal.longitudinalResidual D q ω ∂freeMeasure D) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbd j ω
  have hterm : ∀ j : ι,
      (∫ ω : Path.Point D, (∫ q in S j, centeredSelf D q ω ∂freeMeasure D) ^ 2 ∂Path.law D) ≤
        2 * (∫ ω : Path.Point D,
            (∫ q in S j, SKSharp.Thermal.planted D q ω ∂freeMeasure D) ^ 2 ∂Path.law D) +
        8 * (∫ ω : Path.Point D,
            (∫ q in S j, SKSharp.Thermal.longitudinalResidual D q ω ∂freeMeasure D) ^ 2
              ∂Path.law D) := by
    intro j
    have e : (∫ ω : Path.Point D, (2 * (∫ q in S j, SKSharp.Thermal.planted D q ω ∂freeMeasure D) ^ 2 +
        8 * (∫ q in S j, SKSharp.Thermal.longitudinalResidual D q ω ∂freeMeasure D) ^ 2)
          ∂Path.law D) =
        2 * (∫ ω : Path.Point D,
            (∫ q in S j, SKSharp.Thermal.planted D q ω ∂freeMeasure D) ^ 2 ∂Path.law D) +
        8 * (∫ ω : Path.Point D,
            (∫ q in S j, SKSharp.Thermal.longitudinalResidual D q ω ∂freeMeasure D) ^ 2
              ∂Path.law D) := by
      rw [integral_add ((hPi.1 j).const_mul 2) ((hRi.1 j).const_mul 8),
        integral_const_mul, integral_const_mul]
    exact (integral_mono (hIc j) (hg j) (fun ω => hbd j ω)).trans e.le
  have key : 2 * (16 * t / mass D) + 8 * (t ^ 4 / mass D) ≤ t ^ 6 / mass D := by
    have e : 2 * (16 * t / mass D) + 8 * (t ^ 4 / mass D) =
        (2 * (16 * t) + 8 * t ^ 4) / mass D := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (pow_six_ge t ht) hm.le
  refine ⟨hIc, ?_⟩
  exact sum_combine
    (fun j : ι => ∫ ω : Path.Point D,
      (∫ q in S j, SKSharp.Thermal.planted D q ω ∂freeMeasure D) ^ 2 ∂Path.law D)
    (fun j : ι => ∫ ω : Path.Point D,
      (∫ q in S j, SKSharp.Thermal.longitudinalResidual D q ω ∂freeMeasure D) ^ 2 ∂Path.law D)
    (fun j : ι => ∫ ω : Path.Point D,
      (∫ q in S j, centeredSelf D q ω ∂freeMeasure D) ^ 2 ∂Path.law D)
    (16 * t / mass D) (t ^ 4 / mass D) (t ^ 6 / mass D) hPi.2 hRi.2 hterm key

public theorem PrefixSquares : SKSharp.Long.PrefixSquaresStatement := by
  intro hP hR D i t hB b
  obtain ⟨hN, -, hρ, -⟩ := hB.moment
  have hm : 0 < mass D := hB.pos
  have ht : 64 ≤ t := hB.large
  cases b with
  | false =>
    have hA : longFreshObservation D false = fun y ω => centeredSelf D y ω := by
      funext y ω
      simp [longFreshObservation]
    rw [hA]
    exact squares_centered D hN hρ hm t ht (hP D i t hB) (hR D i t hB)
  | true =>
    have hA : longFreshObservation D true = SKSharp.Thermal.longitudinalResidual D := by
      funext y ω
      simp [longFreshObservation]
    rw [hA]
    exact squares_mono (hR D i t hB) (div_le_div_of_nonneg_right (pow_four_le_six t ht) hm.le)

end SKSharp.Long.Proofs
