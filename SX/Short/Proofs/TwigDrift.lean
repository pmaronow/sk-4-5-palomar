module
public import SX.Short.Statements.TwigShift
import PathX
import PathJensen
import EnergyMixedRead
import ShortThermalPath
import UShortTrialVariance
import Release
import EnergyRootConditional
import LowerWindowScore
import Direction
import Maximum
import MovingResidual
import ScorePath
import URankRetained
import UEarlyLongRows
import UTrimmedCells

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace

namespace SKSharp.Short.Proofs
open SKSharp.Twig

set_option maxHeartbeats 400000

private theorem fluct_bound (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) {W B : ℝ}
    (hW : 0 < W) (hB : 0 ≤ B) (hR : SKSharp.Path.replicaMoment D q W 2 ≤ B ^ 2) :
    SKSharp.MomentBound (SKSharp.Path.law D) 2
      (fun ω => ‖SKSharp.Path.x D q ω‖ ^ 2 - expectedSelfOverlap D q) (B * W) := by
  have hm : Measurable (fun ω => ‖SKSharp.Path.x D q ω‖ ^ 2 - expectedSelfOverlap D q) :=
    ((SKSharp.Path.xMeas hN hρ q).norm.pow_const 2).sub measurable_const
  refine ⟨?_, mul_nonneg hB hW.le, ?_⟩
  · refine MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun ω => ?_)
    have h1 := SKSharp.Path.meanNorm D q ω
    have h2 : ‖SKSharp.Path.x D q ω‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1
    have h3 := SKSharp.Path.mean01 D q
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg ‖SKSharp.Path.x D q ω‖, h3.1, h3.2]
  · have h1 := SKSharp.UpperFlank.physical_variance_second_le_replica D hρ q hW hR
    have hcs : Measurable (fun z : Sample D => centeredSelf D q z ^ 2) := by
      unfold centeredSelf selfOverlap
      exact ((measurable_vectorSelfOverlap D.profile.val D.β (oldTime D) (oldTimeBound D) q).sub
        measurable_const).pow_const 2
    have he : ∀ ω : SKSharp.Path.Point D,
        |‖SKSharp.Path.x D q ω‖ ^ 2 - expectedSelfOverlap D q| ^ 2 =
          centeredSelf D q (show Sample D from ω) ^ 2 := by
      intro ω
      rw [sq_abs, centeredSelf, SKSharp.Path.selfOverlap_eq_normSq]
    calc ∫ ω, |‖SKSharp.Path.x D q ω‖ ^ 2 - expectedSelfOverlap D q| ^ 2 ∂SKSharp.Path.law D
        = ∫ ω, centeredSelf D q (show Sample D from ω) ^ 2 ∂SKSharp.Path.law D :=
          integral_congr_ae (.of_forall he)
      _ = ∫ z, centeredSelf D q z ^ 2 ∂physicalLaw D :=
          SKSharp.Thermal.integralCompletion _ hcs
      _ ≤ B ^ 2 * W ^ 2 := h1
      _ = (B * W) ^ 2 := by ring

private theorem xi_bound (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) {W B : ℝ}
    (hW : 0 < W) (hB : 0 ≤ B) (hR : SKSharp.Path.replicaMoment D q W 2 ≤ B ^ 2) :
    SKSharp.MomentBound (SKSharp.Path.law D) 2 (SKSharp.Path.xi D q) (2 * (B * W)) := by
  have hk := (SKSharp.Path.Xmoment (k := 2) hN hρ hB hR).kernel
  have hs := hk.scale W
  have hf := fluct_bound D hN hρ q hW hB hR
  have hd := hs.sub hf two_pos
  have hxi : Measurable (SKSharp.Path.xi D q) :=
    (SKSharp.Path.xMeas hN hρ q).inner (SKSharp.Path.residualMeas hN hρ q)
  refine (hd.mono hxi.aestronglyMeasurable ?_).enlarge ?_
  · filter_upwards [SKSharp.Energy.read_X_eq_B_add_xi D hρ q] with ω hω
    apply le_of_eq
    congr 1
    have hint : (∫ σ, SKSharp.Path.X D q (ω, σ) / W ∂SKSharp.Path.draw D q ω) =
        SKSharp.Path.read D q (SKSharp.Path.X D q) ω / W := by
      unfold SKSharp.Path.read
      exact integral_div _ _
    have hfl : SKSharp.Moving.fluctuation D q ω =
        ‖SKSharp.Path.x D q ω‖ ^ 2 - expectedSelfOverlap D q := by
      rw [SKSharp.Moving.fluctuation, centeredSelf, SKSharp.Path.selfOverlap_eq_normSq]
    change SKSharp.Path.xi D q ω =
      W * (∫ σ, SKSharp.Path.X D q (ω, σ) / W ∂SKSharp.Path.draw D q ω) -
        (‖SKSharp.Path.x D q ω‖ ^ 2 - expectedSelfOverlap D q)
    rw [hint, hω, hfl]
    field_simp
    ring
  · rw [abs_of_pos hW]
    linarith [mul_comm W B]

private theorem cross_bound (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o t : Level} (hot : o ≤ t)
    {W B : ℝ} (hW : 0 < W) (hB : 0 ≤ B) (hR : SKSharp.Path.replicaMoment D o W 2 ≤ B ^ 2) :
    SKSharp.MomentBound (SKSharp.Path.law D) 2
      (fun ω => ⟪SKSharp.Path.x D o ω, SKSharp.Path.x D t ω - SKSharp.Path.x D o ω⟫_ℝ)
      (2 * (B * W)) := by
  have h := (xi_bound D hN hρ o hW hB hR).cond (m := SKSharp.Path.past D t) two_pos
  have hmeas : Measurable
      (fun ω => ⟪SKSharp.Path.x D o ω, SKSharp.Path.x D t ω - SKSharp.Path.x D o ω⟫_ℝ) :=
    (SKSharp.Path.xMeas hN hρ o).inner
      ((SKSharp.Path.xMeas hN hρ t).sub (SKSharp.Path.xMeas hN hρ o))
  refine h.mono hmeas.aestronglyMeasurable ?_
  have hxl : SKSharp.Path.xi D o = SKSharp.Thermal.longitudinalResidual D o := rfl
  filter_upwards [SKSharp.Thermal.directionProjection hN hρ hot] with ω hω
  apply le_of_eq
  congr 1
  rw [hxl]
  have : (SKSharp.Path.law D)[SKSharp.Thermal.longitudinalResidual D o|SKSharp.Path.past D t] ω =
      SKSharp.Thermal.longitudinalResidual D o ω - SKSharp.Thermal.direction D o t ω := by
    linarith [hω]
  rw [this]
  unfold SKSharp.Thermal.longitudinalResidual SKSharp.Thermal.direction SKSharp.Path.residual
  simp only [inner_sub_right]
  ring

private theorem drift_fourth (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {o t : Level} (hot : o ≤ t)
    {W B : ℝ} (hW : 0 < W) (hB : 0 ≤ B) (hRo : SKSharp.Path.replicaMoment D o W 2 ≤ B ^ 2)
    (hRt : SKSharp.Path.replicaMoment D t W 2 ≤ B ^ 2) :
    ∫ ω, ‖SKSharp.Path.x D o ω - SKSharp.Path.x D t ω‖ ^ 4 ∂SKSharp.Path.law D ≤
      (6 * (B * W) + |expectedSelfOverlap D t - expectedSelfOverlap D o|) ^ 2 := by
  set d := expectedSelfOverlap D t - expectedSelfOverlap D o
  have ht := fluct_bound D hN hρ t hW hB hRt
  have ho := fluct_bound D hN hρ o hW hB hRo
  have hc := (cross_bound D hN hρ hot hW hB hRo).scale 2
  have hconst : SKSharp.MomentBound (SKSharp.Path.law D) 2 (fun _ => d) |d| :=
    ⟨memLp_top_const d, abs_nonneg _, by simp⟩
  have hsum := ((ht.sub ho two_pos).add hconst two_pos).sub hc two_pos
  have hmeas : Measurable (fun ω => ‖SKSharp.Path.x D o ω - SKSharp.Path.x D t ω‖ ^ 2) :=
    ((SKSharp.Path.xMeas hN hρ o).sub (SKSharp.Path.xMeas hN hρ t)).norm.pow_const 2
  have hm := hsum.mono hmeas.aestronglyMeasurable (.of_forall fun ω => by
    apply le_of_eq
    congr 1
    simp only [Pi.sub_apply, Pi.add_apply, d]
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq]
    ring)
  have hb := hm.bound
  have he : ∀ ω, |‖SKSharp.Path.x D o ω - SKSharp.Path.x D t ω‖ ^ 2| ^ 2 =
      ‖SKSharp.Path.x D o ω - SKSharp.Path.x D t ω‖ ^ 4 := by
    intro ω
    rw [abs_of_nonneg (sq_nonneg _), ← pow_mul]
  simp only [he] at hb
  refine hb.trans (pow_le_pow_left₀ ?_ ?_ 2)
  · positivity
  · rw [abs_two]
    linarith

private theorem bdd_integrable {D : Trial} (f : SKSharp.Path.Point D → ℝ) (hf : Measurable f)
    (c : ℝ) (hc : ∀ ω, |f ω| ≤ c) : Integrable f (SKSharp.Path.law D) :=
  Integrable.of_bound hf.aestronglyMeasurable c (.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hc ω)

private theorem weighted_bound {D : Trial} (g : SKSharp.Path.Point D → ℝ)
    (U : SKSharp.Path.Point D → Field D.N) (hg : Measurable g) (hU : Measurable U)
    (hg0 : ∀ ω, 0 ≤ g ω) {G : ℝ} (hgb : ∀ ω, g ω ≤ G) (hU2 : ∀ ω, ‖U ω‖ ≤ 2)
    {R Q : ℝ} (hQ : 0 < Q) (hR1 : 1 ≤ R)
    (hg2 : ∫ ω, g ω ^ 2 ∂SKSharp.Path.law D ≤ R)
    (hU4 : ∫ ω, ‖U ω‖ ^ 4 ∂SKSharp.Path.law D ≤ Q ^ 2) :
    ∫ ω, g ω * ‖U ω‖ ^ 2 ∂SKSharp.Path.law D ≤ Q * R := by
  have hn0 : ∀ ω, 0 ≤ ‖U ω‖ := fun ω => norm_nonneg _
  have hn2 : ∀ ω, ‖U ω‖ ^ 2 ≤ 4 := fun ω => by nlinarith [hU2 ω, hn0 ω]
  have hn4 : ∀ ω, ‖U ω‖ ^ 4 ≤ 16 := fun ω => by
    have := hn2 ω
    have h0 : 0 ≤ ‖U ω‖ ^ 2 := sq_nonneg _
    nlinarith
  have hG0 : ∀ ω, |g ω| ≤ G := fun ω => by rw [abs_of_nonneg (hg0 ω)]; exact hgb ω
  have i1 : Integrable (fun ω => g ω * ‖U ω‖ ^ 2) (SKSharp.Path.law D) :=
    bdd_integrable _ (hg.mul (hU.norm.pow_const 2)) (G * 4) (fun ω => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖U ω‖)]
      exact mul_le_mul (hG0 ω) (hn2 ω) (sq_nonneg _) ((abs_nonneg _).trans (hG0 ω)))
  have i2 : Integrable (fun ω => g ω ^ 2) (SKSharp.Path.law D) :=
    bdd_integrable _ (hg.pow_const 2) (G ^ 2) (fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hG0 ω) 2)
  have i3 : Integrable (fun ω => ‖U ω‖ ^ 4) (SKSharp.Path.law D) :=
    bdd_integrable _ (hU.norm.pow_const 4) 16 (fun ω => by
      rw [abs_of_nonneg (by positivity)]; exact hn4 ω)
  have hpt : ∀ ω, g ω * ‖U ω‖ ^ 2 ≤ (Q * g ω ^ 2 + ‖U ω‖ ^ 4 / Q) / 2 := by
    intro ω
    have h1 : 0 ≤ (Q * g ω - ‖U ω‖ ^ 2) ^ 2 := sq_nonneg _
    rw [le_div_iff₀ two_pos, ← sub_nonneg]
    have : (Q * g ω ^ 2 + ‖U ω‖ ^ 4 / Q) - g ω * ‖U ω‖ ^ 2 * 2 =
        (Q * g ω - ‖U ω‖ ^ 2) ^ 2 / Q := by
      field_simp
      ring
    rw [this]
    exact div_nonneg h1 hQ.le
  calc ∫ ω, g ω * ‖U ω‖ ^ 2 ∂SKSharp.Path.law D
      ≤ ∫ ω, (Q * g ω ^ 2 + ‖U ω‖ ^ 4 / Q) / 2 ∂SKSharp.Path.law D :=
        integral_mono i1 (((i2.const_mul Q).add (i3.div_const Q)).div_const 2) hpt
    _ = (Q * ∫ ω, g ω ^ 2 ∂SKSharp.Path.law D +
          (∫ ω, ‖U ω‖ ^ 4 ∂SKSharp.Path.law D) / Q) / 2 := by
        rw [integral_div, integral_add (i2.const_mul Q) (i3.div_const Q), integral_const_mul,
          integral_div]
    _ ≤ (Q * R + Q ^ 2 / Q) / 2 := by
        gcongr
    _ ≤ Q * R := by
        rw [sq, mul_div_assoc, div_self hQ.ne', mul_one]
        nlinarith

private theorem avg_sq_le {X : Type} [MeasurableSpace X] [Fintype X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] (w : X → ℝ) :
    (∫ y, w y ∂μ) ^ 2 ≤ ∫ y, w y ^ 2 ∂μ := by
  set g := ∫ y, w y ∂μ
  have h0 : 0 ≤ ∫ y, (w y - g) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have he : ∫ y, (w y - g) ^ 2 ∂μ = ∫ y, w y ^ 2 ∂μ - g ^ 2 := by
    have : ∀ y, (w y - g) ^ 2 = w y ^ 2 - 2 * g * w y + g ^ 2 := fun y => by ring
    simp only [this]
    rw [integral_add (Integrable.of_finite) (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  linarith

private theorem core {f : Fixed} (b : Band f) (hRes : Resolution b) (hW : 0 < b.W) {l : ℕ}
    (e : Arm l) (τ : Fin l → Level) (o t p p' : Level) (hot : o ≤ t)
    (hτ : ∀ i, τ i ≤ t) (htp : t < p) (hpp : p ≤ p') (hcdf : b.v ≤ cdf b.D t)
    (K : Weight b.D l) (hK : PastLaw b.D e τ K) {R Q : ℝ} (hQ : 0 < Q) (hR1 : 1 ≤ R)
    (hWB : integrated K (fun _ y => Word b τ y ^ 2) ≤ R)
    (hU4 : ∫ ω, ‖SKSharp.Path.x b.D o ω - SKSharp.Path.x b.D t ω‖ ^ 4 ∂SKSharp.Path.law b.D
      ≤ Q ^ 2) :
    integrated K (fun ω y => Word b τ y *
      ⟪SKSharp.Path.x b.D o ω - SKSharp.Path.x b.D t ω,
        SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2)
    ≤ 4320 / (b.M * b.v ^ 2 * ((p:ℝ) - t)) * (Q * R) := by
  have := hK.1
  have hN : 2 ≤ b.D.N := by
    have h2 : b.D.N = b.row + 1 := b.hN
    have h1 := b.hr
    omega
  have hρ : 0 < b.D.ρ := b.ht.1
  have hM : 0 < b.M := SKSharp.Energy.clockMass_pos b.D hρ
  have hpt : (0:ℝ) < (p:ℝ) - t := by
    have : (t:ℝ) < (p:ℝ) := htp
    linarith
  have hC0 : 0 ≤ 4320 / (b.M * b.v ^ 2 * ((p:ℝ) - t)) :=
    div_nonneg (by norm_num) (mul_nonneg (mul_nonneg hM.le (sq_nonneg _)) hpt.le)

  set g : SKSharp.Path.Point b.D → ℝ := fun ω => ∫ y, Word b τ y ∂K ω with hgdef
  have hsum : ∀ (w : Record b.D l → ℝ) ω,
      ∫ y, w y ∂K ω = ∑ y, (K ω).real {y} * w y := by
    intro w ω
    rw [integral_fintype Integrable.of_finite]
    simp only [smul_eq_mul]
  have hKt : ∀ y : Record b.D l, Measurable[SKSharp.Path.past b.D t]
      (fun ω => (K ω).real {y}) := fun y => hK.2.1 t hτ y
  have hKa : ∀ y : Record b.D l, Measurable (fun ω => (K ω).real {y}) := fun y =>
    (hKt y).mono (SKSharp.Path.pastLe hN hρ t) le_rfl
  have hgt : Measurable[SKSharp.Path.past b.D t] g := by
    have he : g = fun ω => ∑ y, (K ω).real {y} * Word b τ y := funext (hsum _)
    rw [he]
    let _ : MeasurableSpace (SKSharp.Path.Point b.D) := SKSharp.Path.past b.D t
    exact Finset.measurable_sum _ (fun y _ => (hKt y).mul_const _)
  have hga : Measurable g := hgt.mono (SKSharp.Path.pastLe hN hρ t) le_rfl
  have hWord0 : ∀ y, 0 ≤ Word b τ y := fun y =>
    Finset.prod_nonneg fun i _ => by positivity
  have hg0 : ∀ ω, 0 ≤ g ω := fun ω => integral_nonneg fun y => hWord0 y
  obtain ⟨c, hc⟩ := Finite.exists_le (fun y : Record b.D l => Word b τ y)
  have hgc : ∀ ω, g ω ≤ c := by
    intro ω
    have h := integral_mono (μ := K ω) Integrable.of_finite (integrable_const c) hc
    simpa using h

  have hw2m : Measurable (fun ω => ∫ y, Word b τ y ^ 2 ∂K ω) := by
    have he : (fun ω => ∫ y, Word b τ y ^ 2 ∂K ω) =
        fun ω => ∑ y, (K ω).real {y} * Word b τ y ^ 2 := funext (hsum _)
    rw [he]
    exact Finset.measurable_sum _ (fun y _ => (hKa y).mul_const _)
  have hg2 : ∫ ω, g ω ^ 2 ∂SKSharp.Path.law b.D ≤ R := by
    refine le_trans ?_ hWB
    apply integral_mono
    · exact bdd_integrable _ (hga.pow_const 2) (c ^ 2) (fun ω => by
        rw [abs_pow, abs_of_nonneg (hg0 ω)]
        exact pow_le_pow_left₀ (hg0 ω) (hgc ω) 2)
    · exact bdd_integrable _ hw2m (c ^ 2) (fun ω => by
        rw [abs_of_nonneg (integral_nonneg fun y => sq_nonneg _)]
        have h := integral_mono (μ := K ω) Integrable.of_finite (integrable_const (c ^ 2))
          (fun y => pow_le_pow_left₀ (hWord0 y) (hc y) 2)
        simpa using h)
    · intro ω
      exact avg_sq_le (K ω) (fun y => Word b τ y)

  have hXo : Measurable[SKSharp.Path.past b.D t] (SKSharp.Path.x b.D o) :=
    (SKSharp.Energy.x_past b.D hN hρ o).mono (SKSharp.Path.pastMono b.D hot) le_rfl
  have hXt : Measurable[SKSharp.Path.past b.D t] (SKSharp.Path.x b.D t) :=
    SKSharp.Energy.x_past b.D hN hρ t
  have hUt : Measurable[SKSharp.Path.past b.D t]
      (fun ω => SKSharp.Path.x b.D o ω - SKSharp.Path.x b.D t ω) := by
    let _ : MeasurableSpace (SKSharp.Path.Point b.D) := SKSharp.Path.past b.D t
    exact hXo.sub hXt
  have hUa : Measurable (fun ω => SKSharp.Path.x b.D o ω - SKSharp.Path.x b.D t ω) :=
    hUt.mono (SKSharp.Path.pastLe hN hρ t) le_rfl
  have hU2 : ∀ ω, ‖SKSharp.Path.x b.D o ω - SKSharp.Path.x b.D t ω‖ ≤ 2 := by
    intro ω
    have h := norm_sub_le (SKSharp.Path.x b.D o ω) (SKSharp.Path.x b.D t ω)
    linarith [SKSharp.Path.meanNorm b.D o ω, SKSharp.Path.meanNorm b.D t ω]
  have hres := hRes t p p' htp hpp hcdf
    (fun ω => SKSharp.Path.x b.D o ω - SKSharp.Path.x b.D t ω) g hUt hgt hU2 hg0 ⟨c, hgc⟩
  have hwb := weighted_bound g _ hga hUa hg0 hgc hU2 hQ hR1 hg2 hU4
  have hpay : integrated K (fun ω y => Word b τ y *
      ⟪SKSharp.Path.x b.D o ω - SKSharp.Path.x b.D t ω,
        SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2) =
      ∫ ω, g ω * ⟪SKSharp.Path.x b.D o ω - SKSharp.Path.x b.D t ω,
        SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2 ∂SKSharp.Path.law b.D := by
    unfold integrated
    congr 1
    funext ω
    rw [hgdef]
    exact integral_mul_const _ _
  rw [hpay]
  exact hres.trans (mul_le_mul_of_nonneg_left hwb hC0)

public theorem TwigDrift : SKSharp.Twig.DriftStatement := by
  intro f k
  set B : ℝ := |SKSharp.UpperFlank.momentConstant f.top f.C * ((2:ℕ):ℝ) ^ 7| with hBdef
  have hB : 0 ≤ B := abs_nonneg _
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (4320 * (6 * B + 5)) (by norm_num : (1:ℝ) < 2)
  refine ⟨k + J, ?_⟩
  intro b Z _ a s hs hTrim hRes hWB
  obtain ⟨-, -, -, -, -, hτm, hae⟩ := hs
  have hsp := s.span
  dsimp only at hsp
  have hN : 2 ≤ b.D.N := by
    have h2 : b.D.N = b.row + 1 := b.hN
    have h1 := b.hr
    omega
  have hρ : 0 < b.D.ρ := b.ht.1
  have hM : 0 < b.M := SKSharp.Energy.clockMass_pos b.D hρ
  have hr : 0 < b.r := SKSharp.radius_pos (by omega)
  have hA : 0 < b.A := by
    apply div_pos hρ
    have hw : (0:ℝ) < (b.D.N:ℝ) := by exact_mod_cast (by omega : 0 < b.D.N)
    unfold hardStart endpointWidth
    exact pow_pos (Real.rpow_pos_of_pos hw _) 2
  have hh : 0 < s.h := SKSharp.UpperFlank.upperShift_pos hr hA s.m
  have hW : 0 < b.W := by
    show 0 < SKSharp.UpperFlank.width b.r b.A
    unfold SKSharp.UpperFlank.width
    exact mul_pos hr (Real.rpow_pos_of_pos hA _)
  have hF : 0 ≤ b.F := by
    show 0 ≤ SKSharp.UpperFlank.fineDensity b.A b.v
    unfold SKSharp.UpperFlank.fineDensity
    positivity

  have hη : b.η ≤ freeMeasure b.D := by
    show SKSharp.UpperFlank.earlyLongOriginal _ _ _ _ _ _ ≤ _
    unfold SKSharp.UpperFlank.earlyLongOriginal SKSharp.UpperFlank.coarseRetainedBand
      SKSharp.UpperFlank.trimmedMeasure
    exact Measure.restrict_le_self.trans (Measure.restrict_le_self.trans
      (Measure.restrict_le_self.trans
        ((SKSharp.UpperFlank.baseBand_le _ _ _ _ _).2.trans Measure.restrict_le_self)))
  have hsupp : ∀ᵐ q ∂b.η, q ∈ freeSupport b.D := ae_mono hη Measure.support_mem_ae
  have hTi : ∀ i, ∀ᵐ z ∂s.χ,
      (∀ k : ℕ, 2 ≤ k → k ≤ 20 * (b.d + 2) →
        SKSharp.Path.replicaMoment b.D (s.τ z i) b.W k ≤
          (SKSharp.UpperFlank.momentConstant f.top f.C * (k:ℝ) ^ 7) ^ k) ∧
      s.τ z i ∈ freeSupport b.D := fun i =>
    ae_of_ae_map (hτm i).1.aemeasurable (ae_mono (hτm i).2 (hTrim.and hsupp))
  have hTall := ae_all_iff.mpr hTi
  unfold Drift
  filter_upwards [hae, hsp, hWB, hTall] with z hz hz2 hzW hzT
  obtain ⟨-, hpp, htp, hcdf, -⟩ := hz
  obtain ⟨hmono, hi⟩ := hz2
  have hle : ∀ i : Fin s.l, i ≤ s.last := fun i => by
    rw [Fin.le_def]
    change (i:ℕ) ≤ s.l - 1
    have := i.isLt
    omega
  have hτ : ∀ i, s.τ z i ≤ s.t z := fun i => hmono (hle i)
  have hot : s.o z ≤ s.t z := hτ s.e.slot

  have hrep : ∀ i, SKSharp.Path.replicaMoment b.D (s.τ z i) b.W 2 ≤ B ^ 2 := by
    intro i
    have h := (hzT i).1 2 le_rfl (by omega)
    rw [hBdef, sq_abs]
    exact h

  have hpt' : (s.t z : ℝ) < (s.p z : ℝ) := htp
  have hpp' : (s.p z : ℝ) < (s.p' z : ℝ) := hpp
  have hot' : (s.o z : ℝ) ≤ (s.t z : ℝ) := hot
  have hspan : (s.p' z : ℝ) - (s.o z : ℝ) ≤ s.spanMax := (hi s.e.slot).2
  have hS0 : 0 ≤ s.spanMax := by linarith
  have hd : |expectedSelfOverlap b.D (s.t z) - expectedSelfOverlap b.D (s.o z)| ≤
      4 * s.spanMax := by
    have h := (SKSharp.native.slope.1 b.D (trialCenter b.O) b.pen).2 (s.o z) (hzT s.e.slot).2
      (s.t z)
    refine h.trans ?_
    rw [abs_of_nonneg (by linarith)]
    linarith
  set Q : ℝ := 6 * (B * b.W) + 4 * s.spanMax + b.W with hQdef
  have hQ : 0 < Q := by positivity
  have hU4 := drift_fourth b.D hN hρ hot hW hB (hrep s.e.slot) (hrep s.last)
  have hU4' : ∫ ω, ‖SKSharp.Path.x b.D (s.o z) ω - SKSharp.Path.x b.D (s.t z) ω‖ ^ 4
      ∂SKSharp.Path.law b.D ≤ Q ^ 2 :=
    hU4.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  intro K hK
  have hR1 : 1 ≤ rate k s.m := one_le_pow₀ (by norm_num)
  have hcore := core b hRes hW s.e (s.τ z) (s.o z) (s.t z) (s.p z) (s.p' z) hot hτ htp hpp.le
    hcdf K hK hQ hR1 (hzW K hK) hU4'
  refine hcore.trans ?_
  have hpt : (0:ℝ) < (s.p z : ℝ) - (s.t z : ℝ) := by linarith
  have hsh : s.h ≤ b.F * ((s.p z : ℝ) - (s.t z : ℝ)) := (hi s.last).1
  have key : 4320 / (b.M * b.v ^ 2 * ((s.p z : ℝ) - (s.t z : ℝ))) ≤
      4320 * b.F / (b.M * b.v ^ 2 * s.h) := by
    rcases (mul_nonneg hM.le (sq_nonneg b.v)).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · rw [div_le_div_iff₀ (mul_pos hpos hpt) (mul_pos hpos hh)]
      have := mul_le_mul_of_nonneg_left hsh hpos.le
      nlinarith [this]
  have hQR0 : 0 ≤ Q * rate k s.m := mul_nonneg hQ.le (by linarith)
  have hQle : Q ≤ (6 * B + 5) * (b.W + s.spanMax) := by
    rw [hQdef]
    nlinarith [mul_nonneg hB hS0]
  have hbase0 : 0 ≤ b.F * (b.W + s.spanMax) / (b.M * b.v ^ 2 * s.h) :=
    div_nonneg (mul_nonneg hF (by linarith)) (mul_nonneg (mul_nonneg hM.le (sq_nonneg _)) hh.le)
  have hrate : 4320 * (6 * B + 5) * rate k s.m ≤ rate (k + J) s.m := by
    unfold rate
    rw [add_mul, pow_add]
    have h1 : (2:ℝ) ^ J ≤ (2:ℝ) ^ (J * (s.m + 1) ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
    have h2 : (0:ℝ) ≤ (2:ℝ) ^ (k * (s.m + 1) ^ 2) := by positivity
    nlinarith [hJ.le]
  calc 4320 / (b.M * b.v ^ 2 * ((s.p z : ℝ) - (s.t z : ℝ))) * (Q * rate k s.m)
      ≤ 4320 * b.F / (b.M * b.v ^ 2 * s.h) * (Q * rate k s.m) :=
        mul_le_mul_of_nonneg_right key hQR0
    _ ≤ 4320 * b.F / (b.M * b.v ^ 2 * s.h) *
          ((6 * B + 5) * (b.W + s.spanMax) * rate k s.m) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (mul_nonneg (by norm_num) hF)
          (mul_nonneg (mul_nonneg hM.le (sq_nonneg _)) hh.le))
        exact mul_le_mul_of_nonneg_right hQle (by linarith)
    _ = (4320 * (6 * B + 5) * rate k s.m) *
          (b.F * (b.W + s.spanMax) / (b.M * b.v ^ 2 * s.h)) := by ring
    _ ≤ rate (k + J) s.m * (b.F * (b.W + s.spanMax) / (b.M * b.v ^ 2 * s.h)) :=
        mul_le_mul_of_nonneg_right hrate hbase0

end SKSharp.Short.Proofs
