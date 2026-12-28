module
public import SX.Short.Statements.TwigShift
import EnergyDrawThermalLaw
import EnergyRootConditional
import LowerWindowScore
import EnergyTailClock
import URankSchedule
import Direction

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace

namespace SKSharp.Short.Proofs
open SKSharp.Twig

set_option maxHeartbeats 400000

private noncomputable def pairOv {D : Trial} {l : ℕ} (i : Fin l) (y : Record D l) : ℝ :=
  overlap D.N (y.1 (i,false)) (y.1 (i,true))

private theorem fiber_sum {D : Trial} {l : ℕ} (μ : Measure (Record D l)) [IsFiniteMeasure μ]
    (g : Record D l → ℝ) : ∫ y, g y ∂μ = ∑ y, μ.real {y} * g y := by
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

private theorem marginal_sum {D : Trial} {l : ℕ} (μ : Measure (Record D l)) [IsFiniteMeasure μ]
    (i : Fin l) (h : Configuration D.N × Configuration D.N → ℝ)
    (ρ : Measure (Configuration D.N × Configuration D.N))
    (hμ : μ.map (fun y : Record D l => (y.1 (i,false), y.1 (i,true))) = ρ) :
    ∑ y, μ.real {y} * h (y.1 (i,false), y.1 (i,true)) = ∫ c, h c ∂ρ := by
  have h1 : ∫ y, h (y.1 (i,false), y.1 (i,true)) ∂μ =
      ∑ y, μ.real {y} * h (y.1 (i,false), y.1 (i,true)) :=
    fiber_sum μ (fun y => h (y.1 (i,false), y.1 (i,true)))
  rw [← h1, ← hμ]
  exact (integral_map
    (measurable_of_finite (fun y : Record D l => (y.1 (i,false), y.1 (i,true)))).aemeasurable
    (measurable_of_finite h).aestronglyMeasurable).symm

private theorem fiber_thermal {D : Trial} (q : Level) (ω : SKSharp.Path.Point D) (W : ℝ) :
    ∫ c, ((overlap D.N c.1 c.2 - ‖SKSharp.Path.x D q ω‖ ^ 2) / W) ^ 2
        ∂((SKSharp.Path.draw D q ω).prod (SKSharp.Path.draw D q ω))
      = SKSharp.Energy.drawThermal D q ω / W ^ 2 := by
  have hs : selfOverlap D q ω = ‖SKSharp.Path.x D q ω‖ ^ 2 :=
    SKSharp.Path.selfOverlap_eq_normSq D q ω
  unfold SKSharp.Energy.drawThermal
  rw [← integral_div]
  congr 1
  funext c
  rw [hs, div_pow]

private theorem integrable_of_bdd {D : Trial} (f : SKSharp.Path.Point D → ℝ)
    (hf : Measurable f) (c : ℝ) (hc : ∀ ω, |f ω| ≤ c) :
    Integrable f (SKSharp.Path.law D) :=
  Integrable.of_bound hf.aestronglyMeasurable c (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hc ω)

private theorem abs_mul_le' {a q A Q : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ A) (hq0 : 0 ≤ q)
    (hq : q ≤ Q) : |a * q| ≤ A * Q := by
  rw [abs_of_nonneg (mul_nonneg ha0 hq0)]
  exact mul_le_mul ha hq hq0 (ha0.trans ha)

private theorem sq_div_le' {a W : ℝ} (ha : |a| ≤ 2) : (a / W) ^ 2 ≤ 4 / W ^ 2 := by
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (sq_nonneg W)
  nlinarith [sq_abs a, abs_nonneg a]

private theorem record_bound {f : Fixed} (b : Band f) (hR : Resolution b) {l : ℕ}
    (e : Arm l) (τ : Fin l → Level) (t p p' : Level)
    (hτ : ∀ i, τ i ≤ t) (htp : t < p) (hpp : p ≤ p') (hcdf : b.v ≤ cdf b.D t)
    (K : Weight b.D l) (hK : PastLaw b.D e τ K) (j : Bool) :
    integrated K (fun ω y =>
      ((Y b.D τ e.slot y - (‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2 -
          expectedSelfOverlap b.D (τ e.slot))) / b.W) ^ 2 *
        ⟪SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω,
          SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2)
    ≤ 4 * (4320 / (b.M * b.v ^ 2 * ((p:ℝ) - t))) *
        (physicalThermalSquare b.D (τ e.slot) / b.W ^ 2) := by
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
  have hsl : τ e.slot ≤ t := hτ e.slot
  have hXa : Measurable (SKSharp.Path.x b.D (τ e.slot)) :=
    (SKSharp.Energy.x_past b.D hN hρ (τ e.slot)).mono (SKSharp.Path.pastLe hN hρ _) le_rfl
  have hXt : Measurable[SKSharp.Path.past b.D t] (SKSharp.Path.x b.D (τ e.slot)) :=
    (SKSharp.Energy.x_past b.D hN hρ (τ e.slot)).mono (SKSharp.Path.pastMono b.D hsl) le_rfl
  have hPa : Measurable (SKSharp.Path.x b.D p') :=
    (SKSharp.Energy.x_past b.D hN hρ p').mono (SKSharp.Path.pastLe hN hρ _) le_rfl
  have hPb : Measurable (SKSharp.Path.x b.D p) :=
    (SKSharp.Energy.x_past b.D hN hρ p).mono (SKSharp.Path.pastLe hN hρ _) le_rfl
  have hKa : ∀ y : Record b.D l, Measurable (fun ω => (K ω).real {y}) := fun y =>
    (hK.2.1 t hτ y).mono (SKSharp.Path.pastLe hN hρ t) le_rfl
  have hKt : ∀ y : Record b.D l, Measurable[SKSharp.Path.past b.D t]
      (fun ω => (K ω).real {y}) := fun y => hK.2.1 t hτ y
  have hsq : Measurable (fun ω => ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) :=
    (hXa.norm).pow_const 2
  have hsqt : Measurable[SKSharp.Path.past b.D t]
      (fun ω => ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) := by
    let _ : MeasurableSpace (SKSharp.Path.Point b.D) := SKSharp.Path.past b.D t
    exact (hXt.norm).pow_const 2
  have hX1 : ∀ ω, ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ≤ 1 :=
    fun ω => SKSharp.Path.meanNorm b.D _ ω
  have hX0 : ∀ ω, 0 ≤ ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2 := fun ω => sq_nonneg _
  have hX2 : ∀ ω, ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2 ≤ 1 :=
    fun ω => pow_le_one₀ (norm_nonneg _) (hX1 ω)
  have hK1 : ∀ (ω : SKSharp.Path.Point b.D) (y : Record b.D l), (K ω).real {y} ≤ 1 :=
    fun ω y => (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hdevb : ∀ (y : Record b.D l) (ω : SKSharp.Path.Point b.D),
      |pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2| ≤ 2 := by
    intro y ω
    have hov : |pairOv e.slot y| ≤ 1 := abs_vectorOverlap_le_one b.D.positiveSize _ _
    have h1 := abs_le.mp hov
    have h2 := hX0 ω
    have h3 := hX2 ω
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hYnn : ∀ (y : Record b.D l) (ω : SKSharp.Path.Point b.D),
      0 ≤ (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2 :=
    fun y ω => mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hYle : ∀ (y : Record b.D l) (ω : SKSharp.Path.Point b.D),
      (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2
        ≤ 4 / b.W ^ 2 :=
    fun y ω => (mul_le_of_le_one_left (sq_nonneg _) (hK1 ω y)).trans (sq_div_le' (hdevb y ω))
  have hYm : ∀ y : Record b.D l, Measurable (fun ω =>
      (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2) :=
    fun y => (hKa y).mul (((measurable_const.sub hsq).div_const _).pow_const 2)
  have hYmt : ∀ y : Record b.D l, Measurable[SKSharp.Path.past b.D t] (fun ω =>
      (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2) :=
    fun y => (hKt y).mul (((measurable_const.sub hsqt).div_const _).pow_const 2)
  have hYint : ∀ y : Record b.D l, Integrable (fun ω =>
      (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2)
      (SKSharp.Path.law b.D) :=
    fun y => integrable_of_bdd _ (hYm y) (4 / b.W ^ 2) (fun ω => by
      rw [abs_of_nonneg (hYnn y ω)]; exact hYle y ω)
  have hUm : ∀ y : Record b.D l, Measurable (fun ω =>
      SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω) :=
    fun y => measurable_const.sub hXa
  have hUmt : ∀ y : Record b.D l, Measurable[SKSharp.Path.past b.D t] (fun ω =>
      SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω) :=
    fun y => measurable_const.sub hXt
  have hDX : Measurable (fun ω => SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω) :=
    hPa.sub hPb
  have hU2 : ∀ (y : Record b.D l) (ω : SKSharp.Path.Point b.D),
      ‖SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω‖ ≤ 2 := by
    intro y ω
    have h := norm_sub_le (SKSharp.Path.unitSpin b.D (y.2 j)) (SKSharp.Path.x b.D (τ e.slot) ω)
    rw [SKSharp.Path.unitSpin_norm] at h
    linarith [hX1 ω]
  have hDX2 : ∀ ω, ‖SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω‖ ≤ 2 := by
    intro ω
    have h := norm_sub_le (SKSharp.Path.x b.D p' ω) (SKSharp.Path.x b.D p ω)
    linarith [SKSharp.Path.meanNorm b.D p' ω, SKSharp.Path.meanNorm b.D p ω]
  have hU4 : ∀ (y : Record b.D l) (ω : SKSharp.Path.Point b.D),
      ‖SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2 ≤ 4 := by
    intro y ω
    nlinarith [norm_nonneg (SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω),
      hU2 y ω]
  have hIb : ∀ (y : Record b.D l) (ω : SKSharp.Path.Point b.D),
      ⟪SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω,
        SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2 ≤ 16 := by
    intro y ω
    have h1 := abs_real_inner_le_norm (SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω)
      (SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω)
    have h2 : ‖SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω‖ *
        ‖SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω‖ ≤ 4 :=
      by nlinarith [hU2 y ω, hDX2 ω, norm_nonneg (SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω),
        norm_nonneg (SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω)]
    have h3 := sq_abs ⟪SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω,
        SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ
    nlinarith [abs_nonneg ⟪SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω,
        SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ]
  have hFint : ∀ y : Record b.D l, Integrable (fun ω =>
      (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2 *
        ⟪SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω,
          SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2) (SKSharp.Path.law b.D) :=
    fun y => integrable_of_bdd _ ((hYm y).mul (((hUm y).inner hDX).pow_const 2))
      (4 / b.W ^ 2 * 16) (fun ω => by
        exact abs_mul_le' (hYnn y ω) (hYle y ω) (sq_nonneg _) (hIb y ω))

  have hdev : ∀ (y : Record b.D l) (ω : SKSharp.Path.Point b.D),
      Y b.D τ e.slot y - (‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2 -
        expectedSelfOverlap b.D (τ e.slot)) = pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2 := by
    intro y ω
    unfold Y pairOv
    ring

  have hA : ∀ ω, (∫ y, ((Y b.D τ e.slot y - (‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2 -
          expectedSelfOverlap b.D (τ e.slot))) / b.W) ^ 2 *
        ⟪SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω,
          SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2 ∂(K ω))
      = ∑ y, (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2 *
        ⟪SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω,
          SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2 := by
    intro ω
    rw [fiber_sum (K ω)]
    apply Finset.sum_congr rfl
    intro y _
    simp only [hdev y ω]
    ring

  have hRy : ∀ y : Record b.D l,
      ∫ ω, (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2 *
        ⟪SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω,
          SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2 ∂(SKSharp.Path.law b.D)
      ≤ 4320 / (b.M * b.v ^ 2 * ((p:ℝ) - t)) * (4 * ∫ ω, (K ω).real {y} *
          ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2
          ∂(SKSharp.Path.law b.D)) := by
    intro y
    have hres := hR t p p' htp hpp hcdf
      (fun ω => SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω)
      (fun ω => (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2)
      (hUmt y) (hYmt y) (fun ω => hU2 y ω) (fun ω => hYnn y ω)
      ⟨4 / b.W ^ 2, fun ω => hYle y ω⟩
    refine hres.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rw [← integral_const_mul]
      apply integral_mono
      · exact integrable_of_bdd _ ((hYm y).mul ((hUm y).norm.pow_const 2))
          ((4 / b.W ^ 2) * 4) (fun ω => by
            exact abs_mul_le' (hYnn y ω) (hYle y ω) (sq_nonneg _) (hU4 y ω))
      · exact (hYint y).const_mul 4
      · intro ω
        nlinarith [mul_le_mul_of_nonneg_left (hU4 y ω) (hYnn y ω)]
    · exact hC0

  have hG : ∫ ω, ∑ y, (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2
        ∂(SKSharp.Path.law b.D)
      = physicalThermalSquare b.D (τ e.slot) / b.W ^ 2 := by
    have hae : ∀ᵐ ω ∂(SKSharp.Path.law b.D),
        ∑ y, (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2
          = SKSharp.Energy.drawThermal b.D (τ e.slot) ω / b.W ^ 2 :=
      hK.2.2.mono fun ω hω =>
        (marginal_sum (K ω) e.slot
          (fun c => ((overlap b.D.N c.1 c.2 - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2)
          _ (hω.2.1 e.slot)).trans (fiber_thermal (τ e.slot) ω b.W)
    rw [integral_congr_ae hae, integral_div, SKSharp.Energy.drawThermal_integral_eq]

  show ∫ ω, ∫ y, _ ∂(K ω) ∂(SKSharp.Path.law b.D) ≤ _
  rw [integral_congr_ae (ae_of_all _ hA)]
  rw [integral_finsetSum _ (fun y _ => hFint y)]
  calc ∑ y, ∫ ω, (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2 *
        ⟪SKSharp.Path.unitSpin b.D (y.2 j) - SKSharp.Path.x b.D (τ e.slot) ω,
          SKSharp.Path.x b.D p' ω - SKSharp.Path.x b.D p ω⟫_ℝ ^ 2 ∂(SKSharp.Path.law b.D)
      ≤ ∑ y, 4320 / (b.M * b.v ^ 2 * ((p:ℝ) - t)) * (4 * ∫ ω, (K ω).real {y} *
          ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2
          ∂(SKSharp.Path.law b.D)) := Finset.sum_le_sum fun y _ => hRy y
    _ = 4 * (4320 / (b.M * b.v ^ 2 * ((p:ℝ) - t))) * ∑ y, ∫ ω, (K ω).real {y} *
          ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2
          ∂(SKSharp.Path.law b.D) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        ring
    _ = 4 * (4320 / (b.M * b.v ^ 2 * ((p:ℝ) - t))) *
          ∫ ω, ∑ y, (K ω).real {y} * ((pairOv e.slot y - ‖SKSharp.Path.x b.D (τ e.slot) ω‖ ^ 2) / b.W) ^ 2
            ∂(SKSharp.Path.law b.D) := by
        rw [integral_finsetSum _ (fun y _ => hYint y)]
    _ = 4 * (4320 / (b.M * b.v ^ 2 * ((p:ℝ) - t))) *
          (physicalThermalSquare b.D (τ e.slot) / b.W ^ 2) := by rw [hG]

public theorem TwigResidual : SKSharp.Twig.ResidualStatement := by
  intro f b Z _ a s hs hR
  obtain ⟨-, -, -, -, -, -, hae⟩ := hs
  have hsp := s.span
  dsimp only at hsp
  unfold Residual
  filter_upwards [hae, hsp] with z hz hz2
  obtain ⟨-, hpp, htp, hcdf, -⟩ := hz
  obtain ⟨hmono, hi⟩ := hz2
  have hle : ∀ i : Fin s.l, i ≤ s.last := fun i => by
    rw [Fin.le_def]
    change (i:ℕ) ≤ s.l - 1
    have := i.isLt
    omega
  have hτ : ∀ i, s.τ z i ≤ s.t z := fun i => hmono (hle i)
  intro K hK j
  have hbound := record_bound b hR s.e (s.τ z) (s.t z) (s.p z) (s.p' z) hτ htp hpp.le hcdf K hK j
  refine hbound.trans ?_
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
  have hsh : s.h ≤ b.F * ((s.p z : ℝ) - (s.t z : ℝ)) := (hi s.last).1
  have hP : 0 ≤ physicalThermalSquare b.D (s.o z) := by
    unfold physicalThermalSquare
    exact integral_nonneg fun _ => sq_nonneg _
  have hpt : (0:ℝ) < (s.p z : ℝ) - (s.t z : ℝ) := by
    have : ((s.t z : Level) : ℝ) < ((s.p z : Level) : ℝ) := htp
    linarith
  have key : 4320 / (b.M * b.v ^ 2 * ((s.p z : ℝ) - (s.t z : ℝ))) ≤
      4320 * b.F / (b.M * b.v ^ 2 * s.h) := by
    rcases (mul_nonneg hM.le (sq_nonneg b.v)).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp
    · rw [div_le_div_iff₀ (mul_pos hpos hpt) (mul_pos hpos hh)]
      have := mul_le_mul_of_nonneg_left hsh hpos.le
      nlinarith [this]
  calc 4 * (4320 / (b.M * b.v ^ 2 * ((s.p z : ℝ) - (s.t z : ℝ)))) *
        (physicalThermalSquare b.D (s.o z) / b.W ^ 2)
      ≤ 4 * (4320 * b.F / (b.M * b.v ^ 2 * s.h)) * (physicalThermalSquare b.D (s.o z) / b.W ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left key (by norm_num))
          (div_nonneg hP (sq_nonneg _))
    _ = 17280 * (b.F * physicalThermalSquare b.D (s.o z) / (b.M * b.v ^ 2 * s.h * b.W ^ 2)) := by
        ring

end SKSharp.Short.Proofs
