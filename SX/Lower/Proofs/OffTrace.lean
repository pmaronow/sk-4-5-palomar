module
public import SX.Lower.Statements.Off
import EnergyThermalSpineSlot
import EnergySpineTrialRead
import EnergyWeightedVariance
import EnergyThermalConditional
import EnergyThermalRankResidual
import EnergyThermalSignedGeometry
import EnergyTailClock
import EnergyThermalSignedUnary
import LowerLagDirections
import EnergyPairProjection
import EnergyThermalWeight

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper
open scoped InnerProductSpace

set_option maxHeartbeats 400000

private theorem bmul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F G : Ω → ℝ}
    (hf : MemLp F ⊤ P) (hg : MemLp G ⊤ P) : MemLp (fun ω => F ω * G ω) ⊤ P := hf.fun_mul hg

private theorem incr_le_form {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {p p' : Level}
    (hpp : p ≤ p') {V : SKSharp.Path.Point D → Field D.N}
    (hV : Measurable[SKSharp.Path.past D p] V) (hv : ∀ ω, ‖V ω‖ ≤ 1)
    {H : SKSharp.Path.Point D → ℝ} (hH : StronglyMeasurable[SKSharp.Path.past D p] H)
    (hB : MemLp H ⊤ (SKSharp.Path.law D)) (hH0 : ∀ ω, 0 ≤ H ω) :
    ∫ ω, H ω * (⟪V ω, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ) ^ 2
        ∂SKSharp.Path.law D ≤
      ∫ ω, H ω * SKSharp.Path.covarianceForm D p (V ω) ω ∂SKSharp.Path.law D := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by
    unfold SKSharp.Path.law; infer_instance
  let a := SKSharp.Energy.directionResidual D V p
  let b := SKSharp.Energy.directionResidual D V p'
  have hm' := SKSharp.Path.pastLe hN hρ p'
  have hmono := SKSharp.Path.pastMono D hpp
  have hV' : Measurable[SKSharp.Path.past D p'] V := hV.mono hmono le_rfl
  have hVm : Measurable V := hV.mono (SKSharp.Path.pastLe hN hρ p) le_rfl
  have ha := SKSharp.Energy.directionResidual_memLp_top D hN hρ hVm hv p
  have hb := SKSharp.Energy.directionResidual_memLp_top D hN hρ hVm hv p'
  have hdiff : ∀ ω, ⟪V ω, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ = a ω - b ω := by
    intro ω
    simp only [a, b, SKSharp.Energy.directionResidual, SKSharp.Path.residual, inner_sub_right]
    ring
  have hG : StronglyMeasurable[SKSharp.Path.past D p'] (fun ω => H ω * (a ω - b ω)) := by
    have hx' := SKSharp.Energy.x_past D hN hρ p'
    have hx := SKSharp.Path.x_past D hN hρ hpp
    have hH' := hH.mono hmono
    let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D p'
    have hi : Measurable (fun ω => ⟪V ω, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ) :=
      hV'.inner (hx'.sub hx)
    have he : (fun ω => H ω * (a ω - b ω)) =
        fun ω => H ω * ⟪V ω, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ := by
      funext ω; rw [hdiff]
    rw [he]
    exact (hH'.measurable.mul hi).stronglyMeasurable
  have hcond := SKSharp.Energy.directionResidual_condExp D hN hρ (le_refl p') hV' hv
  have hGb : Integrable ((fun ω => H ω * (a ω - b ω)) * b) (SKSharp.Path.law D) :=
    (bmul (bmul hB (ha.sub hb)) hb).integrable le_top
  have hcross : ∫ ω, (H ω * (a ω - b ω)) * b ω ∂SKSharp.Path.law D = 0 := by
    have h := SKSharp.Energy.integrated_weighted_condExp hm' (hb.integrable le_top) hG hGb
    rw [← h]
    apply integral_eq_zero_of_ae
    filter_upwards [hcond] with ω hω
    simp only [Pi.zero_apply]
    change H ω * (a ω - b ω) * (SKSharp.Path.law D)[b|SKSharp.Path.past D p'] ω = 0
    rw [hω]
    simp
  have hq := (SKSharp.Energy.weightedCovariance_quadratic D hN hρ p hV hv hH hB).2.2
  have hIa : Integrable (fun ω => H ω * a ω ^ 2) (SKSharp.Path.law D) :=
    (bmul hB (bmul ha ha)).integrable le_top |>.congr
      (Eventually.of_forall fun ω => by simp only; ring)
  have hIb : Integrable (fun ω => H ω * b ω ^ 2) (SKSharp.Path.law D) :=
    (bmul hB (bmul hb hb)).integrable le_top |>.congr
      (Eventually.of_forall fun ω => by simp only; ring)
  have hsplit : (fun ω => H ω * (⟪V ω, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ) ^ 2) =
      fun ω => (H ω * a ω ^ 2 - H ω * b ω ^ 2) - 2 * ((H ω * (a ω - b ω)) * b ω) := by
    funext ω; rw [hdiff]; ring
  have hb0 : 0 ≤ ∫ ω, H ω * b ω ^ 2 ∂SKSharp.Path.law D :=
    integral_nonneg fun ω => mul_nonneg (hH0 ω) (sq_nonneg _)
  have hGb' : Integrable (fun ω => 2 * (H ω * (a ω - b ω) * b ω)) (SKSharp.Path.law D) :=
    hGb.const_mul 2
  have hAB : Integrable (fun ω => H ω * a ω ^ 2 - H ω * b ω ^ 2) (SKSharp.Path.law D) :=
    hIa.sub hIb
  have e1 : ∫ ω, (H ω * a ω ^ 2 - H ω * b ω ^ 2) - 2 * ((H ω * (a ω - b ω)) * b ω)
      ∂SKSharp.Path.law D = (∫ ω, H ω * a ω ^ 2 ∂SKSharp.Path.law D -
        ∫ ω, H ω * b ω ^ 2 ∂SKSharp.Path.law D) -
        2 * ∫ ω, (H ω * (a ω - b ω)) * b ω ∂SKSharp.Path.law D := by
    rw [integral_sub hAB hGb', integral_sub hIa hIb, integral_const_mul]
  rw [hsplit, e1, hcross]
  have hq' : ∫ ω, H ω * SKSharp.Path.covarianceForm D p (V ω) ω ∂SKSharp.Path.law D =
      ∫ ω, H ω * a ω ^ 2 ∂SKSharp.Path.law D := hq
  rw [hq']
  linarith

private theorem quad_avg {ι : Type*} [Fintype ι] {n : ℕ} (w : ι → ℝ) (hw : ∑ σ, w σ = 1)
    (u : ι → Fin n → ℝ) (C : Fin n → Fin n → ℝ) (m : Fin n → ℝ)
    (hm : ∀ i, m i = ∑ σ, w σ * u σ i) :
    ∑ σ, w σ * ∑ i, ∑ j, C i j * (u σ i - m i) * (u σ j - m j) =
      ∑ i, ∑ j, C i j * ((∑ σ, w σ * (u σ i * u σ j)) - m i * m j) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ σ, w σ * (C i j * (u σ i - m i) * (u σ j - m j)) =
      C i j * (w σ * (u σ i * u σ j)) - C i j * m j * (w σ * u σ i) -
        C i j * m i * (w σ * u σ j) + C i j * m i * m j * w σ := fun σ => by ring
  rw [Finset.sum_congr rfl (fun σ _ => h σ)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← hm i, ← hm j, hw]
  ring

private theorem frob_le {n : ℕ} (P Q : Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, P i j * Q i j ≤ ∑ i, ∑ j, Q i j ^ 2 + ∑ i, ∑ j, P i j ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (P i j - Q i j)]

private theorem draw_sum {D : Trial} (q : Level) (ω : SKSharp.Path.Point D)
    (f : Configuration D.N → ℝ) :
    ∫ σ, f σ ∂SKSharp.Path.draw D q ω = ∑ σ, SKSharp.Path.weight D q σ ω * f σ :=
  SKSharp.Path.read_sum D q (fun z => f z.2) ω

private theorem unitSpin_apply (D : Trial) (σ : Configuration D.N) (i : Fin D.N) :
    (SKSharp.Path.unitSpin D σ).ofLp i = (Real.sqrt (D.N:ℝ))⁻¹ * Paper.spinSign (σ i) := by
  simp [SKSharp.Path.unitSpin, spinVector]

private noncomputable def cdir (D : Trial) (q : Level) (ω : SKSharp.Path.Point D)
    (σ : Configuration D.N) : Field D.N :=
  (1/2:ℝ) • (SKSharp.Path.unitSpin D σ - ∑ τ, SKSharp.Path.weight D q τ ω • SKSharp.Path.unitSpin D τ)

private theorem cdir_apply (D : Trial) (q : Level) (ω : SKSharp.Path.Point D)
    (σ : Configuration D.N) (i : Fin D.N) :
    (cdir D q ω σ).ofLp i = 1/2 * ((Real.sqrt (D.N:ℝ))⁻¹ * Paper.spinSign (σ i) -
      ∑ τ, SKSharp.Path.weight D q τ ω * ((Real.sqrt (D.N:ℝ))⁻¹ * Paper.spinSign (τ i))) := by
  simp [cdir, unitSpin_apply]

private theorem pointwise_trace {D : Trial} (q p : Level) (ω : SKSharp.Path.Point D)
    (hω : ∀ i : Fin D.N, ∫ σ, Paper.spinSign (σ i) ∂SKSharp.Path.draw D q ω =
      (spinMean D q ω.1).ofLp i) :
    ∑ σ, SKSharp.Path.weight D q σ ω * (4 * SKSharp.Path.covarianceForm D p (cdir D q ω σ) ω) ≤
      SKSharp.Energy.V D q ω + SKSharp.Energy.V D p ω := by
  set c := (Real.sqrt (D.N:ℝ))⁻¹ with hc
  set w := fun σ => SKSharp.Path.weight D q σ ω with hw
  let u : Configuration D.N → Fin D.N → ℝ := fun σ i => c * Paper.spinSign (σ i)
  let m : Fin D.N → ℝ := fun i => ∑ τ, w τ * u τ i
  let Cp := spinCovariance D p ω.1
  let Cq := spinCovariance D q ω.1
  let μ := spinMean D q ω.1
  have hN0 : (0:ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
  have hc2 : c ^ 2 = (D.N:ℝ)⁻¹ := by
    rw [hc, inv_pow, Real.sq_sqrt hN0.le]
  have h1 : ∀ σ, 4 * SKSharp.Path.covarianceForm D p (cdir D q ω σ) ω =
      (∑ i, ∑ j, Cp i j * (u σ i - m i) * (u σ j - m j)) / D.N := by
    intro σ
    unfold SKSharp.Path.covarianceForm
    simp only [cdir_apply]
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [u, m, hw]
    ring
  have hwsum : ∑ σ, w σ = 1 := SKSharp.Path.weight_sum D q ω
  have h3 : ∀ i j, ∑ σ, w σ * (u σ i * u σ j) = c ^ 2 * (Cq i j + μ.ofLp i * μ.ofLp j) := by
    intro i j
    have h := SKSharp.Energy.drawSpin_second D q ω i j
    rw [draw_sum] at h
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [u, hw]
    ring
  have h4 : ∀ i, m i = c * μ.ofLp i := by
    intro i
    have h := hω i
    rw [draw_sum] at h
    simp only [m, u, μ]
    rw [← h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    ring
  have hL : ∑ σ, w σ * (4 * SKSharp.Path.covarianceForm D p (cdir D q ω σ) ω) =
      ∑ i, ∑ j, ((D.N:ℝ)⁻¹ * Cp i j) * ((D.N:ℝ)⁻¹ * Cq i j) := by
    simp_rw [h1, mul_div_assoc', ← Finset.sum_div]
    rw [quad_avg w hwsum u Cp m (fun i => rfl)]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h3, h4, h4, show c * μ.ofLp i * (c * μ.ofLp j) = c ^ 2 * (μ.ofLp i * μ.ofLp j) by ring,
      hc2]
    field_simp
    ring
  have hVp := SKSharp.Energy.V_eq_sum D p ω
  have hVq := SKSharp.Energy.V_eq_sum D q ω
  simp only [SKSharp.Energy.covarianceMatrix, Matrix.smul_apply, smul_eq_mul] at hVp hVq
  change ∑ σ, w σ * _ ≤ _
  rw [hL, hVp, hVq]
  exact frob_le _ _

private theorem cdir_meas {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level)
    (σ : Configuration D.N) :
    Measurable[SKSharp.Path.past D q] (fun ω => cdir D q ω σ) := by
  have h : ∀ τ, Measurable[SKSharp.Path.past D q] (fun ω => SKSharp.Path.weight D q τ ω) :=
    fun τ => (SKSharp.Path.weight_known hN hρ q τ).measurable
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D q
  have hs : Measurable (fun ω => ∑ τ, SKSharp.Path.weight D q τ ω • SKSharp.Path.unitSpin D τ) :=
    Finset.measurable_sum _ fun τ _ => (h τ).smul_const _
  have hc : Measurable (fun _ : SKSharp.Path.Point D => SKSharp.Path.unitSpin D σ) :=
    measurable_const
  unfold cdir
  exact (hc.sub hs).const_smul (1/2:ℝ)

private theorem cdir_norm (D : Trial) (q : Level) (ω : SKSharp.Path.Point D)
    (σ : Configuration D.N) : ‖cdir D q ω σ‖ ≤ 1 := by
  unfold cdir
  have h2 : ‖∑ τ, SKSharp.Path.weight D q τ ω • SKSharp.Path.unitSpin D τ‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [norm_smul, SKSharp.Path.unitSpin_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (SKSharp.Path.weight_nonneg D q _ ω)]
    exact SKSharp.Path.weight_sum D q ω
  rw [norm_smul]
  have h3 := norm_sub_le (SKSharp.Path.unitSpin D σ)
    (∑ τ, SKSharp.Path.weight D q τ ω • SKSharp.Path.unitSpin D τ)
  rw [SKSharp.Path.unitSpin_norm] at h3
  have : ‖(1/2:ℝ)‖ = 1/2 := by norm_num
  rw [this]
  linarith

private theorem read_eq (D : Trial) (q p p' : Level) (ω : SKSharp.Path.Point D) :
    SKSharp.Path.read D q (fun u => (SKSharp.UpperFlank.terminalIncrement D p p' u -
      SKSharp.Path.read D q (SKSharp.UpperFlank.terminalIncrement D p p') u.1) ^ 2) ω =
      ∑ σ, SKSharp.Path.weight D q σ ω *
        (4 * (⟪cdir D q ω σ, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ) ^ 2) := by
  rw [SKSharp.Path.read_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [SKSharp.Path.read_sum]
  unfold SKSharp.UpperFlank.terminalIncrement
  dsimp only
  have key : ⟪cdir D q ω σ, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ =
      1/2 * (⟪SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω, SKSharp.Path.unitSpin D σ⟫_ℝ -
        ∑ τ, SKSharp.Path.weight D q τ ω *
          ⟪SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω, SKSharp.Path.unitSpin D τ⟫_ℝ) := by
    unfold cdir
    simp only [real_inner_smul_left, inner_sub_left, sum_inner]
    simp only [real_inner_comm (SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω)]
    simp only [inner_sub_left]
  rw [key]
  ring

private theorem spread_le {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q p p' : Level}
    (hqp : q ≤ p) (hpp : p ≤ p') {A : SKSharp.Path.Point D → ℝ}
    (hA : StronglyMeasurable[SKSharp.Path.past D p] A) (hAB : MemLp A ⊤ (SKSharp.Path.law D))
    (hA0 : ∀ ω, 0 ≤ A ω) :
    ∫ ω, A ω * SKSharp.Path.read D q (fun u => (SKSharp.UpperFlank.terminalIncrement D p p' u -
      SKSharp.Path.read D q (SKSharp.UpperFlank.terminalIncrement D p p') u.1) ^ 2) ω
        ∂SKSharp.Path.law D ≤
      ∫ ω, A ω * (SKSharp.Energy.V D q ω + SKSharp.Energy.V D p ω) ∂SKSharp.Path.law D := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by
    unfold SKSharp.Path.law; infer_instance
  let F := fun (σ : Configuration D.N) ω => A ω * SKSharp.Path.weight D q σ ω *
    (4 * (⟪cdir D q ω σ, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ) ^ 2)
  let G := fun (σ : Configuration D.N) ω => A ω * SKSharp.Path.weight D q σ ω *
    (4 * SKSharp.Path.covarianceForm D p (cdir D q ω σ) ω)
  have hmono := SKSharp.Path.pastMono D hqp
  have hamb := SKSharp.Path.pastLe hN hρ p
  have hH : ∀ σ, StronglyMeasurable[SKSharp.Path.past D p]
      (fun ω => A ω * SKSharp.Path.weight D q σ ω) := fun σ =>
    hA.mul ((SKSharp.Path.weight_known hN hρ q σ).mono hmono)
  have hHB : ∀ σ, MemLp (fun ω => A ω * SKSharp.Path.weight D q σ ω) ⊤ (SKSharp.Path.law D) :=
    fun σ => bmul hAB (SKSharp.Path.weight_bound D q σ)
  have hH0 : ∀ σ ω, 0 ≤ A ω * SKSharp.Path.weight D q σ ω := fun σ ω =>
    mul_nonneg (hA0 ω) (SKSharp.Path.weight_nonneg D q σ ω)
  have hVm : ∀ σ, Measurable[SKSharp.Path.past D p] (fun ω => cdir D q ω σ) := fun σ =>
    (cdir_meas hN hρ q σ).mono hmono le_rfl
  have hstep : ∀ σ, ∫ ω, F σ ω ∂SKSharp.Path.law D ≤ ∫ ω, G σ ω ∂SKSharp.Path.law D := by
    intro σ
    have h := incr_le_form hN hρ hpp (hVm σ) (fun ω => cdir_norm D q ω σ) (hH σ) (hHB σ) (hH0 σ)
    have e1 : (fun ω => F σ ω) = fun ω => 4 * (A ω * SKSharp.Path.weight D q σ ω *
        (⟪cdir D q ω σ, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ) ^ 2) := by
      funext ω; simp only [F]; ring
    have e2 : (fun ω => G σ ω) = fun ω => 4 * (A ω * SKSharp.Path.weight D q σ ω *
        SKSharp.Path.covarianceForm D p (cdir D q ω σ) ω) := by
      funext ω; simp only [G]; ring
    rw [e1, e2, integral_const_mul, integral_const_mul]
    linarith
  have hx' : Measurable (SKSharp.Path.x D p') :=
    (SKSharp.Energy.x_past D hN hρ p').mono (SKSharp.Path.pastLe hN hρ p') le_rfl
  have hx : Measurable (SKSharp.Path.x D p) :=
    (SKSharp.Energy.x_past D hN hρ p).mono hamb le_rfl
  have hI : ∀ σ, MemLp (fun ω => 4 * (⟪cdir D q ω σ,
      SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ) ^ 2) ⊤ (SKSharp.Path.law D) := by
    intro σ
    have hm : Measurable (fun ω => 4 * (⟪cdir D q ω σ,
        SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ) ^ 2) :=
      ((((hVm σ).mono hamb le_rfl).inner (hx'.sub hx)).pow_const 2).const_mul 4
    refine MemLp.of_bound hm.aestronglyMeasurable 16 (Eventually.of_forall fun ω => ?_)
    have h1 : |⟪cdir D q ω σ, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ| ≤ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have h2 := norm_sub_le (SKSharp.Path.x D p' ω) (SKSharp.Path.x D p ω)
      have h3 := SKSharp.Path.meanNorm D p' ω
      have h4 := SKSharp.Path.meanNorm D p ω
      have h5 := cdir_norm D q ω σ
      have h6 : 0 ≤ ‖SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω‖ := norm_nonneg _
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h7 := sq_abs (⟪cdir D q ω σ, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ)
    have h8 := abs_nonneg (⟪cdir D q ω σ, SKSharp.Path.x D p' ω - SKSharp.Path.x D p ω⟫_ℝ)
    nlinarith
  have hFi : ∀ σ, Integrable (F σ) (SKSharp.Path.law D) := fun σ =>
    (bmul (hHB σ) (hI σ)).integrable le_top
  have hGi : ∀ σ, Integrable (G σ) (SKSharp.Path.law D) := by
    intro σ
    have hQ := (SKSharp.Energy.weightedCovariance_quadratic D hN hρ p (hVm σ)
      (fun ω => cdir_norm D q ω σ) (hH σ) (hHB σ)).1
    exact (bmul (hHB σ) (hQ.const_mul 4)).integrable le_top
  have hR : Integrable (fun ω => A ω * (SKSharp.Energy.V D q ω + SKSharp.Energy.V D p ω))
      (SKSharp.Path.law D) :=
    (bmul hAB ((SKSharp.Energy.V_memLp_top D hN hρ q).add
      (SKSharp.Energy.V_memLp_top D hN hρ p))).integrable le_top
  have hL : (fun ω => A ω * SKSharp.Path.read D q (fun u =>
      (SKSharp.UpperFlank.terminalIncrement D p p' u -
        SKSharp.Path.read D q (SKSharp.UpperFlank.terminalIncrement D p p') u.1) ^ 2) ω) =
      fun ω => ∑ σ, F σ ω := by
    funext ω
    rw [read_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [F]; ring
  rw [hL, integral_finsetSum _ (fun σ _ => hFi σ)]
  refine (Finset.sum_le_sum fun σ _ => hstep σ).trans ?_
  rw [← integral_finsetSum _ (fun σ _ => hGi σ)]
  refine integral_mono_ae (integrable_finsetSum _ fun σ _ => hGi σ) hR ?_
  filter_upwards [SKSharp.Energy.drawSpin_first D hρ q] with ω hω
  have h := pointwise_trace q p ω hω
  have e : ∑ σ, G σ ω = A ω * ∑ σ, SKSharp.Path.weight D q σ ω *
      (4 * SKSharp.Path.covarianceForm D p (cdir D q ω σ) ω) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [G]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (hA0 ω)

section Comb
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Placement SKSharp.Heat.CompactShape
open SKSharp.Heat.MarkedNames

private theorem comb_ordered {X : Type} :
    ∀ (B : Observations X) (a : ClockLevel), B.Pairwise (fun e f => e.1 ≤ f.1) →
      (∀ e ∈ B, a ≤ e.1) → (comb B).ordered a
  | [], _, _, _ => trivial
  | (q,_,_)::s, a, hp, ha => by
    rw [List.pairwise_cons] at hp
    refine ⟨ha _ (List.mem_cons_self), ?_⟩
    exact comb_ordered s q hp.2 (fun e he => hp.1 e he)

private theorem comb_cut {X : Type} (p : Level) :
    ∀ (B : Observations X) (a : ClockLevel), a ≤ p → (∀ e ∈ B, e.1 ≤ p) → (comb B).cut a ≤ p
  | [], _, ha, _ => ha
  | (q,_,_)::s, _, _, hB =>
    comb_cut p s q (hB _ List.mem_cons_self) (fun e he => hB e (List.mem_cons_of_mem _ he))

private theorem side_meas (D : Trial) {j : ℕ} (u : Fin j → Level) (hu : Monotone u) (p : Level)
    (hp : ∀ i, u i ≤ p) (F : SideOutcome D.N (comb (SKSharp.jointPast u)) → ℝ) :
    Measurable[SKSharp.Path.past D p] (fun ω : SKSharp.Path.Point D =>
      ∫ z, F z ∂(comb (SKSharp.jointPast u)).trialSideKernel D ω) := by
  refine trialSideRead_adapted D p _ 0 ?_ ?_ F
  · refine comb_ordered _ 0 ?_ ?_
    · unfold SKSharp.jointPast
      rw [List.pairwise_ofFn]
      intro i i' hii
      exact hu hii.le
    · intro e _
      exact e.1.2.1
  · refine comb_cut p _ 0 (p.2.1) ?_
    intro e he
    unfold SKSharp.jointPast at he
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
    exact hp i

private theorem comb_labels {X : Type} (B : Observations X) :
    (comb B).labels = (↑(B.flatMap fun z => [z.2.1, z.2.2]) : Multiset X) := by
  induction B with
  | nil => simp [comb, Spine.labels]
  | cons h B ih =>
      obtain ⟨q, a, b⟩ := h
      simp only [List.flatMap_cons, comb, Spine.labels,
        CompactTree.forestLabels, CompactTree.labels, CompactTree.twig, ih,
        zero_add, add_zero, List.cons_append, List.nil_append,
        ← Multiset.cons_coe, Multiset.cons_add]

private theorem joint_nodup {j : ℕ} (u : Fin j → Level) :
    ((SKSharp.jointPast u).flatMap fun z => [z.2.1, z.2.2]).Nodup := by
  unfold SKSharp.jointPast
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp
  · rw [List.pairwise_ofFn]
    intro a b hab x hx hy
    simp at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> simp_all

private theorem comb_locate {X : Type} (B : Observations X) :
    ∀ z ∈ B, Nonempty (SideSlot z.1 (Spine.two z.2.1 z.2.2) (comb B)) := by
  induction B with
  | nil =>
    intro z hz
    cases hz
  | cons h s ih =>
    intro z hz
    obtain ⟨q, c, d⟩ := h
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ⟨SideSlot.left (comb s) .nil⟩
    · obtain ⟨j⟩ := ih z hz'
      exact ⟨SideSlot.step j⟩

private theorem charge_side (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {j : ℕ}
    (u : Fin j → Level) (b : Fin j) (P : Level) (hb : u b ≤ P) (w : ℝ) (k : ℕ) :
    (fun ω : SKSharp.Path.Point D => ∫ y, |(overlap D.N
        (readSideName D (comb (SKSharp.jointPast u)) y (.inl (some b, false)))
        (readSideName D (comb (SKSharp.jointPast u)) y (.inl (some b, true))) -
          expectedSelfOverlap D (u b)) / w| ^ k
        ∂(comb (SKSharp.jointPast u)).trialSideKernel D ω) =ᵐ[SKSharp.Path.law D]
      SKSharp.Heat.Sites.pairProjection D P (u b) w k := by
  classical
  let S := comb (SKSharp.jointPast u)
  let x : Name (SKSharp.JointName j) := .inl (some b, false)
  let y : Name (SKSharp.JointName j) := .inl (some b, true)
  have hmem : ((u b : ClockLevel), x, y) ∈ SKSharp.jointPast u := by
    unfold SKSharp.jointPast
    exact List.mem_ofFn.mpr ⟨b, rfl⟩
  obtain ⟨i⟩ := comb_locate _ _ hmem
  have hxy : x ≠ y := by simp [x, y]
  have hn : (forestShapeLabels S.sideShape).Nodup := by
    rw [sideShape_labels, comb_labels]
    exact joint_nodup u
  have hmin : min P (u b) = u b := min_eq_right hb
  have i' : SideSlot (min P (u b)) (Spine.two x y) S := by rw [hmin]; exact i
  let c : SidePairSlot P (u b) S := ⟨Spine.two x y, i', by rw [hmin]; exact ⟨trivial, trivial, trivial⟩,
    x, y, hxy, by
      intro z hz
      have hz' : z = x ∨ z = y := by simpa using hz
      rcases hz' with rfl | rfl
      · simp [Spine.two, CompactTree.twig, forestShapeOf, CompactShape.shapeOf, forestShapeLabels,
          shapeLabels, hxy]
      · simp [Spine.two, CompactTree.twig, forestShapeOf, CompactShape.shapeOf, forestShapeLabels,
          shapeLabels, hxy.symm],
    .inr ⟨hmin, by simp [Spine.two, CompactTree.twig, CompactForest.trimKeep, CompactTree.trimKeep]⟩⟩
  have h := c.charge_marginal D hN hρ w k
  refine Filter.EventuallyEq.trans (Eventually.of_forall fun ω => ?_) h
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [c.charge_eq_names D w z hn]

private theorem kernel_bound (D : Trial) {X : Type} (S : Spine X) (F : SideOutcome D.N S → ℝ) :
    ∃ C : ℝ, ∀ ω, |∫ z, F z ∂S.trialSideKernel D ω| ≤ C := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := S.trialSideKernel_markov D
  obtain ⟨C, hC⟩ := (Set.finite_range (fun z => ‖F z‖)).bddAbove
  refine ⟨C, fun ω => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := S.trialSideKernel D ω) (C := C)
    (Eventually.of_forall fun z => hC (Set.mem_range_self z))
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at h
  exact h

private theorem kernel_add (D : Trial) {X : Type} (S : Spine X) {ι : Type*} [Fintype ι]
    (F : ι → SideOutcome D.N S → ℝ) (ω : SKSharp.Path.Point D) :
    ∫ z, (1 + ∑ b, F b z) ∂S.trialSideKernel D ω = 1 + ∑ b, ∫ z, F b z ∂S.trialSideKernel D ω := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  have : IsProbabilityMeasure (S.trialSideKernel D ω) :=
    (S.trialSideKernel_markov D).isProbabilityMeasure ω
  rw [integral_add (integrable_const _) (integrable_finsetSum _ fun b _ => Integrable.of_finite),
    integral_finsetSum _ (fun b _ => Integrable.of_finite)]
  simp

end Comb

private theorem spinCov_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) (i j : Fin D.N) :
    Measurable[SKSharp.Path.past D u] (fun ω : SKSharp.Path.Point D => spinCovariance D u ω.1 i j) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D u
  have hR : StronglyMeasurable[SKSharp.Path.past D u] (SKSharp.Path.read D u
      (fun z : SKSharp.Path.Branch D => Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j))) :=
    SKSharp.Path.read_known hN hρ (le_refl u) (fun σ => by
      dsimp only
      exact measurable_const)
  have hs : Real.sqrt (D.N:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hmean : ∀ (ω : SKSharp.Path.Point D) (k : Fin D.N),
      spinMean D u ω.1 k = Real.sqrt (D.N:ℝ) * (SKSharp.Path.x D u ω) k := by
    intro ω k
    change spinMean D u ω.1 k = Real.sqrt (D.N:ℝ) * ((Real.sqrt (D.N:ℝ))⁻¹ * spinMean D u ω.1 k)
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hsq : Real.sqrt (D.N:ℝ) * Real.sqrt (D.N:ℝ) = (D.N:ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  have key : (fun ω : SKSharp.Path.Point D => spinCovariance D u ω.1 i j) = fun ω =>
      SKSharp.Path.read D u (fun z : SKSharp.Path.Branch D =>
        Paper.spinSign (z.2 i) * Paper.spinSign (z.2 j)) ω
        - (D.N:ℝ) * ((SKSharp.Path.x D u ω) i * (SKSharp.Path.x D u ω) j) := by
    funext ω
    have h := SKSharp.Energy.drawSpin_second D u ω i j
    unfold SKSharp.Path.read
    dsimp only
    rw [h, hmean ω i, hmean ω j]
    linear_combination (-((SKSharp.Path.x D u ω) i * (SKSharp.Path.x D u ω) j)) * hsq
  have hxi : ∀ k : Fin D.N,
      Measurable (fun ω : SKSharp.Path.Point D => (SKSharp.Path.x D u ω) k) := fun k =>
    (EuclideanSpace.proj k).continuous.measurable.comp (SKSharp.Energy.x_past D hN hρ u)
  rw [key]
  exact hR.measurable.sub (measurable_const.mul ((hxi i).mul (hxi j)))

private theorem V_past {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (u : Level) :
    Measurable[SKSharp.Path.past D u] (fun ω : SKSharp.Path.Point D => SKSharp.Energy.V D u ω) := by
  let _ : MeasurableSpace (SKSharp.Path.Point D) := SKSharp.Path.past D u
  have e : (fun ω : SKSharp.Path.Point D => SKSharp.Energy.V D u ω) = fun ω =>
      ∑ i : Fin D.N, ∑ j : Fin D.N, ((D.N:ℝ)⁻¹ * spinCovariance D u ω.1 i j)^2 := by
    funext ω
    rw [SKSharp.Energy.V_eq_sum]
    simp only [SKSharp.Energy.covarianceMatrix, Matrix.smul_apply, smul_eq_mul]
  rw [e]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (measurable_const.mul (spinCov_past hN hρ u i j)).pow_const 2

private theorem sidePair_memLp {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) (W : ℝ)
    (m : ℕ) : MemLp (SKSharp.Path.sidePair D q W m) ⊤ (SKSharp.Path.law D) :=
  MemLp.of_bound ((SKSharp.Sides.side_known hN hρ q W m).mono
    (SKSharp.Path.pastLe hN hρ q) le_rfl).aestronglyMeasurable
    ((2/|W|)^m) (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (SKSharp.Path.sidePair_nonneg D q W m ω)]
      exact SKSharp.Path.sidePair_bound D q W m ω)

private theorem pp_of_le {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q p : Level} (hqp : q ≤ p)
    (W : ℝ) (m : ℕ) :
    SKSharp.Heat.Sites.pairProjection D p q W m =ᵐ[SKSharp.Path.law D]
      SKSharp.Path.sidePair D q W m := by
  have h := SKSharp.Energy.pairProjection_eq_cut D hN hρ p q W m
  rw [min_eq_right hqp] at h
  rw [condExp_of_stronglyMeasurable (SKSharp.Path.pastLe hN hρ q)
    (SKSharp.Sides.side_known hN hρ q W m).stronglyMeasurable
    ((sidePair_memLp hN hρ q W m).integrable le_top)] at h
  exact h

private theorem condExp_pull {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0) {F T : Ω → ℝ}
    (hT : StronglyMeasurable[m] T) (hTi : MemLp T ⊤ μ) (hF : MemLp F ⊤ μ) :
    ∫ ω, (μ[F|m]) ω * T ω ∂μ = ∫ ω, F ω * T ω ∂μ := by
  have hFi : Integrable F μ := hF.integrable le_top
  have hTF : Integrable (T * F) μ := (hTi.fun_mul hF).integrable le_top
  have h1 := condExp_mul_of_stronglyMeasurable_left hT hTF hFi
  calc ∫ ω, (μ[F|m]) ω * T ω ∂μ = ∫ ω, (μ[T * F|m]) ω ∂μ := by
        apply integral_congr_ae
        filter_upwards [h1] with ω hω
        simp only [Pi.mul_apply] at hω
        rw [hω]
        ring
    _ = ∫ ω, (T * F) ω ∂μ := integral_condExp hm
    _ = ∫ ω, F ω * T ω ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          simp only [Pi.mul_apply]
          ring

private theorem pp_trace {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q P : Level} (t : Level)
    (hqP : q ≤ P) (W : ℝ) (k : ℕ) {J : SKSharp.Path.Point D → ℝ}
    (hJ : J =ᵐ[SKSharp.Path.law D] SKSharp.Heat.Sites.pairProjection D P q W k) :
    ∫ ω, J ω * SKSharp.Energy.V D t ω ∂SKSharp.Path.law D =
      ∫ ω, SKSharp.Heat.Sites.pairProjection D t q W k ω * SKSharp.Energy.V D t ω
        ∂SKSharp.Path.law D := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by
    unfold SKSharp.Path.law; infer_instance
  have hJ' : J =ᵐ[SKSharp.Path.law D] SKSharp.Path.sidePair D q W k :=
    hJ.trans (pp_of_le hN hρ hqP W k)
  have hL : ∫ ω, J ω * SKSharp.Energy.V D t ω ∂SKSharp.Path.law D =
      ∫ ω, SKSharp.Path.sidePair D q W k ω * SKSharp.Energy.V D t ω ∂SKSharp.Path.law D := by
    apply integral_congr_ae
    filter_upwards [hJ'] with ω h1
    simp only [h1]
  rw [hL]
  rcases le_total q t with hle2 | hle2
  · apply integral_congr_ae
    filter_upwards [pp_of_le hN hρ hle2 W k] with ω hω
    simp only [hω]
  · have hce := SKSharp.Energy.pairProjection_eq_cut D hN hρ t q W k
    rw [min_eq_left hle2] at hce
    have hpull := condExp_pull (SKSharp.Path.pastLe hN hρ t) (V_past hN hρ t).stronglyMeasurable
      (SKSharp.Energy.V_memLp_top D hN hρ t) (sidePair_memLp hN hρ q W k)
    rw [← hpull]
    apply integral_congr_ae
    filter_upwards [hce] with ω hω
    simp only [hω]

private theorem trace_split {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {ι : Type*} [Fintype ι]
    (A : SKSharp.Path.Point D → ℝ) (J : ι → SKSharp.Path.Point D → ℝ)
    (hA : ∀ ω, A ω = 1 + ∑ b, J b ω) (hJ : ∀ b, MemLp (J b) ⊤ (SKSharp.Path.law D))
    (q p : Level) :
    ∫ ω, A ω * (SKSharp.Energy.V D q ω + SKSharp.Energy.V D p ω) ∂SKSharp.Path.law D =
      ∫ ω, SKSharp.Energy.V D q ω ∂SKSharp.Path.law D +
        ∫ ω, SKSharp.Energy.V D p ω ∂SKSharp.Path.law D +
        ∑ b, (∫ ω, J b ω * SKSharp.Energy.V D q ω ∂SKSharp.Path.law D +
          ∫ ω, J b ω * SKSharp.Energy.V D p ω ∂SKSharp.Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (SKSharp.Path.law D) := by
    unfold SKSharp.Path.law; infer_instance
  have hVq := SKSharp.Energy.V_memLp_top D hN hρ q
  have hVp := SKSharp.Energy.V_memLp_top D hN hρ p
  have hIq : ∀ b, Integrable (fun ω => J b ω * SKSharp.Energy.V D q ω) (SKSharp.Path.law D) :=
    fun b => (bmul (hJ b) hVq).integrable le_top
  have hIp : ∀ b, Integrable (fun ω => J b ω * SKSharp.Energy.V D p ω) (SKSharp.Path.law D) :=
    fun b => (bmul (hJ b) hVp).integrable le_top
  have e : (fun ω => A ω * (SKSharp.Energy.V D q ω + SKSharp.Energy.V D p ω)) = fun ω =>
      (SKSharp.Energy.V D q ω + SKSharp.Energy.V D p ω) +
        ∑ b, (J b ω * SKSharp.Energy.V D q ω + J b ω * SKSharp.Energy.V D p ω) := by
    funext ω
    rw [hA, add_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h1 : Integrable (fun ω => SKSharp.Energy.V D q ω + SKSharp.Energy.V D p ω)
      (SKSharp.Path.law D) := (hVq.integrable le_top).add (hVp.integrable le_top)
  have h2 : ∀ b, Integrable (fun ω => J b ω * SKSharp.Energy.V D q ω +
      J b ω * SKSharp.Energy.V D p ω) (SKSharp.Path.law D) := fun b => (hIq b).add (hIp b)
  have h3 : Integrable (fun ω => ∑ b, (J b ω * SKSharp.Energy.V D q ω +
      J b ω * SKSharp.Energy.V D p ω)) (SKSharp.Path.law D) :=
    integrable_finsetSum _ fun b _ => h2 b
  rw [e, integral_add h1 h3, integral_add (hVq.integrable le_top) (hVp.integrable le_top),
    integral_finsetSum _ (fun b _ => h2 b)]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  exact integral_add (hIq b) (hIp b)

section SampleFacts
open SKSharp.Low SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Placement

private theorem shift_mono_aux {r : ℝ} (hr : 0 ≤ r) {i d : ℕ} (h : i ≤ d) :
    SKSharp.LowerFork.shift r i ≤ SKSharp.LowerFork.shift r d := by
  unfold SKSharp.LowerFork.shift
  have hexp : 32 * (i + 1) ^ 2 ≤ 32 * (d + 1) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)
  have h2 : (2:ℝ) ^ (32 * (i + 1) ^ 2) ≤ (2:ℝ) ^ (32 * (d + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) hr)

private theorem shift_nonneg_aux {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    0 ≤ SKSharp.LowerFork.shift r j := by
  unfold SKSharp.LowerFork.shift
  exact mul_nonneg (mul_nonneg (by norm_num) hr) (by positivity)

private theorem stage_window {r u W : ℝ} {j d : ℕ} (hr : 0 ≤ r) (hjd : j ≤ d)
    (h : SKSharp.Sides.Stage r j u W) :
    0 ≤ u ∧ u ≤ 2 * SKSharp.LowerFork.shift r d := by
  unfold SKSharp.Sides.Stage at h
  rcases h with ⟨hu, _⟩ | ⟨i, hi, hu, _⟩
  · subst hu
    exact ⟨le_rfl, by linarith [shift_nonneg_aux hr d]⟩
  · have hm := shift_mono_aux hr (hi.trans hjd)
    exact ⟨hu.1, hu.2.trans (by linarith)⟩

private theorem tm_mono {u v : ℝ} (x : ℝ) (h : u ≤ v) :
    SKSharp.LowerFork.translatedMark u x ≤ SKSharp.LowerFork.translatedMark v x :=
  monotone_projIcc zero_le_one (by linarith : x + u ≤ x + v)

private theorem depth_row (s : History.Word) : depth (row s) = s.length := by
  simp [depth, row]

private theorem offset_row {P : Parameters} (X : Sample P) (s : History.Word) (e : Bool) :
    X.offset (row s) e = if e then 2 * SKSharp.LowerFork.shift X.r s.length
      else SKSharp.LowerFork.shift X.r s.length := by
  cases s <;> simp [row, Sample.offset]

private theorem row_length (s : History.Word) : (row s).length = s.length + 1 := by
  simp [row]

private theorem old_le_end {P : Parameters} (X : Sample P) (hCh : X.Charts) (s : History.Word)
    (hs : s.length < X.d) (x : ℝ) :
    Monotone (X.past (row s) x) ∧ (∀ a, X.offOld s x a ≤ X.offEnd s false x) ∧
      X.offEnd s false x ≤ X.offEnd s true x := by
  have hdep : depth (row s) ≤ X.d := by rw [depth_row]; omega
  obtain ⟨hsm, hgap⟩ := hCh.gap (row s) hdep
  have hr : 0 ≤ X.r := (SKSharp.radius_pos (by have := X.hn; omega)).le
  refine ⟨fun i j hij => tm_mono x (hsm.monotone hij), fun a => tm_mono x ?_, tm_mono x ?_⟩
  · linarith [hgap a]
  · rw [offset_row, offset_row]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    linarith [shift_nonneg_aux hr s.length]

private noncomputable def chargePow {P : Parameters} (X : Sample P) (s : History.Word) (x : ℝ)
    (b : OffIndex s) (ω : SKSharp.Path.Point X.D) : ℝ :=
  ∫ y, |X.charge (row s) b x (fun o =>
      readSideName X.D (comb (SKSharp.jointPast (X.past (row s) x))) y (.inl o))| ^ (offOrder s)
    ∂(comb (SKSharp.jointPast (X.past (row s) x))).trialSideKernel X.D ω

private theorem weight_facts {P : Parameters} (X : Sample P) (hCh : X.Charts) (s : History.Word)
    (hs : s.length < X.d) (x : ℝ) :
    StronglyMeasurable[SKSharp.Path.past X.D (X.offEnd s false x)] (X.offWeight s x) ∧
      MemLp (X.offWeight s x) ⊤ (SKSharp.Path.law X.D) ∧ (∀ ω, 0 ≤ X.offWeight s x ω) ∧
      (∀ ω, X.offWeight s x ω = 1 + ∑ b, chargePow X s x b ω) ∧
      (∀ b, MemLp (chargePow X s x b) ⊤ (SKSharp.Path.law X.D)) ∧
      (∀ b, chargePow X s x b =ᵐ[SKSharp.Path.law X.D]
        SKSharp.Heat.Sites.pairProjection X.D (X.offEnd s false x) (X.offOld s x b)
          (X.widths (row s) b) (offOrder s)) := by
  have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  obtain ⟨hmono, hle, -⟩ := old_le_end X hCh s hs x
  let p := X.offEnd s false x
  let u := X.past (row s) x
  have hamb := SKSharp.Path.pastLe hN2 hρ p
  have hW : StronglyMeasurable[SKSharp.Path.past X.D p] (X.offWeight s x) :=
    (side_meas X.D u hmono p hle _).stronglyMeasurable
  have hWm : Measurable (X.offWeight s x) := (hW.mono hamb).measurable
  obtain ⟨CW, hCW⟩ := kernel_bound X.D (comb (SKSharp.jointPast u))
    (fun y => 1 + ∑ a, |X.charge (row s) a x (fun o =>
      readSideName X.D (comb (SKSharp.jointPast u)) y (.inl o))| ^ (offOrder s))
  have hJm : ∀ b, Measurable (chargePow X s x b) := fun b =>
    ((side_meas X.D u hmono p hle _).mono hamb le_rfl)
  refine ⟨hW, ?_, ?_, ?_, ?_, ?_⟩
  · refine MemLp.of_bound hWm.aestronglyMeasurable CW (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hCW ω
  · intro ω
    exact integral_nonneg fun y => by positivity
  · intro ω
    exact kernel_add X.D (comb (SKSharp.jointPast u)) _ ω
  · intro b
    obtain ⟨Cb, hCb⟩ := kernel_bound X.D (comb (SKSharp.jointPast u))
      (fun y => |X.charge (row s) b x (fun o =>
        readSideName X.D (comb (SKSharp.jointPast u)) y (.inl o))| ^ (offOrder s))
    refine MemLp.of_bound (hJm b).aestronglyMeasurable Cb (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact hCb ω
  · intro b
    exact charge_side X.D hN2 hρ u b p (hle b) (X.widths (row s) b) (offOrder s)

private theorem spread_facts {P : Parameters} (X : Sample P) (hCh : X.Charts) (s : History.Word)
    (hs : s.length < X.d) (x : ℝ) (a : OffIndex s) :
    0 ≤ X.offSpread s a x ∧ X.offSpread s a x ≤ X.offTrace s a x := by
  have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  obtain ⟨-, hle, hpp⟩ := old_le_end X hCh s hs x
  obtain ⟨hW, hWB, hW0, -⟩ := weight_facts X hCh s hs x
  refine ⟨?_, ?_⟩
  · unfold Sample.offSpread
    refine integral_nonneg fun ω => mul_nonneg (hW0 ω) ?_
    rw [SKSharp.Path.read_sum]
    exact Finset.sum_nonneg fun σ _ =>
      mul_nonneg (SKSharp.Path.weight_nonneg _ _ _ _) (sq_nonneg _)
  · exact spread_le hN2 hρ (hle a) hpp hW hWB hW0

private noncomputable def ppf {P : Parameters} (X : Sample P) (s : History.Word) (t : Level)
    (b : OffIndex s) (x : ℝ) : ℝ :=
  ∫ ω, SKSharp.Heat.Sites.pairProjection X.D t (X.offOld s x b) (X.widths (row s) b) (offOrder s) ω *
    SKSharp.Energy.V X.D t ω ∂SKSharp.Path.law X.D

private theorem trace_eq {P : Parameters} (X : Sample P) (hCh : X.Charts) (s : History.Word)
    (hs : s.length < X.d) (x : ℝ) (a : OffIndex s) :
    X.offTrace s a x = ∫ ω, SKSharp.Energy.V X.D (X.offOld s x a) ω ∂SKSharp.Path.law X.D +
      ∫ ω, SKSharp.Energy.V X.D (X.offEnd s false x) ω ∂SKSharp.Path.law X.D +
      ∑ b, (ppf X s (X.offOld s x a) b x + ppf X s (X.offEnd s false x) b x) := by
  have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have hρ : 0 < X.D.ρ := X.ht.1
  obtain ⟨-, hle, -⟩ := old_le_end X hCh s hs x
  obtain ⟨-, -, -, hA, hJ, hJpp⟩ := weight_facts X hCh s hs x
  unfold Sample.offTrace
  rw [trace_split hN2 hρ _ _ hA hJ]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold ppf
  rw [pp_trace hN2 hρ _ (hle b) _ _ (hJpp b), pp_trace hN2 hρ _ (hle b) _ _ (hJpp b)]

private theorem thermal_eq {P : Parameters} (X : Sample P) (q : Level) :
    physicalThermalSquare X.D q = ∫ ω, SKSharp.Energy.V X.D q ω ∂SKSharp.Path.law X.D +
      2 * SKUpper.longitudinal X.D q := by
  have hN2 : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  rw [(SKSharp.native.thermal.1 X.D hN2 X.ht.1).2 q, SKSharp.Thermal.meanV_eq_trace]

private theorem prescribed_le {P : Parameters} (X : Sample P) (hCh : X.Charts) (s : History.Word)
    (hs : s.length < X.d) (x : ℝ) :
    X.offPrescribed s x ≤ ∑ a : OffIndex s,
      (2 * ∫ ω, SKSharp.Energy.V X.D (X.offOld s x a) ω ∂SKSharp.Path.law X.D +
        ∫ ω, SKSharp.Energy.V X.D (X.offEnd s false x) ω ∂SKSharp.Path.law X.D +
        2 * SKUpper.longitudinal X.D (X.offOld s x a) +
        ∑ b, (ppf X s (X.offOld s x a) b x + ppf X s (X.offEnd s false x) b x)) := by
  unfold Sample.offPrescribed
  refine Finset.sum_le_sum fun a _ => ?_
  have h := (spread_facts X hCh s hs x a).2
  rw [trace_eq X hCh s hs x a] at h
  rw [thermal_eq X]
  linarith

private theorem maj_sum {ι : Type*} (S : Finset ι) {χ : Measure ℝ} {F : ι → ℝ → ℝ} {C : ι → ℝ}
    (h : ∀ i ∈ S, SKSharp.Moving.Majorant χ (F i) (C i)) :
    SKSharp.Moving.Majorant χ (fun x => ∑ i ∈ S, F i x) (∑ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0, integrable_zero _ _ _, by simp, Eventually.of_forall fun _ => ?_⟩
    simp
  | insert i S hi ih =>
    have h1 := h i (Finset.mem_insert_self i S)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi]
    refine (h1.add h2).mono (Eventually.of_forall fun x => le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [Finset.sum_insert hi]

private theorem count_le (d : ℕ) :
    ((d:ℝ) + 1) * (5 + 2 * ((d:ℝ) + 1)) ≤ (2:ℝ) ^ (4 * (d + 1) ^ 2) := by
  have hN : (d + 1) * (5 + 2 * (d + 1)) ≤ 2 ^ (4 * (d + 1) ^ 2) := by
    have hm : (d + 1) ^ 2 < 2 ^ ((d + 1) ^ 2) := Nat.lt_two_pow_self
    have h1 : (d + 1) * (5 + 2 * (d + 1)) ≤ 7 * (d + 1) ^ 2 := by nlinarith
    have h2 : 1 ≤ (d + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos d)
    have h3 : 2 ^ ((d + 1) ^ 2 + 3) ≤ 2 ^ (4 * (d + 1) ^ 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add] at h3
    omega
  exact_mod_cast hN

private theorem price_mono' (d : ℕ) {i j : ℕ} (h : i ≤ j) :
    SKSharp.Sides.price d i ≤ SKSharp.Sides.price d j := by
  unfold SKSharp.Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private theorem bound_le (d : ℕ) {Cu PI r : ℝ} {K0 C : ℕ} (hr : 0 ≤ r)
    (hCu : Cu ≤ SKSharp.Sides.price d K0) (hPI : PI ≤ SKSharp.Sides.price d K0)
    (hC : K0 + 4 ≤ C) :
    ((d:ℝ) + 1) * (2 * (Cu * r ^ 3) + Cu * r ^ 3 + 2 * (Cu * r ^ 3) +
      ((d:ℝ) + 1) * (PI * r ^ 3 + PI * r ^ 3)) ≤ SKSharp.Sides.price d C * r ^ 3 := by
  have hP := SKSharp.Sides.price_pos d K0
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr 3
  have hd : (0:ℝ) ≤ (d:ℝ) + 1 := by positivity
  have e : SKSharp.Sides.price d (K0 + 4) =
      SKSharp.Sides.price d K0 * (2:ℝ) ^ (4 * (d + 1) ^ 2) := by
    unfold SKSharp.Sides.price
    rw [← pow_add]
    congr 1
    ring
  have hc := count_le d
  have hmono := price_mono' d hC
  calc ((d:ℝ) + 1) * (2 * (Cu * r ^ 3) + Cu * r ^ 3 + 2 * (Cu * r ^ 3) +
        ((d:ℝ) + 1) * (PI * r ^ 3 + PI * r ^ 3))
      = ((d:ℝ) + 1) * (5 * Cu + 2 * ((d:ℝ) + 1) * PI) * r ^ 3 := by ring
    _ ≤ ((d:ℝ) + 1) * (5 * SKSharp.Sides.price d K0 +
          2 * ((d:ℝ) + 1) * SKSharp.Sides.price d K0) * r ^ 3 := by gcongr
    _ = (((d:ℝ) + 1) * (5 + 2 * ((d:ℝ) + 1))) * SKSharp.Sides.price d K0 * r ^ 3 := by ring
    _ ≤ (2:ℝ) ^ (4 * (d + 1) ^ 2) * SKSharp.Sides.price d K0 * r ^ 3 := by gcongr
    _ = SKSharp.Sides.price d (K0 + 4) * r ^ 3 := by rw [e]; ring
    _ ≤ SKSharp.Sides.price d C * r ^ 3 := by gcongr

private theorem clock_bound {P : Parameters} (X : Sample P) {g : ℕ} (hGeo : X.Geo g)
    (hCh : X.Charts) {Kc C : ℕ} {A : ℝ} (hA : 0 < A) (hC : Kc ≤ C)
    (hKc : 4320 / (P.β ^ 2 * (A * P.J.a) ^ 2) < 2 ^ Kc)
    (HC : ∀ y ∈ Icc (P.J.a / 2 / 2) 1, A * y ≤ SKUpper.cdf X.D y)
    (s : History.Word) (hs : s.length < X.d) (x : ℝ) (hx : x ∈ X.region) (a : OffIndex s) :
    4320 ≤ 2 ^ C * (X.widths (row s) a) ^ 2 *
      elapsedClock X.D (X.offOld s x a) (X.offEnd s false x) := by
  have hJw : 0 < P.J.c - P.J.a := sub_pos.mpr P.J.width
  have hη : 0 < P.η := by unfold Parameters.η; exact div_pos hJw (by norm_num)
  have ha0 : 0 < P.J.a := P.J.start
  have hcq : P.J.c < P.J.q := P.J.interior
  have hq1 : P.J.q < 1 := P.J.top.2
  have hβ0 : 0 < P.β := by linarith [P.hβ]
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := SKSharp.radius_pos hn0
  have hdep : depth (row s) ≤ X.d := by rw [depth_row]; omega
  obtain ⟨hst_old, hst_end⟩ := hCh.stages (row s) hdep
  rw [depth_row] at hst_old hst_end
  have hFit : SKSharp.Sides.Fits X.r s.length P.η :=
    ⟨hGeo.fits.1, fun i hi => hGeo.fits.2 i (by omega)⟩
  have hold := SKSharp.LowerFork.translatedMark_val
    (Ioc_subset_Icc_self ((hst_old a).support hr hη hFit hx))
  have hend := SKSharp.LowerFork.translatedMark_val
    (Ioc_subset_Icc_self ((hst_end false).support hr hη hFit hx))
  have hgap := (hCh.gap (row s) hdep).2 a
  have hw : X.r ≤ X.widths (row s) a := ((hst_old a).admissible hr hFit).1
  obtain ⟨hu0, hu1⟩ := stage_window hr.le hs.le (hst_old a)
  have hsupp := (hGeo.supp x hx (x + X.offsets (row s) a) ⟨by linarith, by linarith⟩).1
  have hqv : ((X.offOld s x a : Level) : ℝ) = x + X.offsets (row s) a := hold
  have hpv : ((X.offEnd s false x : Level) : ℝ) = x + X.offset (row s) false := hend
  have hcdf : A * P.J.a ≤ SKUpper.cdf X.D (X.offOld s x a) := by
    have h := HC (x + X.offsets (row s) a) ⟨by linarith [hsupp.1], by linarith [hsupp.2]⟩
    rw [← hqv] at h
    refine le_trans ?_ h
    rw [hqv]
    exact mul_le_mul_of_nonneg_left hsupp.1.le hA.le
  have hle : X.offOld s x a ≤ X.offEnd s false x := (old_le_end X hCh s hs x).2.1 a
  have hEc := SKSharp.Energy.elapsedClock_lower X.D X.ht.1 (by positivity : 0 ≤ A * P.J.a)
    (X.offOld s x a) (X.offEnd s false x) hle hcdf
  have hgap' : X.r ≤ ((X.offEnd s false x : Level) : ℝ) - ((X.offOld s x a : Level) : ℝ) := by
    rw [hqv, hpv]; linarith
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
  set E := elapsedClock X.D (X.offOld s x a) (X.offEnd s false x)
  set M := clockMass X.D.N X.D.β X.D.ρ
  set w := X.widths (row s) a
  have hE' : M * (A * P.J.a) ^ 2 * X.r ≤ E :=
    (mul_le_mul_of_nonneg_left hgap' (by positivity)).trans hEc
  have hw2 : X.r ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hr.le hw 2
  have h1 : (A * P.J.a) ^ 2 * P.β ^ 2 ≤ w ^ 2 * E := by
    calc (A * P.J.a) ^ 2 * P.β ^ 2 = X.r ^ 2 * (M * (A * P.J.a) ^ 2 * X.r) := by
          rw [← hM]; ring
      _ ≤ w ^ 2 * E := mul_le_mul hw2 hE' (by positivity) (by positivity)
  have hc0 : 0 < P.β ^ 2 * (A * P.J.a) ^ 2 := by positivity
  have h2 : 4320 ≤ 2 ^ Kc * (P.β ^ 2 * (A * P.J.a) ^ 2) :=
    ((div_lt_iff₀ hc0).mp hKc).le
  have h3 : (2:ℝ) ^ Kc ≤ 2 ^ C := pow_le_pow_right₀ (by norm_num) hC
  calc (4320:ℝ) ≤ 2 ^ Kc * (P.β ^ 2 * (A * P.J.a) ^ 2) := h2
    _ ≤ 2 ^ C * (w ^ 2 * E) := mul_le_mul h3 (by linarith) (by positivity) (by positivity)
    _ = 2 ^ C * w ^ 2 * E := by ring

private theorem sample_prices {P : Parameters} (X : Sample P) {g : ℕ} (hGeo : X.Geo g)
    (hCh : X.Charts) {Cu A : ℝ} {I K0 Kc : ℕ} (hA : 0 < A)
    (hCuK : ∀ d : ℕ, Cu ≤ SKSharp.Sides.price d K0)
    (hIK : ∀ d : ℕ, SKSharp.Sides.price d I ≤ SKSharp.Sides.price d K0)
    (hKc : 4320 / (P.β ^ 2 * (A * P.J.a) ^ 2) < 2 ^ Kc)
    (HU : ∀ d : ℕ, d < X.d → ∀ u W, SKSharp.Sides.Stage X.r d u W →
      SKSharp.Moving.Majorant X.χ
        (fun x => SKUpper.longitudinal X.D (SKSharp.LowerFork.translatedMark u x)) (Cu * X.r ^ 3) ∧
      SKSharp.Moving.Majorant X.χ
        (fun x => ∫ ω, SKSharp.Energy.V X.D (SKSharp.LowerFork.translatedMark u x) ω
          ∂SKSharp.Path.law X.D) (Cu * X.r ^ 3))
    (HW : ∀ d : ℕ, d < X.d → ∀ u W a w, SKSharp.Sides.Stage X.r d u W →
      SKSharp.Sides.Stage X.r d a w →
      SKSharp.Moving.Majorant X.χ (fun x => ∫ ω, SKSharp.Heat.Sites.pairProjection X.D
          (SKSharp.LowerFork.translatedMark u x) (SKSharp.LowerFork.translatedMark a x) w
          (4 * (d + 1)) ω * SKSharp.Energy.V X.D (SKSharp.LowerFork.translatedMark u x) ω
          ∂SKSharp.Path.law X.D) (SKSharp.Sides.price d I * X.r ^ 3))
    (HC : ∀ y ∈ Icc (P.J.a / 2 / 2) 1, A * y ≤ SKUpper.cdf X.D y) :
    OffPrices X (max (K0 + 4) Kc) := by
  intro s hs
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := SKSharp.radius_pos hn0
  have hdep : depth (row s) ≤ X.d := by rw [depth_row]; omega
  obtain ⟨hst_old, hst_end⟩ := hCh.stages (row s) hdep
  rw [depth_row] at hst_old hst_end
  refine ⟨?_, fun x hx => ⟨?_, fun a => ⟨(spread_facts X hCh s hs x a).1,
    (spread_facts X hCh s hs x a).2, clock_bound X hGeo hCh hA (le_max_right _ _) hKc HC s hs x hx a⟩⟩⟩
  · have hG : SKSharp.Moving.Majorant X.χ (fun x => ∑ a : OffIndex s,
        (2 * ∫ ω, SKSharp.Energy.V X.D (X.offOld s x a) ω ∂SKSharp.Path.law X.D +
          ∫ ω, SKSharp.Energy.V X.D (X.offEnd s false x) ω ∂SKSharp.Path.law X.D +
          2 * SKUpper.longitudinal X.D (X.offOld s x a) +
          ∑ b, (ppf X s (X.offOld s x a) b x + ppf X s (X.offEnd s false x) b x)))
        (∑ a : OffIndex s, (2 * (Cu * X.r ^ 3) + Cu * X.r ^ 3 + 2 * (Cu * X.r ^ 3) +
          ∑ b : OffIndex s, (SKSharp.Sides.price s.length I * X.r ^ 3 +
            SKSharp.Sides.price s.length I * X.r ^ 3))) := by
      refine maj_sum _ fun a _ => ?_
      have h1 := (HU s.length hs _ _ (hst_old a)).2.scale (by norm_num : (0:ℝ) ≤ 2)
      have h2 := (HU s.length hs _ _ (hst_end false)).2
      have h3 := (HU s.length hs _ _ (hst_old a)).1.scale (by norm_num : (0:ℝ) ≤ 2)
      have h4 := maj_sum (Finset.univ : Finset (OffIndex s)) fun b _ =>
        (HW s.length hs _ _ _ _ (hst_old a) (hst_old b)).add
          (HW s.length hs _ _ _ _ (hst_end false) (hst_old b))
      refine (((h1.add h2).add h3).add h4).mono (Eventually.of_forall fun x => le_of_eq ?_)
      rfl
    refine (hG.mono (Eventually.of_forall (prescribed_le X hCh s hs))).enlarge ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, row_length, nsmul_eq_mul]
    push_cast
    exact bound_le s.length hr.le (hCuK _) (hIK _) (le_max_left _ _)
  · unfold Sample.offPrescribed
    refine Finset.sum_nonneg fun a _ => add_nonneg (spread_facts X hCh s hs x a).1 ?_
    exact integral_nonneg fun _ => sq_nonneg _

end SampleFacts

public theorem OffTrace : SKSharp.Low.OffTraceStatement := by
  intro P g t
  obtain ⟨M₀, hm⟩ := SKSharp.shapeBound
  have hJw : 0 < P.J.c - P.J.a := sub_pos.mpr P.J.width
  have hη : 0 < P.η := by
    unfold SKSharp.Low.Parameters.η
    exact div_pos hJw (by norm_num)
  have hbuf : 2 * P.η ≤ P.J.c - P.J.a := by
    unfold SKSharp.Low.Parameters.η
    linarith
  have ha0 : 0 < P.J.a := P.J.start
  have hcq : P.J.c < P.J.q := P.J.interior
  have hq1 : P.J.q < 1 := P.J.top.2
  have hv0 : 0 < P.J.a / 2 := half_pos ha0
  have hv1 : P.J.a / 2 ≤ 1 := by linarith [P.J.width]
  obtain ⟨Cu, hCu, hU⟩ := SKSharp.Energy.signedStageUnaryThermal P.hβ P.J hη hm P.hA
  obtain ⟨I, hW⟩ := SKSharp.Energy.signedStageWeightedCosts P.hβ P.J hη hbuf hm P.hA 8
  obtain ⟨A, _, _, _, _, _, _, hA, -, -, -, -, -, -, hE⟩ :=
    SKSharp.Energy.signedThermalData_eventually P.hβ P.J hm P.hA hv0 hv1
  obtain ⟨Kc, hKc⟩ := pow_unbounded_of_one_lt (4320 / (P.β ^ 2 * (A * P.J.a) ^ 2))
    (by norm_num : (1:ℝ) < 2)
  have hCuK : ∀ d : ℕ, Cu ≤ SKSharp.Sides.price d (max I ⌈Cu⌉₊) := fun d =>
    (SKSharp.Sides.Small.fixed d hCu.le).2.trans (price_mono' d (le_max_right _ _))
  have hIK : ∀ d : ℕ, SKSharp.Sides.price d I ≤ SKSharp.Sides.price d (max I ⌈Cu⌉₊) :=
    fun d => price_mono' d (le_max_left _ _)
  refine ⟨max (max I ⌈Cu⌉₊ + 4) Kc, ?_⟩
  unfold SKSharp.Low.Along
  filter_upwards [hU, hW, hE] with b hUb hWb hEb
  filter_upwards [hUb, hWb, hEb] with n hUn hWn hEn
  dsimp only at hUn hWn hEn
  intro X hXb hXn hGeo hCh _
  subst hXb hXn
  have : IsFiniteMeasure X.χ := hGeo.finite
  have hχle : X.χ ≤ volume := Measure.restrict_le_self
  have hae : ∀ᵐ x ∂X.χ, x ∈ SKSharp.LowerFork.retainedRegion X.D P.J X.t X.L X.r P.η := by
    unfold SKSharp.Low.Sample.χ
    exact ae_restrict_mem (SKSharp.LowerFork.retainedRegion_measurable X.D P.J X.t X.L X.r P.η)
  refine sample_prices X hGeo hCh hA hCuK hIK hKc ?_ ?_ ?_
  · intro d hd u W hst
    exact hUn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small d
      (fun i hi => X.least i (hi.trans hd)) (χ := X.χ) hχle hae hst
  · intro d hd u W a w hp ht
    exact (hWn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small d (4 * (d + 1)) (by omega)
      ⟨2 * (d + 1), by ring⟩ (by omega) (fun i hi => X.least i (hi.trans hd))
      (χ := X.χ) hχle hae hp ht).2
  · exact (hEn X.D X.hN X.hβ X.hρ X.hs X.signs X.formula X.small).cdf

end SKSharp.Lower.Proofs
