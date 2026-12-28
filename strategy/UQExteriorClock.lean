module
public import UQMixedPair
public import EnergyEarlierClock
public import EnergyLateShell

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Thermal
open scoped Classical InnerProductSpace

namespace SKSharp.UpperFlank
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private instance (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private instance (D : Trial) : IsProbabilityMeasure (Path.law D) := by
  unfold Path.law
  infer_instance

theorem earlierPartnerMoment (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z a b : Level} (hza : z ≤ a) (hab : a < b) (k : ℕ) (hk : 2 ≤ k) :
    MomentBound (Path.branchLaw D z) (2*k) (Path.partner D b) (Path.riskRadius D a b k) := by
  let P := Path.law D
  let B := Path.branchLaw D z
  have hb : MemLp (Path.partner D b) ⊤ B := by
    refine MemLp.of_bound (Energy.partner_measurable D b hN hρ).aestronglyMeasurable 2 (.of_forall fun x => ?_)
    exact (Real.norm_eq_abs _).trans_le (Energy.partner_abs_le D b x)
  refine ⟨hb,Path.riskRadius_nonneg,?_⟩
  let F := fun x : Path.Branch D => |Path.partner D b x|^(2*k)
  have hi : Integrable F B := (Power.boundedPow hb.abs _).integrable le_top
  rw [Measure.integral_compProd hi]
  change (∫ ω, Path.read D z F ω ∂P) ≤ _
  have hV (σ) : Measurable[Path.past D a] (fun _ : Path.Point D => Path.unitSpin D σ) := measurable_const
  have hv (σ) : ∀ _ : Path.Point D, ‖Path.unitSpin D σ‖ ≤ 1 := fun _ => (Path.unitSpin_norm D σ).le
  have hj (σ) : Integrable (fun ω => Path.weight D z σ ω * F (ω,σ)) P :=
    (Delay.bounded_mul (Path.weight_bound D z σ)
      (Power.boundedPow (Path.projBounded hN hρ (hV σ) (hv σ) b).abs _)).integrable le_top
  simp_rw [Path.read_sum]
  rw [integral_finsetSum _ (fun σ _ => hj σ)]
  refine (Finset.sum_le_sum fun σ _ => Path.projWeighted hN hρ hab (hV σ) (hv σ) hk
    ((Path.weight_known hN hρ z σ).mono (Path.pastMono D hza)) (Path.weight_bound D z σ)
    (Path.weight_nonneg D z σ)).trans ?_
  rw [← Finset.sum_mul,← integral_finsetSum _ (fun σ _ => (Path.weight_bound D z σ).integrable le_top)]
  simp [Path.weight_sum]

theorem earlierPartner_sq_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z a b : Level} (hza : z ≤ a) (hab : a < b) :
    (∫ x, (Path.partner D b x)^2 ∂Path.branchLaw D z) ≤ 8640/elapsedClock D a b := by
  have h := ((earlierPartnerMoment D hN hρ hza hab 2 le_rfl).lower
    (show 2 ≤ 2*2 by omega)).bound
  have h₀ : 0 ≤ 8640/elapsedClock D a b := div_nonneg (by norm_num) (Path.positive hρ hab).le
  simpa only [sq_abs,Path.riskRadius,Nat.cast_ofNat,show (4320:ℝ)*2 = 8640 by norm_num,
    Real.sq_sqrt h₀] using h

theorem terminalIncrement_clock (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z a q p : Level} (hza : z ≤ a) (haq : a < q) (hqp : q ≤ p) :
    (∫ x, (terminalIncrement D q p x)^2 ∂Path.branchLaw D z) ≤ 34560/elapsedClock D a q := by
  let B := Path.branchLaw D z
  have hi (w : Level) : Integrable (fun x => (Path.partner D w x)^2) B := by
    refine Integrable.of_bound ((Energy.partner_measurable D w hN hρ).pow_const 2).aestronglyMeasurable 4
      (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Energy.partner_abs_le D w x) 2).trans_eq (by norm_num)
  have hP := (earlierPartner_sq_le D hN hρ hza (haq.trans_le hqp)).trans
    (div_le_div_of_nonneg_left (by norm_num) (Path.positive hρ haq)
      (Energy.elapsedClock_mono_end D hρ haq.le hqp))
  have hQ := earlierPartner_sq_le D hN hρ hza haq
  calc
    _ ≤ ∫ x, 2*(Path.partner D q x)^2+2*(Path.partner D p x)^2 ∂B := by
      refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
        (((hi q).const_mul 2).add ((hi p).const_mul 2)) (.of_forall fun x => ?_)
      change (terminalIncrement D q p x)^2 ≤ _
      rw [terminalIncrement_eq]
      change (Path.partner D q x-Path.partner D p x)^2 ≤ 2*(Path.partner D q x)^2+2*(Path.partner D p x)^2
      nlinarith [sq_nonneg (Path.partner D q x+Path.partner D p x)]
    _ ≤ _ := by
      rw [integral_add ((hi q).const_mul 2) ((hi p).const_mul 2),integral_const_mul,integral_const_mul]
      calc
        _ ≤ 2*(8640/elapsedClock D a q)+2*(8640/elapsedClock D a q) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hQ (by norm_num)) (mul_le_mul_of_nonneg_left hP (by norm_num))
        _ = _ := by ring

theorem terminalIncrement_midpoint_clock (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hz : z ≤ Energy.levelMidpoint q) (hqp : q ≤ p)
    {v : ℝ} (hv : 0 < v) (hQ : v ≤ (q:ℝ)) (hCDF : v ≤ cdf D ((q:ℝ)/2)) :
    (∫ x, (terminalIncrement D q p x)^2 ∂Path.branchLaw D z) ≤
      69120/(clockMass D.N D.β D.ρ*v^3) := by
  let a := Energy.levelMidpoint q
  have haq : a < q := half_lt_self (hv.trans_le hQ)
  have hM := Energy.clockMass_pos D hρ
  have h₁ : v/2 ≤ (q:ℝ)-(a:ℝ) := by
    change v/2 ≤ (q:ℝ)-(q:ℝ)/2
    linarith only [hQ]
  have hE : clockMass D.N D.β D.ρ*v^3/2 ≤ elapsedClock D a q := by
    calc
      _ = clockMass D.N D.β D.ρ*v^2*(v/2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hM.le (sq_nonneg v))).trans
        (Energy.elapsedClock_lower D hρ hv.le _ _ haq.le hCDF)
  refine (terminalIncrement_clock D hN hρ hz haq hqp).trans ?_
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hE).trans_eq (by ring)

theorem mixedArm_tail_midpoint (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {z q p : Level} (hz : z ≤ Energy.levelMidpoint q) (hqp : q ≤ p)
    {v : ℝ} (hv : 0 < v) (hQ : v ≤ (q:ℝ)) (hCDF : v ≤ cdf D ((q:ℝ)/2))
    {G : Path.Branch D → ℝ} (hG : Measurable G)
    (hGq : ∀ σ, Measurable[Path.past D q] (fun ω => G (ω,σ)))
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : ∀ x, |G x| ≤ L)
    {u K : ℝ} (hp : p ∈ cutoffBand u) {f : Level → ℝ} (hf : Measurable f)
    (hK : 0 ≤ K) (hb : ∀ r, |f r| ≤ K) :
    |∫ r in Ioi p, f r * mixedArmPairing D hN hρ z q p G r ∂freeMeasure D| ≤
      2*K*L*√(69120/(clockMass D.N D.β D.ρ*v^3))*√(bandScoreEnergy D u) := by
  have hzq : z ≤ q := hz.trans (half_le_self q.property.1)
  have hE := terminalIncrement_midpoint_clock D hN hρ hz hqp hv hQ hCDF
  have hZ := (averagedExteriorIncrement_sq_le D hN hρ z q p hL).trans
    (mul_le_mul_of_nonneg_left hE (sq_nonneg L))
  refine (mixedArm_tail_price D hN hρ hzq hqp hG hGq hL hp hf hK hb).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hZ)
    (mul_nonneg (by norm_num) hK)) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL₀]
  ring

end
end SKSharp.UpperFlank
