module
public import EnergyWindowCost

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped InnerProductSpace NNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem nearCost_integrable (D : Trial) (η : ℝ) (ω : Path.Point D) (a b : ℝ) :
    IntervalIntegrable (fun x => nearCostRate D η x ω) volume a b := by
  let T : ℝ → Path.Point D × ℝ := fun x => (ω,x)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  let F := fun p : Path.Point D × ℝ => nearCostRate D η p.2 p.1
  have hF : Measurable F := nearCostRate_meas D η
  have hm : Measurable (F ∘ T) := hF.comp hT
  exact intervalIntegrable_of_global_bound hm (fun x =>
    (Real.norm_of_nonneg (nearCostRate_bounds D η x ω).1).trans_le (nearCostRate_bounds D η x ω).2) a b

theorem farSq_integrable (D : Trial) (η : ℝ) (ω : Path.Point D) (a b : ℝ) :
    IntervalIntegrable (fun x => farSqRate D η x ω) volume a b := by
  let T : ℝ → Path.Point D × ℝ := fun x => (ω,x)
  have hT : Measurable T := measurable_const.prodMk measurable_id
  let F := fun p : Path.Point D × ℝ => farSqRate D η p.2 p.1
  have hF : Measurable F := farSqRate_meas D η
  have hm : Measurable (F ∘ T) := hF.comp hT
  exact intervalIntegrable_of_global_bound hm (fun x =>
    (Real.norm_of_nonneg (farSqRate_bounds D η x ω).1).trans_le (farSqRate_bounds D η x ω).2) a b

theorem physicalDrift_integrable (D : Trial) (ω : Path.Point D) (a b : ℝ) :
    IntervalIntegrable (fun x => physicalDrift D (realLevel x) ω) volume a b := by
  let T : ℝ → Level × Sample D := fun x => (realLevel x,ω)
  have he : Measurable realLevel := continuous_projIcc.measurable
  have hT : Measurable T := he.prodMk measurable_const
  let F := fun p : Level × Sample D => measureScoreDrift D.profile.val D.β (oldTime D) (oldTimeBound D) p.1 p.2
  have hF : Measurable F := measurable_uncurry_measureScoreDrift D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hm : Measurable (F ∘ T) := hF.comp hT
  have hM : Measurable (fun x => physicalDrift D (realLevel x) ω) := by
    simpa only [Function.comp_def,F,T,measureScoreDrift_physical] using hm
  exact intervalIntegrable_of_global_bound hM
    (fun x => (measureScoreDrift_physical D (realLevel x) ω) ▸
      measureScoreDrift_bound D.profile.val D.β (oldTime D) (oldTimeBound D) (realLevel x) ω) a b

private theorem traceRate_integrable (D : Trial) (ω : Path.Point D) (a b : ℝ) :
    IntervalIntegrable (fun x => traceRate D (realLevel x) ω) volume a b :=
  ((traceRate_cont D ω).comp continuous_projIcc).intervalIntegrable _ _

theorem windowRateCost_integrable (D : Trial) (η c : ℝ) (ω : Path.Point D) (a b : ℝ) :
    IntervalIntegrable (fun x => windowRateCost D η c x ω) volume a b :=
  (((traceRate_integrable D ω a b).add (nearCost_integrable D η ω a b)).add
    (((energyRate_cont D ω).intervalIntegrable a b).const_mul c)).add ((farSq_integrable D η ω a b).const_mul c⁻¹)

theorem windowRateCost_nonneg (D : Trial) (η : ℝ) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) (ω : Path.Point D) :
    0 ≤ windowRateCost D η c x ω :=
  add_nonneg (add_nonneg (add_nonneg (traceRate_bounds D (realLevel x) ω).1 (nearCostRate_bounds D η x ω).1)
    (mul_nonneg hc (energyRate_bounds D x ω).1)) (mul_nonneg (inv_nonneg.mpr hc) (farSqRate_bounds D η x ω).1)

theorem windowRateCost_integral (D : Trial) (η c : ℝ) (a b : Level) (hab : a ≤ b) (ω : Path.Point D) :
    (∫ x in (a:ℝ)..(b:ℝ), windowRateCost D η c x ω) = traceIntegral D a b ω + nearMajorant D η a b ω +
      c*energyIntegral D a b ω+c⁻¹*farMajorant D η a b ω := by
  have ht := traceRate_integrable D ω (a:ℝ) (b:ℝ)
  have hn := nearCost_integrable D η ω (a:ℝ) (b:ℝ)
  have he := (energyRate_cont D ω).intervalIntegrable (μ:=volume) (a:ℝ) (b:ℝ)
  have hf := farSq_integrable D η ω (a:ℝ) (b:ℝ)
  unfold windowRateCost
  rw [intervalIntegral.integral_add (((ht.add hn).add (he.const_mul c))) (hf.const_mul c⁻¹),
    intervalIntegral.integral_add (ht.add hn) (he.const_mul c),intervalIntegral.integral_add ht hn,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,nearCost_integral D η a b hab ω]
  unfold farMajorant
  rw [← intervalIntegral.integral_of_le hab]
  rfl

theorem windowDrift_lower (D : Trial) {η v c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (a z b : Level) (haz : a ≤ z) (hzb : z ≤ b) (hCDF : v ≤ cdf D a) (ω : Path.Point D) :
    2*v*(energyIntegral D a b ω-energyIntegral D a z ω)-windowError D η c a b ω ≤
      (∫ x in (z:ℝ)..(b:ℝ), physicalDrift D (realLevel x) ω)-(scoreStar D b ω-scoreStar D z ω) := by
  let A := fun x => energyRate D x ω
  let C := fun x => windowRateCost D η c x ω
  let Y := fun x => physicalDrift D (realLevel x) ω
  have hA := (energyRate_cont D ω).intervalIntegrable (μ:=volume) (z:ℝ) (b:ℝ)
  have hC := windowRateCost_integrable D η c ω z b
  have hY := physicalDrift_integrable D ω z b
  have hL : (∫ x in (z:ℝ)..(b:ℝ),2*v*A x-C x) ≤ ∫ x in (z:ℝ)..(b:ℝ),Y x := by
    apply intervalIntegral.integral_mono_on hzb ((hA.const_mul _).sub hC) hY
    intro x hx
    have hq : a ≤ realLevel x := (realLevel_endpoint a) ▸ realLevel_mono ((show (a:ℝ)≤z from haz).trans hx.1)
    have hf : v ≤ cdf D (realLevel x) := hCDF.trans (Paper.parisiCDF_monotone _ hq)
    have h := physicalDrift_lower D hη hc x ω hf
    unfold windowRateCost
    linarith only [h]
  rw [intervalIntegral.integral_sub (hA.const_mul _) hC,intervalIntegral.integral_const_mul] at hL
  have hSum : energyIntegral D a z ω+(∫ x in (z:ℝ)..(b:ℝ),A x) = energyIntegral D a b ω :=
    intervalIntegral.integral_add_adjacent_intervals ((energyRate_cont D ω).intervalIntegrable _ _) hA
  have hCost := intervalIntegral.integral_mono_interval (μ:=volume) haz hzb le_rfl
    (.of_forall fun x => windowRateCost_nonneg D η hc.le x ω) (windowRateCost_integrable D η c ω a b)
  change (∫ x in (z:ℝ)..(b:ℝ),C x) ≤ ∫ x in (a:ℝ)..(b:ℝ),windowRateCost D η c x ω at hCost
  rw [windowRateCost_integral D η c a b (haz.trans hzb) ω] at hCost
  have hO := (le_abs_self (scoreStar D b ω-scoreStar D z ω)).trans
    (scoreOscillation_controls D ⟨haz,hzb⟩ ⟨haz.trans hzb,le_rfl⟩ ω)
  have hEq : 2*v*(∫ x in (z:ℝ)..(b:ℝ), A x) =
      2*v*(energyIntegral D a b ω-energyIntegral D a z ω) := by rw [← hSum]; ring
  rw [hEq] at hL
  unfold windowError
  linarith only [hO,hCost,hL]

end
end SKSharp.Energy
