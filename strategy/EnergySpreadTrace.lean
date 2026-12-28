module
public import EnergyThermalSupportSlope
public import Smoothing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped Interval NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

def spreadCoordinate (q R p : ℝ) : ℝ := (p-(q-R))/R

def spreadDensity (q R p : ℝ) : ℝ :=
  30*(spreadCoordinate q R p)^2*(1-spreadCoordinate q R p)^2/R

def spreadDensityDerivative (q R p : ℝ) : ℝ :=
  60*spreadCoordinate q R p*(1-spreadCoordinate q R p)*(1-2*spreadCoordinate q R p)/R^2

theorem spreadCoordinate_mem {q R p : ℝ} (hR : 0 < R) (hp : p ∈ Icc (q-R) q) :
    spreadCoordinate q R p ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hp.1) hR.le,(div_le_one hR).mpr (by linarith only [hp.2])⟩

theorem spreadCoordinate_left (q R : ℝ) : spreadCoordinate q R (q-R) = 0 := by
  simp only [spreadCoordinate,sub_self,zero_div]

theorem spreadCoordinate_right (q : ℝ) {R : ℝ} (hR : 0 < R) : spreadCoordinate q R q = 1 := by
  unfold spreadCoordinate
  rw [show q-(q-R)=R by ring,div_self hR.ne']

theorem spreadDensity_nonneg (q : ℝ) {R : ℝ} (hR : 0 ≤ R) (p : ℝ) :
    0 ≤ spreadDensity q R p := by unfold spreadDensity; positivity

theorem spreadDensity_continuous (q R : ℝ) : Continuous (spreadDensity q R) := by
  unfold spreadDensity spreadCoordinate
  fun_prop

theorem spreadDensityDerivative_continuous (q R : ℝ) : Continuous (spreadDensityDerivative q R) := by
  unfold spreadDensityDerivative spreadCoordinate
  fun_prop

theorem hasDerivAt_spreadDensity (q : ℝ) {R : ℝ} (hR : 0 < R) (p : ℝ) :
    HasDerivAt (spreadDensity q R) (spreadDensityDerivative q R p) p := by
  have hx : HasDerivAt (spreadCoordinate q R) (1/R) p := ((hasDerivAt_id' p).sub_const _).div_const R
  have he := (((hx.pow 2).const_mul 30).mul ((hx.const_sub 1).pow 2)).div_const R
  convert he using 1
  · rfl
  · simp only [spreadDensityDerivative,Pi.pow_apply]
    field_simp [hR.ne']
    ring

theorem hasDerivAt_ramp_spreadCoordinate (q : ℝ) {R : ℝ} (_hR : 0 < R) (p : ℝ) :
    HasDerivAt (fun p => ramp (spreadCoordinate q R p)) (spreadDensity q R p) p := by
  have hx : HasDerivAt (spreadCoordinate q R) (1/R) p := ((hasDerivAt_id' p).sub_const _).div_const R
  convert (rampDeriv (spreadCoordinate q R p)).comp p hx using 1
  · rfl
  · unfold spreadDensity
    ring

theorem spreadDensity_integral (q : ℝ) {R : ℝ} (hR : 0 < R) :
    (∫ p in (q-R)..q, spreadDensity q R p) = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun p _ => hasDerivAt_ramp_spreadCoordinate q hR p)
    ((spreadDensity_continuous q R).intervalIntegrable _ _),
    spreadCoordinate_left,spreadCoordinate_right q hR]
  norm_num [ramp]

theorem spreadDensity_error_pointwise {q R p : ℝ} (hR : 0 < R) (hp : p ∈ Icc (q-R) q) (e : ℝ) :
    -(spreadDensityDerivative q R p*e) ≤ spreadDensity q R p*(e/R)^2+30/R := by
  let x := spreadCoordinate q R p
  have hx : x ∈ Icc (0:ℝ) 1 := spreadCoordinate_mem hR hp
  have hD : (1-2*x)^2 ≤ 1 := by nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hb : 0 ≤ (x*(1-x)*(e/R)+(1-2*x))^2 := sq_nonneg _
  have hE : 0 ≤ spreadDensity q R p*(e/R)^2+(30/R)*(1-2*x)^2+
      spreadDensityDerivative q R p*e := by
    convert mul_nonneg (show 0 ≤ 30/R by positivity) hb using 1
    unfold spreadDensity spreadDensityDerivative x
    field_simp [hR.ne']
    ring
  linarith only [hE,mul_le_mul_of_nonneg_left hD (show 0 ≤ 30/R by positivity)]

theorem spreadTrace_le {q R : ℝ} (hR : 0 < R)
    {g g' : ℝ → ℝ} (hg : ContinuousOn g (Icc (q-R) q)) (hg' : ContinuousOn g' (Icc (q-R) q))
    (hd : ∀ p ∈ Ioo (q-R) q, HasDerivAt g (g' p) p) :
    (∫ p in (q-R)..q, spreadDensity q R p*g' p) ≤
      31+(∫ p in (q-R)..q, spreadDensity q R p*((g p-p)/R)^2) := by
  let a := q-R
  let f := fun p => g p-p
  let f' := fun p => g' p-1
  let W := spreadDensity q R
  let W' := spreadDensityDerivative q R
  have hab : a ≤ q := sub_le_self _ hR.le
  have hF : ContinuousOn f (Icc a q) := hg.sub continuous_id.continuousOn
  have hF' : ContinuousOn f' (Icc a q) := hg'.sub continuous_const.continuousOn
  have hFd (p : ℝ) (hp : p ∈ Ioo a q) : HasDerivAt f (f' p) p := (hd p hp).sub (hasDerivAt_id' p)
  have hW : Continuous W := spreadDensity_continuous q R
  have hW' : Continuous W' := spreadDensityDerivative_continuous q R
  have hW₀ : W a = 0 := by simp [W,a,spreadDensity,spreadCoordinate_left]
  have hW₁ : W q = 0 := by simp [W,spreadDensity,spreadCoordinate_right q hR]
  have hI (u : ℝ → ℝ) (hu : ContinuousOn u (Icc a q)) : IntervalIntegrable u volume a q :=
    (show ContinuousOn u (uIcc a q) by rwa [uIcc_of_le hab]).intervalIntegrable
  have hWF' : IntervalIntegrable (fun p => W p*f' p) volume a q := hI _ (hW.continuousOn.mul hF')
  have hW'F : IntervalIntegrable (fun p => W' p*f p) volume a q := hI _ (hW'.continuousOn.mul hF)
  have hc := intervalIntegral.integral_deriv_mul_eq_sub_of_hasDerivAt
    (u:=W) (v:=f) (u':=W') (v':=f')
    (by rw [uIcc_of_le hab]; exact hW.continuousOn) (by rwa [uIcc_of_le hab])
    (fun p _ => hasDerivAt_spreadDensity q hR p) (fun p hp => by
      rw [min_eq_left hab,max_eq_right hab] at hp
      exact hFd p hp)
    (hW'.intervalIntegrable a q) (hI _ hF')
  rw [hW₀,hW₁,zero_mul,zero_mul,sub_self,intervalIntegral.integral_add hW'F hWF'] at hc
  have hErr (p : ℝ) (hp : p ∈ Icc a q) : -(W' p*f p) ≤ W p*(f p/R)^2+30/R :=
    spreadDensity_error_pointwise hR hp _
  have hErrInt := intervalIntegral.integral_mono_on hab hW'F.neg
    (hI _ ((hW.continuousOn.mul ((hF.div_const R).pow 2)).add continuous_const.continuousOn)) hErr
  change (∫ p in a..q, -(W' p*f p)) ≤ (∫ p in a..q, W p*(f p/R)^2+30/R) at hErrInt
  have hWf : IntervalIntegrable (fun p => W p*(f p/R)^2) volume a q :=
    hI _ (hW.continuousOn.mul ((hF.div_const R).pow 2))
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_add hWf (intervalIntegrable_const),
    intervalIntegral.integral_const] at hErrInt
  have he : (q-a) • (30/R) = 30 := by simp only [smul_eq_mul,a]; field_simp [hR.ne']; ring
  rw [he] at hErrInt
  have hSum : (∫ p in a..q, W p*g' p) = (∫ p in a..q, W p) + ∫ p in a..q, W p*f' p := by
    rw [← intervalIntegral.integral_add (hW.intervalIntegrable a q) hWF']
    exact intervalIntegral.integral_congr (fun p _ => by unfold f'; ring)
  have hMass : (∫ p in a..q, W p) = 1 := spreadDensity_integral q hR
  change (∫ p in a..q, W p*g' p) ≤ 31+∫ p in a..q, W p*(f p/R)^2
  linarith only [hErrInt,hSum,hMass,hc]

end
end SKSharp.Energy
