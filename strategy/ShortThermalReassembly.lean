module
public import ShortThermalPairing

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 650000

variable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)

def laterCovariance (p q : Level) : ℝ :=
  ∫ ω, longitudinalResidual D p ω * planted D q ω ∂Path.law D

def centeredCovariance (p q : Level) : ℝ :=
  ∫ ω, longitudinalResidual D p ω * centeredSelf D q ω ∂Path.law D

def laterOldNew (p q : Level) : ℝ :=
  ∫ ω, longitudinalResidual D p ω *
    (planted D q ω - longitudinalResidual D q ω) ∂Path.law D

def laterTwoNew (p q u : Level) : ℝ :=
  ∫ ω, longitudinalResidual D p ω *
    (centeredSelf D q ω +
      (Path.law D)[longitudinalResidual D q | Path.past D u] ω) ∂Path.law D

theorem centeredSelf_memLp (q : Level) (r : ℝ≥0∞) :
    MemLp (fun ω : Path.Point D => centeredSelf D q ω) r (Path.law D) := by
  have hM : Measurable (fun ω : Path.Point D => centeredSelf D q ω) :=
    fun _ hs => (((measurable_vectorSelfOverlap (n := D.N) D.profile.val D.β
      (oldTime D) (oldTimeBound D) q).sub_const (expectedSelfOverlap D q)) hs).nullMeasurableSet
  apply MemLp.of_bound hM.aestronglyMeasurable 2
  filter_upwards with ω
  have h1 := vectorSelfOverlap_bounds D.positiveSize D.profile.val D.β (oldTime D)
    (oldTimeBound D) q ω
  have h2 := vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D) q
  change ‖selfOverlap D q ω - expectedSelfOverlap D q‖ ≤ 2
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg (show 0 ≤ selfOverlap D q ω from h1.1),
      abs_of_nonneg (show 0 ≤ expectedSelfOverlap D q from h2.1)]
    exact (add_le_add h1.2 h2.2).trans_eq (by norm_num))

include hN ht

theorem laterOldNew_eq {p q : Level} (hpq : p ≤ q) :
    laterOldNew D p q = laterCovariance D p q - residualCovariance D p q q := by
  have hyi : MemLp (planted D q) 2 (Path.law D) := by
    have he : planted D q = (fun ω : Path.Point D => centeredSelf D q ω) +
        (fun ω => 2 * longitudinalResidual D q ω) :=
      funext (planted_eq_residual D q)
    rw [he]
    exact (centeredSelf_memLp D q 2).add ((directionMemLp hN ht q q 2).const_mul 2)
  have hx := directionMemLp hN ht p p 2
  unfold laterOldNew laterCovariance
  simp only [mul_sub]
  have hi : Integrable (fun ω => longitudinalResidual D p ω * longitudinalResidual D q ω)
      (Path.law D) := hx.integrable_mul (directionMemLp hN ht q q 2)
  have hY : Integrable (fun ω => longitudinalResidual D p ω * planted D q ω)
      (Path.law D) := hx.integrable_mul hyi
  rw [integral_sub hY hi, longitudinalCovariance hN ht hpq]

theorem centeredCovariance_eq {p q : Level} (hpq : p ≤ q) :
    centeredCovariance D p q = laterCovariance D p q - 2*residualCovariance D p q q := by
  have hp := directionMemLp hN ht p p 2
  have hi : Integrable (fun ω => longitudinalResidual D p ω * centeredSelf D q ω) (Path.law D) :=
    hp.integrable_mul (centeredSelf_memLp D q 2)
  have hj : Integrable (fun ω => longitudinalResidual D p ω *
      longitudinalResidual D q ω) (Path.law D) := hp.integrable_mul (directionMemLp hN ht q q 2)
  have he (ω : Path.Point D) : longitudinalResidual D p ω * planted D q ω =
      longitudinalResidual D p ω * centeredSelf D q ω +
        2 * (longitudinalResidual D p ω * longitudinalResidual D q ω) := by
    rw [planted_eq_residual]
    ring
  unfold laterCovariance centeredCovariance
  simp_rw [he]
  rw [integral_add hi (hj.const_mul 2), integral_const_mul, longitudinalCovariance hN ht hpq]
  ring

theorem laterTwoNew_eq {p q u : Level} (hpq : p ≤ q) (hqu : q ≤ u) :
    laterTwoNew D p q u =
      laterCovariance D p q - 2*residualCovariance D p q q +
        (residualCovariance D p q q - residualCovariance D p q u) := by
  have hx := directionMemLp hN ht p p 2
  have hY : Integrable (fun ω => longitudinalResidual D p ω * centeredSelf D q ω) (Path.law D) :=
    hx.integrable_mul (centeredSelf_memLp D q 2)
  have hg := (directionMemLp hN ht q q 2).condExp (m := Path.past D u) (by norm_num)
  have hX : Integrable (fun ω => longitudinalResidual D p ω *
      (Path.law D)[longitudinalResidual D q | Path.past D u] ω) (Path.law D) :=
    hx.integrable_mul hg
  unfold laterTwoNew
  simp only [mul_add]
  rw [integral_add hY hX, ← centeredCovariance, centeredCovariance_eq D hN ht hpq,
    longitudinalProjectionCovariance hN ht hpq hqu]

theorem pairReassembly {ν : Measure Level} [IsFiniteMeasure ν]
    {p q : Level} (hpq : p < q)
    {A B H a : ℝ} {F E : Level → ℝ}
    (hF : IntegrableOn F (Ioi q) ν)
    (hFR : IntegrableOn (fun u => F u * residualCovariance D p q u) (Ioi q) ν)
    (hER : IntegrableOn (fun u => E u * residualCovariance D p q u) (Ioi q) ν)
    (hbalance : A - a*B - (∫ u in Ioi q, F u ∂ν) = H) (wp wq : ℝ) :
    wp * (-A*laterOldNew D p q + a/2*B*centeredCovariance D p q +
      ∫ u in Ioi q, F u * laterTwoNew D p q u ∂ν) +
    wq * (-H * residualCovariance D p q q -
      ∫ u in Ioi q, E u * residualCovariance D p q u ∂ν) =
    wp * ((-H-a/2*B)*laterCovariance D p q) +
    (wp-wq) * (H*residualCovariance D p q q +
      ∫ u in Ioi q, E u * residualCovariance D p q u ∂ν) -
    wp * (∫ u in Ioi q, (F u+E u) * residualCovariance D p q u ∂ν) := by
  let Y := laterCovariance D p q
  let L := residualCovariance D p q q
  let R := residualCovariance D p q
  have he :
      (∫ u in Ioi q, F u * laterTwoNew D p q u ∂ν) =
        ∫ u in Ioi q, F u * (Y-2*L+(L-R u)) ∂ν :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu => by
      rw [laterTwoNew_eq D hN ht hpq.le hu.le]
  rw [laterOldNew_eq D hN ht hpq.le, centeredCovariance_eq D hN ht hpq.le, he]
  exact twoOrders hF hFR hER hbalance Y L wp wq

end
end SKSharp.Thermal
