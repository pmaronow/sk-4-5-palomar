module
public import EnergySpreadTrace
public import LowerProfileDensity
public import Ranks

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped Interval NNReal ENNReal Topology
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 880000
set_option backward.isDefEq.respectTransparency false

def spreadVolume (q R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc (q-R) q)).withDensity (fun p => ENNReal.ofReal (spreadDensity q R p))

def spreadStieltjes (q : ℝ) {R : ℝ} (hR : 0 < R) : StieltjesFunction ℝ :=
  ⟨stepCDF q R,stepMono q hR,fun _ => (stepCont q R).continuousWithinAt⟩

theorem step_eq_clamp (q : ℝ) {R : ℝ} (hR : 0 < R) (x : ℝ) :
    stepCDF q R x = ramp (spreadCoordinate q R (projIcc (q-R) q (sub_le_self q hR.le) x)) := by
  let a := q-R
  have ha : a ≤ q := sub_le_self _ hR.le
  rcases le_or_gt x a with h|h
  · rw [stepZero hR h,projIcc_of_le_left ha h]
    change _ = ramp (spreadCoordinate q R (q-R))
    rw [spreadCoordinate_left]
    norm_num [ramp]
  rcases le_or_gt q x with hx|hx
  · rw [stepOne hR hx,projIcc_of_right_le ha hx]
    change _ = ramp (spreadCoordinate q R q)
    rw [spreadCoordinate_right q hR]
    norm_num [ramp]
  rw [projIcc_of_mem ha ⟨h.le,hx.le⟩]
  have hcoord := spreadCoordinate_mem hR (p:=x) ⟨h.le,hx.le⟩
  unfold stepCDF
  change ramp (max 0 (min 1 (spreadCoordinate q R x))) = ramp (spreadCoordinate q R x)
  rw [min_eq_right hcoord.2,max_eq_right hcoord.1]

private theorem Ioc_inter_eq_proj {a b x y : ℝ} (hab : a ≤ b) :
    Ioc x y ∩ Ioc a b = Ioc ((projIcc a b hab x:ℝ)) ((projIcc a b hab y:ℝ)) := by
  ext z
  change (x < z ∧ z ≤ y) ∧ (a < z ∧ z ≤ b) ↔ max a (min b x) < z ∧ z ≤ max a (min b y)
  constructor
  · rintro ⟨⟨hx,hy⟩,ha,hb⟩
    exact ⟨max_lt ha ((min_le_right b x).trans_lt hx),(le_min hb hy).trans (le_max_right _ _)⟩
  · rintro ⟨hl,hr⟩
    have ha := (le_max_left a (min b x)).trans_lt hl
    have hb := (le_max_iff.mp hr).resolve_left ha.not_ge
    have hz : x < z := by
      by_contra! hx
      exact (lt_irrefl z) ((le_min (hb.trans (min_le_left _ _)) hx).trans_lt
        ((le_max_right a (min b x)).trans_lt hl))
    exact ⟨⟨hz,hb.trans (min_le_right _ _)⟩,ha,hb.trans (min_le_left _ _)⟩

theorem spreadStieltjes_eq_volume (q : ℝ) {R : ℝ} (hR : 0 < R) :
    (spreadStieltjes q hR).measure = spreadVolume q R := by
  let a := q-R
  have ha : a ≤ q := sub_le_self _ hR.le
  let p := projIcc a q ha
  apply Measure.ext_of_Ioc
  intro x y hxy
  have hx : (p x:ℝ) ≤ (p y:ℝ) := monotone_projIcc ha hxy.le
  have hm : MeasurableSet (Ioc x y) := measurableSet_Ioc
  rw [StieltjesFunction.measure_Ioc,spreadVolume,withDensity_apply _ hm,
    Measure.restrict_restrict hm,Ioc_inter_eq_proj ha]
  have hi : IntervalIntegrable (spreadDensity q R) volume (p x:ℝ) (p y:ℝ) :=
    (spreadDensity_continuous q R).intervalIntegrable _ _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx] at hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall (spreadDensity_nonneg q hR.le)),
    ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hasDerivAt_ramp_spreadCoordinate q hR z)
      ((spreadDensity_continuous q R).intervalIntegrable _ _)]
  change ENNReal.ofReal (stepCDF q R y-stepCDF q R x) =
    ENNReal.ofReal (ramp (spreadCoordinate q R (p y))-ramp (spreadCoordinate q R (p x)))
  simp only [step_eq_clamp q hR,p,a]

theorem integral_spreadVolume (q : ℝ) {R : ℝ} (hR : 0 < R) (f : ℝ → ℝ) :
    (∫ p, f p ∂spreadVolume q R) = ∫ p in (q-R)..q, spreadDensity q R p*f p := by
  rw [spreadVolume,integral_withDensity_eq_integral_toReal_smul
    ((spreadDensity_continuous q R).measurable.ennreal_ofReal) (.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (sub_le_self q hR.le)]
  apply integral_congr_ae
  exact .of_forall fun p => by
    change (ENNReal.ofReal (spreadDensity q R p)).toReal • f p = spreadDensity q R p*f p
    rw [ENNReal.toReal_ofReal (spreadDensity_nonneg q hR.le p),smul_eq_mul]

end
end SKSharp.Energy
