module
public import SKUpper.Assemblies.II.RestartNativeGridTerminalRectangle
public import SKUpper.Assemblies.II.RestartNativeClockRectangle
public import SKUpper.Assemblies.II.FiniteSchemeRestartScoreScale
public import FRSB.GridMeasureIdentification

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup StochasticCalculus
open SpinGlass SpinGlass.Targets
open scoped ENNReal NNReal Topology

namespace SKUpper

set_option maxHeartbeats 1400000

def nativeGridPhysicalMixedScore {n : ℕ}
    (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ) (ht : t ≤ 1) (a : Level)
    (p : Couplings n × ℝ) (x : Field n) (selected : Configuration n → Bool)
    (l : Fin n) (z : Level × VectorDisorderBrownianSample n) : ℝ :=
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let ν := Paper.parisiSchemeMeasure s
  let y := vectorRestartState ν β t ht a p x ((z.1 : ℝ) - (a : ℝ)).toNNReal z.2
  let v := fun σ : Configuration n => Paper.spinSign (σ l)
  let w := fun σ : Configuration n => if selected σ then (1 : ℝ) else 0
  Real.sqrt ((1-t)*β^2) *
    (Paper.parisiCDF ν z.1 * schemeEndpointSpinCovariance s β t ht z.1 v w (p,y) +
      ∫ r in Ioi z.1, finiteSchemeRestartFreshCovariance s β t ht z.1 p y v w r
        ∂(ν : Measure Level))

theorem nativeGrid_terminal_pairing_exact {n : ℕ} (hn : 0 < n)
    (μ : Paper.ParisiMeasure) (j : ℕ) (β t : ℝ) (hβ : β ≠ 0) (ht : t < 1)
    (a : Level) (p : Couplings n × ℝ) (x : Field n) (selected : Configuration n → Bool)
    (l : Fin n) (q b : Level) (haq : a ≤ q) (hqb : q ≤ b)
    {A : Set (VectorDisorderBrownianSample n)} (hA : MeasurableSet[nativeElapsedFiltration n a q] A)
    (hfm : Measurable (nativeGridPhysicalMixedScore μ j β t ht.le a p x selected l))
    (hfi : Integrable (nativeGridPhysicalMixedScore μ j β t ht.le a p x selected l)
      ((elapsedMeasure a b).prod (vectorDisorderBrownianMeasure n))) :
    let P := vectorDisorderBrownianMeasure n
    let M := nativeGridSpinPrediction μ j β t ht.le a p x
      (fun σ => if selected σ then (1 : ℝ) else 0)
    let W (u : Level) (ω : VectorDisorderBrownianSample n) :=
      disorderVectorBrownian (((u : ℝ) - (a : ℝ)).toNNReal) ω l
    (∫ ω in A, M b ω * (W b ω - W q ω) ∂P) =
      ∫ z in Ioc q b ×ˢ A, nativeGridPhysicalMixedScore μ j β t ht.le a p x selected l z
        ∂((elapsedMeasure a b).prod P) := by
  intro P M W
  let f := nativeGridPhysicalMixedScore μ j β t ht.le a p x selected l
  let ν := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  let v := fun σ : Configuration n => if selected σ then (1 : ℝ) else 0
  have hv (σ : Configuration n) : ‖v σ‖ ≤ 1 := by dsimp [v]; split <;> norm_num
  let : IsFiniteMeasure (elapsedMeasure a b) := by
    unfold elapsedMeasure
    let : IsFiniteMeasure (volume.restrict (Icc (a : ℝ) (b : ℝ))) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    exact Measure.isFiniteMeasure_map _ _
  have hν : Paper.parisiSchemeMeasure s = ν := FRSB.parisiSchemeMeasure_grid_eq _ _
  have h := nativeGrid_terminal_pairing_of_local_mixed μ j β t hβ ht a p x v 1 hv l q b
    haq hqb hA f hfi (fun k hk u r hqu hur hrb hku hkr => ?_)
  · simpa only [max_eq_right (haq.trans hqb)] using h
  · let U := ((u : ℝ) - (a : ℝ)).toNNReal
    let R := ((r : ℝ) - (a : ℝ)).toNNReal
    let htime (q : Level) := ((q : ℝ) - (a : ℝ)).toNNReal
    let Q (v : ℝ≥0) := projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (v : ℝ))
    let Z : VectorDisorderBrownianSample n → ℝ := A.indicator (fun _ => 1)
    have hau := haq.trans hqu
    have har := hau.trans hur
    have hUR : U ≤ R := elapsed_native_time_mono a hur
    have hu : (u : ℝ) = (a : ℝ) + (U : ℝ) := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hau)]; ring
    have hr : (r : ℝ) = (a : ℝ) + (R : ℝ) := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr har)]; ring
    have hQ (w : ℝ≥0) (hw : w ≤ R) : (Q w : ℝ) = (a : ℝ) + (w : ℝ) :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one
        ⟨add_nonneg a.property.1 w.coe_nonneg,
          (add_le_add (le_refl (a : ℝ)) (show (w : ℝ) ≤ R from hw)).trans (hr ▸ r.property.2)⟩)
    have hQR : Q R = r := Subtype.ext ((hQ R le_rfl).trans hr.symm)
    have hQU : Q U = u := Subtype.ext ((hQ U hUR).trans hu.symm)
    have htimeQ (w : ℝ≥0) (hw : w ≤ R) : htime (Q w) = w := by
      unfold htime
      rw [hQ w hw, add_sub_cancel_left, Real.toNNReal_coe]
    have hleft : s.q k ≤ (a : ℝ) + (U : ℝ) := by
      rw [← hu]
      have h := (show (nativeGridLevel μ j k : ℝ) ≤ (u : ℝ) from hku)
      rwa [coe_nativeGridLevel, min_eq_left hk.le] at h
    have hright : (a : ℝ) + (R : ℝ) < s.q (k+1) := by
      rw [← hr]
      have h := (show (r : ℝ) < (nativeGridLevel μ j (k+1) : ℝ) from hkr)
      rwa [coe_nativeGridLevel, min_eq_left (Nat.succ_le_iff.mpr hk)] at h
    have hmA := (nativeElapsedFiltration n a).le q A hA
    have hmZ : Measurable[vectorBrownianFiltration n U] Z :=
      measurable_const.indicator ((nativeElapsedFiltration n a).mono hqu _ hA)
    have hZ (w : VectorDisorderBrownianSample n) : ‖Z w‖ ≤ (1 : ℝ≥0) := by
      by_cases hw : w ∈ A <;> simp [Z, hw]
    have hC := finiteSchemeRestart_cell_event_coordinate_cross_past hn s β t hβ ht a p x k
      (by omega) selected U R hUR hleft hright Z hmZ 1 hZ l
    dsimp only at hC
    rw [show projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (U : ℝ)) = u from hQU,
      show projIcc (0 : ℝ) 1 zero_le_one ((a : ℝ) + (R : ℝ)) = r from hQR] at hC
    have hL :
        (∫ ω in A, (M r ω - M u ω) * (W r ω - W u ω) ∂P) =
          ∫ ω, ((∫ σ, v σ ∂cavityVectorEndpointSpinKernel
              (Paper.parisiSchemeMeasure s) β t ht.le r
              (p, vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le a p x R ω)) -
            ∫ σ, v σ ∂cavityVectorEndpointSpinKernel
              (Paper.parisiSchemeMeasure s) β t ht.le u
              (p, vectorRestartState (Paper.parisiSchemeMeasure s) β t ht.le a p x U ω)) *
            (Z ω * disorderVectorBrownianIncrement U R ω l) ∂P := by
      rw [← integral_indicator hmA]
      apply integral_congr_ae
      refine .of_forall fun ω => ?_
      by_cases hw : ω ∈ A <;>
        simp [hw, Z, M, W, nativeGridSpinPrediction, hν, ν, v,
          disorderVectorBrownianIncrement, PiLp.sub_apply, U, R]
    have hR : (∫ ω, (∫ w in Ioc U R, Z ω * f (Q w, ω)
        ∂nonnegativeLebesgueMeasure) ∂P) =
        ∫ z in Ioc u r ×ˢ A, f z ∂((elapsedMeasure a b).prod P) := by
      have hMap := map_native_clock_crop hau hur hrb
      have hmap_int (ω : VectorDisorderBrownianSample n) :
          (∫ w in Ioc U R, f (Q w, ω) ∂nonnegativeLebesgueMeasure) =
            ∫ w in Ioc u r, f (w, ω) ∂elapsedMeasure a b := by
        rw [← hMap]
        exact (integral_map (continuous_projIcc.measurable.comp
          (measurable_const.add NNReal.continuous_coe.measurable)).aemeasurable
          ((hfm.comp measurable_prodMk_right).aestronglyMeasurable)).symm
      simp_rw [integral_const_mul, hmap_int]
      have hI (ω : VectorDisorderBrownianSample n) :
          Z ω * (∫ w in Ioc u r, f (w, ω) ∂elapsedMeasure a b) =
            A.indicator (fun y => ∫ w in Ioc u r, f (w, y) ∂elapsedMeasure a b) ω := by
        by_cases hω : ω ∈ A <;> simp [Z, hω]
      simp_rw [hI, integral_indicator hmA]
      rw [← Measure.prod_restrict]
      exact (integral_prod_symm _ (hfi.mono_measure
        (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))).symm
    simp only [max_eq_right hau, max_eq_right har]
    refine hL.trans (hC.trans ?_)
    refine (integral_congr_ae (.of_forall fun ω => ?_)).trans hR
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    have he : (((Q w : Level) : ℝ) - (a : ℝ)).toNNReal = w := htimeQ w hw.2
    dsimp only [f, nativeGridPhysicalMixedScore]
    rw [he]

end SKUpper
