module
public import URankScope
public import URankScale
public import UCoarseScale
public import SKUpper.Geometry.Extraction

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem cdf_span_from_coarse {D : Trial} (hClock : VarianceClockGeometry D)
    {b : ℕ} {q t p : Level} (hqt : q ≤ t) (hq : q ∈ cdfBand D b) (ht : t ∈ cdfBand D b)
    (hp : p ∈ Icc q t) {K H : ℝ}
    (hCoarse : ∀ u w, BandIntervalAxis.coordinate D .scalar p ∈ Icc u w →
      (((freeMeasure D).restrict (cdfBand D b)).map (BandIntervalAxis.coordinate D .scalar)).real (Icc u w) ≤
        K*(w-u+H)) :
    cdf D t-cdf D q ≤ K*(BandIntervalAxis.coordinate D .scalar t-
      BandIntervalAxis.coordinate D .scalar q+H) := by
  let θ := BandIntervalAxis.coordinate D .scalar
  let μ := (freeMeasure D).restrict (cdfBand D b)
  have hFin : IsFiniteMeasure (freeMeasure D) := ⟨freeMeasure_univ_lt_top D⟩
  have hθ : Measurable θ := (continuous_subtype_val.comp (varianceMap_continuous hClock)).measurable
  have hMono : StrictMono θ := fun _ _ hxy => hClock.2.2.2.2.1 hxy
  have hPre : θ ⁻¹' Icc (θ q) (θ t) = Icc q t := by
    ext x
    exact ⟨fun hx => ⟨hMono.le_iff_le.mp hx.1,hMono.le_iff_le.mp hx.2⟩,
      fun hx => ⟨hMono.monotone hx.1,hMono.monotone hx.2⟩⟩
  have hS : Ioc q t ⊆ cdfBand D b := fun _ h => Geometry.cdfBand_interval D b q hq t ht ⟨h.1.le,h.2⟩
  have hF : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have hI : (freeMeasure D).real (Ioc q t) = cdf D t-cdf D q :=
    QuantitativeFollowup.nativeStreaming_free_real_Ioc D.profile.val D.s hF D.profile.property q t hqt
  have hMp : (μ.map θ).real (Icc (θ q) (θ t)) = μ.real (Icc q t) := by
    rw [map_measureReal_apply hθ measurableSet_Icc,hPre]
  calc
    _ = (freeMeasure D).real (Ioc q t) := hI.symm
    _ = μ.real (Ioc q t) := by unfold μ; rw [measureReal_restrict_apply measurableSet_Ioc,inter_eq_left.mpr hS]
    _ ≤ μ.real (Icc q t) := measureReal_mono Ioc_subset_Icc_self
    _ = (μ.map θ).real (Icc (θ q) (θ t)) := hMp.symm
    _ ≤ _ := hCoarse (θ q) (θ t) ⟨hMono.monotone hp.1,hMono.monotone hp.2⟩

def upperTotalSpan (r A : ℝ) (j i : ℕ) : ℝ :=
  (16*A)*upperGrowth A j*(2:ℝ)^i*upperRankShift r A i

theorem upper_total_span {D : Trial} (hClock : VarianceClockGeometry D) {b j i : ℕ}
    {r A v : ℝ} (hr : 0 < r) (hA : 1 ≤ A) (_hv : 0 ≤ v) (hv₁ : v ≤ 1)
    {q t p u : Level} (hqt : q ≤ t) (htp : t ≤ p) (hpu : p ≤ u)
    (hq : q ∈ cdfBand D b) (hu : u ∈ cdfBand D b)
    (hPairPhysical : (t:ℝ)-(q:ℝ) ≤ rankWidth r A)
    (hPairScalar : BandIntervalAxis.coordinate D .scalar t-
      BandIntervalAxis.coordinate D .scalar q ≤ rankWidth r A)
    (hSpanPhysical : (u:ℝ)-(t:ℝ) ≤ 2*upperGrowth A j*(2:ℝ)^i*upperRankShift r A i)
    (hSpanScalar : BandIntervalAxis.coordinate D .scalar u-BandIntervalAxis.coordinate D .scalar t ≤
      8*upperGrowth A j*(2:ℝ)^i*upperRankShift r A i)
    (hCoarse : ∀ a b', BandIntervalAxis.coordinate D .scalar p ∈ Icc a b' →
      (((freeMeasure D).restrict (cdfBand D b)).map (BandIntervalAxis.coordinate D .scalar)).real (Icc a b') ≤
        upperSlope A v*(b'-a+rankWidth r A)) :
    ((u:ℝ)-(q:ℝ) ≤ upperTotalSpan r A j i) ∧
      (BandIntervalAxis.coordinate D .scalar u-BandIntervalAxis.coordinate D .scalar q ≤ upperTotalSpan r A j i) ∧
      (cdf D u-cdf D q ≤ upperTotalSpan r A j i) := by
  let l := upperRankShift r A i
  let P := upperGrowth A j*(2:ℝ)^i
  let θ := BandIntervalAxis.coordinate D .scalar
  let H := rankWidth r A
  have hA₀ := zero_lt_one.trans_le hA
  have hP : 1 ≤ P := by
    unfold P upperGrowth
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hA) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) j)))) (one_le_pow₀ (by norm_num))
  have hl := upperRankShift_pos hr hA₀ i
  have hL : H ≤ P*l := by
    unfold H
    calc
      rankWidth r A ≤ r*A^upperShiftExponent := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hA (by unfold upperShiftExponent; norm_num)).trans_eq
          (Real.rpow_natCast A _)) hr.le
      _ ≤ upperShift r A i := by
        unfold upperShift
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      _ ≤ l := le_mul_of_one_le_left (upperShift_pos hr hA₀ i).le hA
      _ ≤ _ := le_mul_of_one_le_left hl.le hP
  have hPl : 0 ≤ P*l := mul_nonneg (zero_le_one.trans hP) hl.le
  have hBig : 16*(P*l) ≤ upperTotalSpan r A j i := by
    unfold upperTotalSpan
    calc
      _ ≤ A*(16*(P*l)) := le_mul_of_one_le_left (by positivity) hA
      _ = _ := by unfold P l; ring
  have hK : upperSlope A v ≤ A := by
    rw [upperSlope_eq hA₀]
    refine (mul_le_of_le_one_right (Real.rpow_nonneg hA₀.le _) (Real.sqrt_le_one.mpr hv₁)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (13/25:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have hK₀ : 0 ≤ upperSlope A v := by rw [upperSlope_eq hA₀]; positivity
  have hR := cdf_span_from_coarse hClock (hqt.trans (htp.trans hpu)) hq hu
    ⟨hqt.trans htp,hpu⟩ hCoarse
  have hp' : (u:ℝ)-(q:ℝ) ≤ 3*(P*l) := by
    dsimp [P,l,H] at *
    nlinarith only [hPairPhysical,hSpanPhysical,hL]
  have hφ : θ u-θ q ≤ 9*(P*l) := by
    have ha : θ u-θ t ≤ 8*(P*l) := hSpanScalar.trans_eq (by unfold P l; ring)
    change θ t-θ q ≤ H at hPairScalar
    linarith only [ha,hPairScalar,hL]
  refine ⟨hp'.trans ((by linarith only [hPl] : 3*(P*l) ≤ 16*(P*l)).trans hBig),
    hφ.trans ((by linarith only [hPl] : 9*(P*l) ≤ 16*(P*l)).trans hBig),?_⟩
  have hSpan : θ u-θ q+H ≤ 16*(P*l) := by linarith only [hφ,hL,hPl]
  exact hR.trans ((mul_le_mul_of_nonneg_left hSpan hK₀).trans
    ((mul_le_mul_of_nonneg_right hK (by positivity)).trans_eq (by unfold upperTotalSpan P l; ring)))

open SKSharp.BudgetScale in
theorem upper_total_span_small_eventually (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ A : ℝ, 1 ≤ A → A ≤ (ell n)^B →
      ∀ j i : ℕ, 16*upperGrowth A j*(2:ℝ)^i*upperRankShift (radius n) A i ≤
        (radius n)^(499/500:ℝ) → upperTotalSpan (radius n) A j i ≤ (radius n)^(199/200:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),polylog_negligible (by norm_num : (1:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) < 3/1000) B] with n hn hPoly A hA hA' j i hSpan
  have hr := radius_pos hn
  have hA'' := hA'.trans (by simpa only [one_mul] using hPoly)
  have hShift := upperRankShift_pos hr (zero_lt_one.trans_le hA) i
  calc
    _ = A*(16*upperGrowth A j*(2:ℝ)^i*upperRankShift (radius n) A i) := by unfold upperTotalSpan; ring
    _ ≤ (radius n)^(-(3/1000:ℝ))*(radius n)^(499/500:ℝ) :=
      mul_le_mul hA'' hSpan (by unfold upperGrowth; positivity) (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [← Real.rpow_add hr]; norm_num

end
end SKSharp.UpperFlank
