module
public import UCurvaturePairCells

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical BigOperators ENNReal Topology

namespace SKSharp.UpperFlank
noncomputable section

theorem actualFree_interval_price (D : Trial) (atomless : ∀ q : Level, freeMeasure D {q} = 0)
    {x y : Level} (hxy : x ≤ y) : (freeMeasure D).real (Icc x y) ≤ cdf D y-cdf D x := by
  have floor : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩
  have intervals : Ioc x y =ᵐ[freeMeasure D] Icc x y := Ioc_ae_eq_Icc' (atomless x)
  have increment : (freeMeasure D).real (Ioc x y) = cdf D y-cdf D x :=
    QuantitativeFollowup.nativeStreaming_free_real_Ioc D.profile.val D.s floor D.profile.property x y hxy
  exact le_of_eq ((measureReal_congr intervals.symm).trans increment)

theorem actualStrip_price {D : Trial} (hCDF : Continuous (fun q : Level => cdf D q))
    (atomless : ∀ q : Level, freeMeasure D {q} = 0) {H : ℝ} (hH : 0 ≤ H)
    {π : Measure (Level × Level)} (hDom : π.map Prod.snd ≤ freeMeasure D)
    (hSpan : ∀ᵐ z ∂π, cdf D z.1-cdf D z.2 ≤ H) (x : Level) :
    π.real {z | z.2 ≤ x ∧ x ≤ z.1} ≤ H := by
  let E := {q : Level | q ≤ x ∧ cdf D x-H ≤ cdf D q}
  have hE : E.Nonempty := ⟨x,le_rfl,sub_le_self _ hH⟩
  have hClosed : IsClosed E := isClosed_Iic.inter (isClosed_le continuous_const hCDF)
  let y := sInf E
  have hy : y ∈ E := hClosed.isCompact.sInf_mem hE
  have hSub : E ⊆ Icc y x := fun q hq => ⟨sInf_le hq,hq.1⟩
  have hCost : (freeMeasure D).real (Icc y x) ≤ H :=
    (actualFree_interval_price D atomless hy.1).trans (by linarith only [hy.2])
  have hSet : {z : Level × Level | z.2 ≤ x ∧ x ≤ z.1} ≤ᵐ[π] Prod.snd ⁻¹' Icc y x := by
    filter_upwards [hSpan] with z hz hz'
    apply hSub
    have hr : cdf D x ≤ cdf D z.1 := Paper.parisiCDF_monotone D.profile.val hz'.2
    exact ⟨hz'.1,by linarith only [hz,hr]⟩
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  calc
    _ ≤ (π.map Prod.snd).real (Icc y x) := by
      rw [measureReal_def,measureReal_def,Measure.map_apply measurable_snd measurableSet_Icc]
      exact ENNReal.toReal_mono (by
        rw [← Measure.map_apply measurable_snd measurableSet_Icc]
        exact ne_top_of_le_ne_top (measure_ne_top _ _) (hDom _)) (measure_mono_ae hSet)
    _ ≤ _ := (ENNReal.toReal_mono (measure_ne_top _ _) (hDom _)).trans hCost

theorem actualNearWeight {D : Trial} (hN : 3 ≤ D.N) (hρ : 0 < D.ρ)
    (hinv : (D.N:ℝ)⁻¹ ≤ D.ρ/4) (q : Level)
    (hNear : |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4) :
    D.ρ/2 ≤ multiplierGap D q ∧ multiplierGap D q ≤ 2*D.ρ := by
  have hN₀ := Nat.cast_pos (α:=ℝ).mpr D.positiveSize
  have hN' : (3:ℝ) ≤ D.N := by exact_mod_cast hN
  let c := fieldSpeed D.β D.ρ
  let a := incidentVariance D
  let d := scalarSpeed D
  let k := responseFactor D
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _) hρ.le
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
    (sub_nonneg.mpr D.timeRange.2)) (by linarith only [hN'])) hN₀.le
  have hScale : d = D.β^2*(1-(1-D.ρ)/(D.N:ℝ)) := by
    unfold d scalarSpeed incidentVariance fieldSpeed oldTime
    field_simp [hN₀.ne']
    ring
  have hFrac : (1-D.ρ)/(D.N:ℝ) ≤ 1/3 := (div_le_iff₀ hN₀).2 (by linarith only [hN',hρ])
  have hLow : (2/3)*D.β^2 ≤ d := by
    rw [hScale]
    nlinarith only [mul_nonneg (sq_nonneg D.β) (sub_nonneg.mpr hFrac)]
  have hHigh : d ≤ D.β^2 := by
    rw [hScale]
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (div_nonneg (sub_nonneg.mpr D.timeRange.2) hN₀.le))
  have hd : 0 < d := (mul_pos (by norm_num) (sq_pos_of_pos D.positiveBeta)).trans_le hLow
  have hAd : a/d ∈ Icc (0:ℝ) 1 := ⟨div_nonneg ha hd.le,
    (div_le_one₀ hd).2 (le_add_of_nonneg_left hc)⟩
  have hR : ((D.N:ℝ)-1)/D.N ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith only [hN']) hN₀.le,(div_le_one₀ hN₀).2 (by linarith)⟩
  have hk : k ∈ Icc (0:ℝ) 1 := by
    change 0 ≤ _ ∧ _ ≤ 1
    unfold k responseFactor
    rw [mul_div_assoc]
    exact ⟨mul_nonneg hR.1 hAd.1,(mul_le_of_le_one_right hR.1 hAd.2).trans hR.2⟩
  have hK : 1-k = c/d + (D.N:ℝ)⁻¹*(a/d) := by
    have h := show c+a=d from rfl
    unfold k responseFactor
    change 1 - (((D.N:ℝ)-1)/(D.N:ℝ))*a/d = _
    field_simp [hd.ne',hN₀.ne']
    linear_combination -(D.N:ℝ)*h
  have hcRatio : c/d ∈ Icc D.ρ ((3/2)*D.ρ) := by
    refine ⟨(le_div_iff₀ hd).2 ?_,(div_le_iff₀ hd).2 ?_⟩
    · exact (mul_le_mul_of_nonneg_left hHigh hρ.le).trans_eq (by unfold c fieldSpeed; ring)
    · have h := mul_le_mul_of_nonneg_left hLow (show 0 ≤ (3/2:ℝ)*D.ρ by positivity)
      exact (show c = (3/2)*D.ρ*((2/3)*D.β^2) by unfold c fieldSpeed; ring).le.trans h
  have hGap : D.ρ ≤ 1-k ∧ 1-k ≤ (7/4)*D.ρ := by
    rw [hK]
    refine ⟨hcRatio.1.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hN₀.le) hAd.1)),?_⟩
    have h := (mul_le_of_le_one_right (inv_nonneg.mpr hN₀.le) hAd.2).trans hinv
    linarith only [hcRatio.2,h]
  have hKval : |k*(imageMultiplier D (varianceMap D q)-1)| ≤ D.ρ/4 := by
    rw [abs_mul,abs_of_nonneg hk.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hk.2).trans hNear
  have hVal := abs_le.mp hKval
  simp only [mul_sub,mul_one] at hVal
  change D.ρ/2 ≤ 1-k*imageMultiplier D (varianceMap D q) ∧
    1-k*imageMultiplier D (varianceMap D q) ≤ 2*D.ρ
  constructor <;> linarith only [hGap.1,hGap.2,hVal.1,hVal.2,hρ]

theorem actualNearWeight_move {D : Trial} {i : ℕ} {far B C : ℝ} {p q : Level}
    (hC : 0 < C) (hB : 0 < B) (hNear : ScalarNearBandOn D i far C)
    (hκ : |responseFactor D| ≤ 1) (hqp : q ≤ p)
    (hKeep : varianceMap D q ∉ curvatureSelection D (scalarNearBand D i far) B)
    (hCell : ∃ j, varianceMap D q ∈ variationCell D (scalarNearBand D i far) B j ∧
      varianceMap D p ∈ variationCell D (scalarNearBand D i far) B j) :
    |multiplierGap D p-multiplierGap D q| ≤ 2*B*((varianceMap D p:ℝ)-(varianceMap D q:ℝ)) := by
  let I := scalarNearBand D i far
  let x := varianceMap D q
  let y := varianceMap D p
  obtain ⟨j,hx,hy⟩ := hCell
  have hxy : x ≤ y := hNear.2.1.monotone hqp
  obtain ⟨V,hV,_⟩ := (curvatureCutsVariationThresholdMesh_of_deps D I C (bandValue D.s i) hC
    (Geometry.bandValue_pos D i) hNear.1).2.2.2 B hB
  have hj := (hV.1 j).2 ⟨x,hx⟩
  have hInt := (hV.2.1 j hj).2.1
  have hκall (z : Level) (hz : z ∈ variationCell D I B j) : |rightCurvature D z| ≤ 2*B := by
    by_contra! h
    exact hKeep ⟨j,hx,z,hz,h⟩
  have hFT := (hNear.1.2.2.2.2.2.2 x (subset_closure hx.1) y (subset_closure hy.1) hxy).1
  have hIntC : |∫ t in (x:ℝ)..(y:ℝ), rightCurvature D (projIcc 0 1 (by norm_num) t)| ≤
      2*B*((y:ℝ)-(x:ℝ)) := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*B) ?_).trans_eq ?_
    · intro t ht
      have ht₀ : t ∈ Ioc (x:ℝ) (y:ℝ) := by simpa only [uIoc_of_le (show (x:ℝ) ≤ (y:ℝ) from hxy)] using ht
      have ht' : t ∈ Icc (x:ℝ) (y:ℝ) := ⟨ht₀.1.le,ht₀.2⟩
      rw [projIcc_of_mem _ ⟨x.2.1.trans ht'.1,ht'.2.trans y.2.2⟩,Real.norm_eq_abs]
      exact hκall _ (hInt x hx y hy ⟨Subtype.mk_le_mk.mpr ht'.1,Subtype.mk_le_mk.mpr ht'.2⟩)
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (x:ℝ) ≤ (y:ℝ) from hxy))]
  have hEq : multiplierGap D p-multiplierGap D q =
      -responseFactor D*(imageMultiplier D y-imageMultiplier D x) := by unfold multiplierGap x y; ring
  rw [hEq,abs_mul,abs_neg,hFT]
  exact (mul_le_of_le_one_left (abs_nonneg _) hκ).trans hIntC

end
end SKSharp.UpperFlank
