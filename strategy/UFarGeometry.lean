module
public import UFarSummation
public import SKUpper.Statements.II.CommonRootWidth
public import SKUpper.Statements.IV.ActualCurvatureV2
public import SKUpper.Statements.III.SingleForkStationarityParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set SKUpper
open scoped Topology ENNReal

namespace SKSharp
noncomputable section

private theorem farBand_upperCDF {D : Trial} {i : ℕ} {q : Level} (h : q ∈ cdfBand D i) :
    cdf D q ≤ 2 * bandValue D.s i :=
  h.2.2.elim le_of_lt (fun hh => hh.2.trans_le hh.1.le)

abbrev farCurvatureReal (D : Trial) (x : ℝ) : ℝ :=
  rightCurvature D (projIcc 0 1 (by norm_num) x)

structure FarScalarCalculus (D : Trial) : Prop where
  curve : Continuous (rightCurvature D)
  multiplier : ContinuousOn (imageMultiplier D) (Icc 0 1)
  displacement : ContinuousOn (fun x : ℝ => imageGamma D x - x) (Icc 0 1)
  displacement_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
    HasDerivAt (fun y : ℝ => imageGamma D y - y) (imageMultiplier D x - 1) x
  multiplier_inc : ∀ x y : Level, x ≤ y →
    imageMultiplier D y - imageMultiplier D x = ∫ p in (x : ℝ)..(y : ℝ), farCurvatureReal D p
  displacement_inc : ∀ x y : Level, x ≤ y →
    scalarDisplacement D y - scalarDisplacement D x =
      ∫ p in (x : ℝ)..(y : ℝ), imageMultiplier D p - 1
  weighted : ∀ p : Level, (p : ℝ) * (imageMultiplier D p - 1) - scalarDisplacement D p =
    ∫ y in (0 : ℝ)..(p : ℝ), y * farCurvatureReal D y

theorem farScalarCalculus_of_actual (D : Trial) (hβ : 1 < D.β)
    (hSpeed : scalarSpeed D ∈ Icc (D.β ^ 2 / 2) (D.β ^ 2))
    (hCDF : Continuous (scalarFullCDF D))
    (hActual : ActualCurvatureV2Statement) : FarScalarCalculus D := by
  have hd : 0 < scalarSpeed D := lt_of_lt_of_le (by positivity) hSpeed.1
  have hCdfRel : ContinuousOn (Paper.parisiCDF (imageProfile D)) (Icc (0 : ℝ) 1) :=
    continuousOn_iff_continuous_domRestrict.2 hCDF
  have htrace := (hActual.2.2.1 D.β hβ (scalarSpeed D) hSpeed (imageProfile D)).2 hCdfRel
  have hc : Continuous (rightCurvature D) := htrace.1
  have hk : ContinuousOn (imageMultiplier D) (Icc 0 1) := by
    exact (FRSB.continuousOn_GammaPrime _ (Real.sqrt_pos.mpr hd).ne' (imageProfile D)).congr
      (fun x _ => HexagonPaper.scalarVarianceK_eq_GammaPrime _ hd _ x)
  have hNative := hActual.1 D.β hβ (scalarSpeed D) hSpeed (imageProfile D)
  have hG : ContinuousOn (fun x : ℝ => imageGamma D x - x) (Icc 0 1) :=
    (fun _ hx => ((hNative.2.2.2.2 _ hx).2).continuousWithinAt.sub continuousWithinAt_id)
  have hK' (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (imageMultiplier D) (farCurvatureReal D x) x := by
    have he := htrace.2.2.1 (projIcc 0 1 (by norm_num) x)
    change farCurvatureReal D x = _ at he
    rw [he, projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
    exact htrace.2.2.2 x hx
  have hG' (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun y : ℝ => imageGamma D y - y) (imageMultiplier D x - 1) x :=
    (HexagonPaper.scalar_variance_Gamma_hasDerivAt (scalarSpeed D) hd (imageProfile D) x hx).sub
      (hasDerivAt_id x)
  have hcR : Continuous (farCurvatureReal D) := hc.comp continuous_projIcc
  refine ⟨hc, hk, hG, hG', ?_, ?_, ?_⟩
  · intro x y hxy
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (hk.mono (Icc_subset_Icc x.property.1 y.property.2))
      (fun p hp => hK' p (Ioo_subset_Ioo x.property.1 y.property.2 hp))
      (hcR.intervalIntegrable _ _)
  · intro x y hxy
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (hG.mono (Icc_subset_Icc x.property.1 y.property.2))
      (fun p hp => hG' p (Ioo_subset_Ioo x.property.1 y.property.2 hp))
      (((hk.sub continuousOn_const).mono
        (Icc_subset_Icc x.property.1 y.property.2)).intervalIntegrable_of_Icc hxy)
  · intro p
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun y : ℝ =>
      y * (imageMultiplier D y - 1) - (imageGamma D y - y)) p.property.1
      (((continuousOn_id.mul (hk.sub continuousOn_const)).sub hG).mono
        (Icc_subset_Icc le_rfl p.property.2))
      (fun x hx => by
        have hx' : x ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo le_rfl p.property.2 hx
        have h := ((hasDerivAt_id x).mul ((hK' x hx').sub_const 1)).sub (hG' x hx')
        convert h using 1 <;> first
        | rfl
        | simp only [Pi.mul_apply, id_eq]; ring)
      ((continuous_id.mul hcR).intervalIntegrable _ _)
    simpa [scalarDisplacement, show imageGamma D 0 = 0 from hNative.2.2.2.1] using hh.symm

theorem farGeometry_of_actual (D : Trial) (K : Constants D.β) (i m : ℕ)
    (hc : FarScalarCalculus D) (hMap : StrictMono (varianceMap D))
    (honto : Function.Surjective (varianceMap D)) (htop : varianceMap D 1 = 1)
    (hCDF : ∀ q, scalarFullCDF D (varianceMap D q) = cdf D q)
    (hMass : ((freeMeasure D).restrict (cdfBand D i)).real univ ≤ 2 * bandValue D.s i)
    (Δ B r c C : ℝ) (hB : 1 ≤ B) (hc0 : 0 < c) (hC : 0 ≤ C)
    (hΔ : 0 ≤ Δ) (hr : r < 1) (hsmall : 2 * B * Δ ≤ r)
    (hFar : 2 ≤ K.far) (hFarB : 4 * B ≤ K.far) (hFarC : 6 * C ≤ c * K.far)
    (hWidth : RightCDFComparisonOn (imageCDF D) Δ B)
    (hLower : ∀ p : Level, (p : ℝ) ≤ r → c * (p : ℝ) - C * scalarFullCDF D p ≤ rightCurvature D p)
    (hDb : 0 < baseDefect D.N D.β D.ρ)
    (hInt : Integrable (fun q => scalarDisplacement D (varianceMap D q))
      ((freeMeasure D).restrict (farShell D i m K.far))) :
    CompleteFarShellGeometryOn D i m K.far Δ r (c / 6)
        (1 + 2 * B + (baseDefect D.N D.β D.ρ ^ (1/5 : ℝ))⁻¹) ∧
      ((farShell D i m K.far).Nonempty → farRadius m ≤ 2 * B * Δ) := by
  let A := farShell D i m K.far
  let I := varianceMap D '' A
  let v := bandValue D.s i
  let j := farRadius m
  let W := 1 + 2 * B + (baseDefect D.N D.β D.ρ ^ (1/5 : ℝ))⁻¹
  have hv := Geometry.bandValue_pos D i
  let : IsFiniteMeasure (freeMeasure D) :=
    QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  have hB0 : 0 ≤ B := zero_le_one.trans hB

  have hW : 1 ≤ W := by
    dsimp [W]
    linarith only [hB0, inv_nonneg.mpr (Real.rpow_nonneg hDb.le (1/5 : ℝ))]
  have hJ0 : 0 < j := by dsimp [j, farRadius]; positivity
  have hJ1 : j ≤ 1 := by
    exact (inv_le_one₀ (pow_pos (by norm_num : (0:ℝ) < 2) m)).2
      (one_le_pow₀ (by norm_num))
  have hA : IsIntervalPart A := by
    intro x hx y hy z hz
    have hz' := Geometry.farMeshShell_interval D i m K.far hMap htop x (.inl hx) y (.inl hy) hz
    exact hz'.resolve_right (fun h =>
      (lt_of_le_of_lt (show (z : ℝ) ≤ (y : ℝ) from hz.2) hy.2.2.2.1).ne h.2.1)
  have hI : IsIntervalPart I := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ p hp
    obtain ⟨z, rfl⟩ := honto p
    exact ⟨z, hA x hx y hy ⟨hMap.le_iff_le.mp hp.1, hMap.le_iff_le.mp hp.2⟩, rfl⟩
  have hCDF' (p : Level) (hp : p ∈ I) (x : Level) (hx : x ≤ p) :
      scalarFullCDF D x ≤ 2 * v := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact (Paper.parisiCDF_monotone _ hx).trans ((hCDF q).trans_le (farBand_upperCDF hq.1))
  have hPoint (p : Level) (hp : p ∈ I) :
      K.far * v < (p : ℝ) ∧ j ≤ (p : ℝ) ∧ (p : ℝ) < 2 * j ∧ (p : ℝ) ≤ 2 * B * Δ := by
    obtain ⟨q, hq, rfl⟩ := hp
    have hp := hq.2.2.2.2
    refine ⟨hp.1, hp.2.1, hp.2.2, ?_⟩
    have h := (hWidth (varianceMap D q) (varianceMap D q).property).2
    have hm := mul_le_mul_of_nonneg_left (add_le_add_left (farBand_upperCDF hq.1) Δ) hB0
    change (varianceMap D q : ℝ) ≤ B * (scalarFullCDF D (varianceMap D q) + Δ) at h
    rw [hCDF q] at h
    nlinarith only [h, hm, hp.1, mul_le_mul_of_nonneg_right hFarB hv.le]
  have hBound : A.Nonempty → j ≤ 2 * B * Δ := by
    rintro ⟨q, hq⟩
    have h := hPoint _ ⟨q, hq, rfl⟩
    exact h.2.1.trans h.2.2.2
  refine ⟨⟨hMap, Set.OrdConnected.measurableSet ⟨hA⟩, hA, hI, ?_, hInt.abs, ?_,
    hCDF', ?_⟩, hBound⟩
  · rw [measureReal_restrict_apply_univ] at hMass ⊢
    exact (measureReal_mono (fun _ hq => hq.1 : A ⊆ cdfBand D i)).trans hMass
  · intro hAne
    obtain ⟨q, hq⟩ := hAne
    have h := hPoint _ ⟨q, hq, rfl⟩
    have hSv : D.s ≤ v := le_mul_of_one_le_left D.floorRange.1.le (one_le_pow₀ (by norm_num))
    have hDpos := Real.rpow_pos_of_pos hDb (1/5 : ℝ)
    refine ⟨?_, ?_, ?_, fun p hp => ?_⟩
    · have hWInv := (inv_le_one₀ (zero_lt_one.trans_le hW)).2 hW
      have hvj : v ≤ j := by nlinarith only [h.1, h.2.2.1, mul_le_mul_of_nonneg_right hFar hv.le]
      exact (mul_le_of_le_one_left D.floorRange.1.le hWInv).trans (hSv.trans hvj)
    · have hW' : 2 * B ≤ W := by dsimp [W]; linarith only [inv_nonneg.mpr hDpos.le]
      calc
        j ≤ 2 * B * Δ := hBound ⟨q, hq⟩
        _ ≤ W * Δ := mul_le_mul_of_nonneg_right hW' hΔ
        _ ≤ W * (v + Δ) := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left hv.le) (zero_le_one.trans hW)
    · have hInv : (baseDefect D.N D.β D.ρ ^ (1/5 : ℝ))⁻¹ ≤ W := by
        dsimp [W]
        linarith only [hB0]
      exact hJ1.trans ((inv_mul_cancel₀ hDpos.ne').symm.le.trans
        (mul_le_mul_of_nonneg_right hInv hDpos.le))
    · exact closure_minimal (fun p hp => (hPoint p hp).2.2.2.trans hsmall)
        (isClosed_le continuous_subtype_val continuous_const) hp
  · intro p hp
    let x : ℝ := p
    have h := hPoint p hp
    have hx0 : 0 < x := hJ0.trans_le h.2.1
    have hxr : x ≤ r := h.2.2.2.trans hsmall
    have hcont : Continuous (farCurvatureReal D) := hc.curve.comp continuous_projIcc
    let f : ℝ → ℝ := fun y => y * (c * y - C * (2 * v))
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hIntLower := intervalIntegral.integral_mono_on (μ := volume) hx0.le
      (hf.intervalIntegrable _ _)
      ((continuous_id.mul hcont).intervalIntegrable _ _) (fun y hy => by
        let z := projIcc 0 1 (by norm_num) y
        have hZ : (z : ℝ) = y := by
          dsimp [z]
          rw [projIcc_of_mem _ ⟨hy.1, hy.2.trans p.property.2⟩]
        have hBound := hCDF' p hp z (show (z : ℝ) ≤ (p : ℝ) by rw [hZ]; exact hy.2)
        have hK := hLower z (by rw [hZ]; exact hy.2.trans hxr)
        rw [hZ] at hK
        exact mul_le_mul_of_nonneg_left
          ((sub_le_sub_left (mul_le_mul_of_nonneg_left hBound hC) _).trans hK) hy.1)
    have hfInt : (∫ y in (0:ℝ)..x, f y) = c * x^3/3 - C * v * x^2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun y : ℝ => c*y^3/3 - C*v*y^2) hx0.le (by fun_prop)
        (fun y _ => by
          convert ((((hasDerivAt_pow 3 y).const_mul c).div_const 3).sub
            ((hasDerivAt_pow 2 y).const_mul (C*v))) using 1
          simp only [f, Nat.cast_ofNat]
          ring)
        (hf.intervalIntegrable _ _)
      simpa using h
    have hvx : 6*C*v ≤ c*x :=
      (mul_le_mul_of_nonneg_right hFarC hv.le).trans
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h.1.le hc0.le)
    have hLow : (c/6)*x^3 ≤ x * (imageMultiplier D x - 1) - scalarDisplacement D p := by
      rw [hfInt] at hIntLower
      have hp' : (c/6)*x^3 ≤ c * x^3 / 3 - C * v * x^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hvx) (sq_nonneg x)]
      exact hp'.trans (hIntLower.trans_eq (hc.weighted p).symm)
    refine ⟨hc.weighted p, hLow, (x * (imageMultiplier D x - 1) - scalarDisplacement D p) / x^2,
      ?_, ?_⟩
    · apply (le_div_iff₀ (sq_pos_of_pos hx0)).2
      calc
        _ ≤ (c/6)*x*x^2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h.2.1 (by positivity)) (sq_nonneg x)
        _ = (c/6)*x^3 := by ring
        _ ≤ _ := hLow
    · have h := (hc.displacement_deriv x ⟨hx0, hxr.trans_lt hr⟩).div
        (hasDerivAt_id x) hx0.ne'
      convert h using 1 <;> first
      | rfl
      | simp [scalarDisplacement, x, mul_comm]

end
end SKSharp
