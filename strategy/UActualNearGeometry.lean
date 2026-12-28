module
public import UNativeFarGeometry
public import SKUpper.Definitions.Local.IV.HeightCutsV2
public import SKUpper.Definitions.Local.IV.CurvatureCuts
import all UNativeFarGeometry
import all UFarGeometry
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Topology ENNReal Classical

namespace SKSharp
noncomputable section

open private nativeFarSpeed from UNativeFarGeometry
open private farBand_upperCDF from UFarGeometry
open private bandMass from LowBands

private theorem actualNearGeometry_of_scalar (D : Trial) (K : Constants D.β) (i : ℕ) (C : ℝ)
    (hc : FarScalarCalculus D) (hMap : StrictMono (varianceMap D))
    (hCont : Continuous (varianceMap D)) (hOnto : Function.Surjective (varianceMap D))
    (hCDF : Continuous (scalarFullCDF D))
    (hCDFEq : ∀ q, scalarFullCDF D (varianceMap D q) = cdf D q)
    (hMass : ((freeMeasure D).restrict (cdfBand D i)).real univ ≤ 2 * bandValue D.s i)
    (hAtom : ∀ q : Level, freeMeasure D {q} = 0) (hFar : K.far ≤ C)
    (hVariation : ∀ (v : ℝ), 0 ≤ v → ∀ J : Set Level, OrdConnected J →
      (∀ p ∈ J, (p : ℝ) ≤ K.far * v ∧ scalarFullCDF D p ≤ 2 * v) →
      (1 ∈ J → ContinuousOn (Paper.parisiCDF (imageProfile D)) (Icc (0 : ℝ) 1)) →
      (⨆ p ∈ J, ENNReal.ofReal |rightCurvature D p|) +
        eVariationOn (rightCurvature D) J ≤ ENNReal.ofReal (C * v)) :
    ScalarNearBandOn D i K.far C ∧ HeightBandGeometryOn D (scalarNearBand D i K.far)
      (bandValue D.s i) C := by
  let I := scalarNearBand D i K.far
  let v := bandValue D.s i
  have hv := Geometry.bandValue_pos D i
  have hC : 0 ≤ C := K.positive.2.2.1.le.trans hFar
  have hCv : 0 ≤ C*v := mul_nonneg hC hv.le
  have hI : IsIntervalPart I := Geometry.scalarNearBand_interval D i K.far hMap hOnto
  have hConn : OrdConnected (closure I) :=
    isPreconnected_iff_ordConnected.mp (isPreconnected_iff_ordConnected.mpr ⟨hI⟩).closure
  have hOn (p : Level) (hp : p ∈ I) : (p : ℝ) ≤ K.far * v ∧ scalarFullCDF D p ≤ 2 * v := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨hq.2, (hCDFEq q).trans_le (farBand_upperCDF hq.1)⟩
  have hOnCl (p : Level) (hp : p ∈ closure I) :
      (p : ℝ) ≤ K.far * v ∧ scalarFullCDF D p ≤ 2 * v :=
    ⟨closure_minimal (fun x hx => (hOn x hx).1) (isClosed_le continuous_subtype_val continuous_const) hp,
      closure_minimal (fun x hx => (hOn x hx).2) (isClosed_le hCDF continuous_const) hp⟩
  have hV := hVariation v hv.le (closure I) hConn hOnCl
    (fun _ => continuousOn_iff_continuous_domRestrict.2 hCDF)
  let V := eVariationOn (rightCurvature D) (closure I)
  have hRaw : V ≤ ENNReal.ofReal (C*v) :=
    (le_add_left le_rfl : V ≤ (⨆ p ∈ closure I, ENNReal.ofReal |rightCurvature D p|) + V).trans hV
  have hFin : V < ⊤ := hRaw.trans_lt ENNReal.ofReal_lt_top
  have hVle (p : Level) (hp : p ∈ closure I) :
      |rightCurvature D p| + V.toReal ≤ C * v := by
    have hh : ENNReal.ofReal |rightCurvature D p| ≤ ⨆ q ∈ closure I, ENNReal.ofReal |rightCurvature D q| :=
      (le_iSup (fun _ : p ∈ closure I => ENNReal.ofReal |rightCurvature D p|) hp).trans
        (le_iSup (fun q => ⨆ _ : q ∈ closure I, ENNReal.ofReal |rightCurvature D q|) p)
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((add_le_add_left hh V).trans hV)
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hFin.ne,
      ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_ofReal hCv] at hle
    exact hle
  have hVonly : V.toReal ≤ C * v := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRaw
    rwa [ENNReal.toReal_ofReal hCv] at h
  have hDiam (p : Level) (hp : p ∈ closure I) (q : Level) (hq : q ∈ closure I) :
      |(p : ℝ) - (q : ℝ)| ≤ C * v := by
    have hF := mul_le_mul_of_nonneg_right hFar hv.le
    exact abs_le.mpr ⟨by linarith only [(hOnCl q hq).1, p.property.1, hF],
      by linarith only [(hOnCl p hp).1, q.property.1, hF]⟩
  refine ⟨⟨⟨hCDF, hI, Set.OrdConnected.measurableSet ⟨hI⟩, hc.curve.continuousOn,
        hFin, hVle, fun x _ y _ hxy => ⟨hc.multiplier_inc x y hxy, hc.displacement_inc x y hxy⟩⟩,
      hMap, hCont, hAtom, hMass, hDiam⟩, ?_⟩
  refine ⟨hI, ?_, ?_, hFin, hVonly, ?_⟩
  · exact (hc.multiplier.comp_continuous continuous_subtype_val (fun p => p.property)).continuousOn
  · unfold cutHullWidth
    split_ifs with he
    · exact mul_nonneg hC hv.le
    · have hne := Set.nonempty_iff_ne_empty.mpr he
      have hsup : sSup ((fun p : Level => (p : ℝ)) '' I) ≤ K.far * v :=
        csSup_le hne (by rintro _ ⟨p, hp, rfl⟩; exact (hOn p hp).1)
      have hinf : 0 ≤ sInf ((fun p : Level => (p : ℝ)) '' I) :=
        le_csInf hne (by rintro _ ⟨p, _, rfl⟩; exact p.property.1)
      exact (sub_le_self _ hinf).trans (hsup.trans (mul_le_mul_of_nonneg_right hFar hv.le))
  · intro x _ y _ hxy
    exact ⟨(hc.curve.comp continuous_projIcc).intervalIntegrable _ _, hc.multiplier_inc x y hxy⟩

theorem actualNearGeometry (hCurv : ActualCurvatureV2Statement) {β : ℝ}
    (hβ : 1 < β) (K : Constants β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Trial) (_hB : D.β = β), 2 ≤ D.N →
      VarianceClockGeometry D → VarianceClockMassTransport D →
      (∀ q : Level, freeMeasure D {q} = 0) → ∀ i,
      ScalarNearBandOn D i K.far C ∧
      HeightBandGeometryOn D (scalarNearBand D i K.far) (bandValue D.s i) C := by
  obtain ⟨C,hC,getVariance⟩ := (hCurv.2.2.2.2 β hβ).2 K.far K.positive.2.2.1.le
  refine ⟨C+K.far,add_pos hC K.positive.2.2.1,?_⟩
  intro D hB hN clock mass hAtom i
  let K' : Constants D.β := hB.symm ▸ K
  have hF : K'.far = K.far := by unfold K'; cases hB; rfl
  obtain ⟨e,he⟩ := clock.2.2.2.1
  have hEq : (fun q => e q) = varianceMap D := funext he
  have hCont : Continuous (varianceMap D) := hEq ▸ e.continuous
  have hOnto : Function.Surjective (varianceMap D) := hEq ▸ e.surjective
  have hM := clock.2.2.2.2.1
  have hCDFEq (q : Level) : scalarFullCDF D (varianceMap D q) = cdf D q := (mass.1 q).1
  have hCDF : Continuous (scalarFullCDF D) := mass.2.2.2.2.1
  have hSpeed := nativeFarSpeed D hN
  have hCal := farScalarCalculus_of_actual D (hB.symm ▸ hβ) hSpeed hCDF hCurv
  have hv (v : ℝ) (hv : 0 ≤ v) (J : Set Level) (hJ : OrdConnected J)
      (hp : ∀ p ∈ J, (p:ℝ) ≤ K'.far*v ∧ scalarFullCDF D p ≤ 2*v)
      (ht : 1 ∈ J → ContinuousOn (Paper.parisiCDF (imageProfile D)) (Icc (0:ℝ) 1)) :
      (⨆ p ∈ J, ENNReal.ofReal |rightCurvature D p|) +
        eVariationOn (rightCurvature D) J ≤ ENNReal.ofReal ((C+K.far)*v) := by
    simp only [hF] at hp
    have h := getVariance (scalarSpeed D) (hB ▸ hSpeed) (imageProfile D) v hv J hJ hp ht
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right K.positive.2.2.1.le) hv))
  have hFC : K'.far ≤ C+K.far := by rw [hF]; exact le_add_of_nonneg_left hC.le
  have h := actualNearGeometry_of_scalar D K' i (C+K.far) hCal hM hCont hOnto hCDF
    hCDFEq (bandMass D i) hAtom hFC hv
  simpa only [hF] using h

end
end SKSharp
