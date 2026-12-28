module
public import SX.Short.Statements.OrderedBase
import UActualMoments
import UActualNearGeometry
import UReleaseCurvature
import UNearMaskReceipts
import EnergyThermalUpperGeometry
import all UFarActual
set_option maxHeartbeats 950000

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank SKSharp.BudgetScale
open scoped Classical Topology ENNReal
open private radius_rpow from UFarActual

private theorem ordered_real_univ_mono {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure ν] (h : μ ≤ ν) :
    μ.real univ ≤ ν.real univ :=
  ENNReal.toReal_mono (measure_ne_top ν univ) (h univ)

private theorem ordered_cdfBand_measurable (D : Trial) (i : ℕ) :
    MeasurableSet (cdfBand D i) := by
  let v := bandValue D.s i
  have hc : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone _).measurable.comp measurable_subtype_coe
  exact (MeasurableSet.const (v ≤ 1)).inter
    ((measurableSet_le measurable_const hc).inter
      ((measurableSet_lt hc measurable_const).union
        ((MeasurableSet.const (1 < 2*v)).inter
          (measurableSet_eq_fun hc measurable_const))))

private theorem ordered_physical_measurable : MeasurableSet (physicalInterior : Set Level) := by
  unfold physicalInterior
  exact (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_lt measurable_subtype_coe measurable_const)

private theorem ordered_phys_mem_Ioo {q : Level} (h : q ∈ physicalInterior) :
    q ∈ Ioo (0:Level) 1 := by
  constructor
  · exact Subtype.coe_lt_coe.mp (by simpa using h.1)
  · exact Subtype.coe_lt_coe.mp (by simpa using h.2)

private theorem ordered_imageMultiplier_nonneg (D : Trial) (hN : 2 ≤ D.N) (z : ℝ) :
    0 ≤ imageMultiplier D z := by
  have hd : 0 ≤ scalarSpeed D := by
    have h := SKSharp.Energy.thermalSpeed_half_le D hN
    have hb : 0 ≤ D.β^2/2 := by positivity
    linarith
  unfold imageMultiplier HexagonPaper.scalarVarianceK FRSB.curvatureMoment2
  exact mul_nonneg hd (integral_nonneg fun _ => sq_nonneg _)

private theorem ordered_rootForty_tendsto :
    Tendsto (fun n : ℕ => (root n)^40) atTop (𝓝 0) := by
  have h := root_tendsto.pow 40
  simpa using h

private theorem ordered_widthRatio_tendsto :
    Tendsto (fun n : ℕ => (root n)^40 * (radius n)^(-(3507/10000:ℝ)))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^(-(493/50000:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 493/50000)).comp
      tendsto_natCast_atTop_atTop
  apply hpow.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hnR : (0:ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hr : 0 < radius n := radius_pos hn
  symm
  unfold root
  change (radius n ^ (1/100:ℝ))^40 * (radius n)^(-(3507/10000:ℝ)) = _
  rw [← Real.rpow_natCast (radius n ^ (1/100:ℝ)) 40,
    ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
  rw [radius_rpow hn]
  congr 1
  norm_num

private theorem ordered_eta_dominates_band {s : SKSharp.ShortScope} {n : ℕ}
    (x : SKSharp.ShortCase s n) :
    x.η ≤ freeMeasure x.D ∧
    x.η ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) := by
  obtain ⟨_, _, _, hTrim, _, _, _, _⟩ := x.geometry
  have hEtaTrim : x.η ≤ trimmedMeasure (baseBand x.O x.D s.top x.A x.i)
      x.W (x.W/flankFactor x.A x.v) :=
    (Measure.restrict_le_self).trans hTrim
  have hEtaBase : x.η ≤ baseBand x.O x.D s.top x.A x.i :=
    hEtaTrim.trans Measure.restrict_le_self
  have hEtaCDF : x.η ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) :=
    hEtaBase.trans (baseBand_le x.O x.D s.top x.A x.i).2
  exact ⟨hEtaCDF.trans Measure.restrict_le_self, hEtaCDF⟩

private theorem ordered_keep_measurable {s : SKSharp.ShortScope} {n : ℕ}
    (x : SKSharp.ShortCase s n) : MeasurableSet (earlyLongKeep x.D x.i s.K.far s.C) := by
  have hNn : x.D.N = n := x.time.1
  have hN : 2 ≤ x.D.N := by rw [hNn]; exact x.size
  have hβ : x.D.β = s.β := x.time.2.1
  have hAtom : ∀ q : Level, freeMeasure x.D {q} = 0 := x.near.2.2.2.1
  have hClock : VarianceClockGeometry x.D := x.geometry.2.1
  have hMass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  obtain ⟨C,hC,geom⟩ := SKSharp.actualNearGeometry SKSharp.actualCurvature s.beta s.K
  obtain ⟨hNear,hGeo⟩ := geom x.D hβ hN hClock hMass hAtom x.i
  have hr : 0 < x.r := radius_pos x.D.positiveSize
  have hA : 0 < x.A := zero_lt_one.trans_le x.one
  have hρ : 0 < x.D.ρ := by
    have hHard : 0 < hardStart x.D.N := by
      unfold hardStart
      exact sq_pos_of_pos hr
    have hρeq : x.D.ρ = x.ρ := x.time.2.2.1
    have hh : hardStart x.D.N ≤ x.D.ρ := by
      rw [hNn, hρeq]
      exact x.hρ
    exact lt_of_lt_of_le hHard hh
  have hv : 0 < x.v := Geometry.bandValue_pos x.D x.i
  have hH : 0 < nativeNearHeight x.D := by
    unfold nativeNearHeight
    exact mul_pos hr (Real.rpow_pos_of_pos hA _)
  obtain ⟨hCurvSet,_⟩ := curvatureSelection_receipt hC hH hNear
  obtain ⟨parts,hUnion,hParts,_,_,_,_⟩ := actualHeightGeometry hH hρ hv hC hNear.1 hGeo
  have hSigSet : MeasurableSet (signedHeightTest x.D
      (scalarNearBand x.D x.i s.K.far) (nativeNearHeight x.D) x.D.ρ) := by
    rw [← hUnion]
    exact MeasurableSet.biUnion (List.finite_toSet _).countable
      (fun V hV => (hParts V hV).1)
  have hMap : Measurable (varianceMap x.D) := hClock.2.2.2.2.1.monotone.measurable
  have hDeleted : MeasurableSet (nativeNearDeleted x.D x.i s.K.far) :=
    (hMap (hCurvSet.union hSigSet)).inter ordered_physical_measurable
  have hHard : MeasurableSet (hardNear x.D x.i s.K.far) :=
    hardNear_measurable hClock x.i s.K.far
  have hNearKeep : MeasurableSet (earlyNearKeep x.D x.i s.K.far) :=
    (((hHard.inter ordered_physical_measurable).diff hDeleted).inter
      Measure.isClosed_support.measurableSet)
  exact hNearKeep.inter (measurableSet_le measurable_subtype_coe measurable_const)

public theorem ShortOrderedGeometry : SKSharp.ShortOrderedGeometryStatement := by
  unfold SKSharp.ShortOrderedGeometryStatement SKSharp.ShortOrderedAlong
  intro hNorm s
  obtain ⟨Wm,Km,Bm,C₃,C₄,hWm,hKm,_,_,_,hMom⟩ := SKSharp.trialCenterMoments s.beta
  obtain ⟨Cimg,hCimg,hImage⟩ := SKSharp.Energy.actualImageMultiplier_upper s.beta
  let a : ℝ := 3507/10000
  let k₀ : ℕ := max 100000 (max ⌈s.β⌉₊
    (max ⌈s.C⌉₊ (max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊)))
  have hKpos : 0 < Km := zero_lt_one.trans_le hKm
  have hCratio : 0 < Wm*s.Q := mul_pos (zero_lt_one.trans_le hWm)
    (zero_lt_one.trans_le s.q)
  have hRatio : ∀ᶠ n : ℕ in atTop,
      (Wm*s.Q)*((root n)^40*(radius n)^(-a)) < 1/(8*Km^2) := by
    have ht : Tendsto (fun n : ℕ => (Wm*s.Q)*
        ((root n)^40*(radius n)^(-a))) atTop (𝓝 0) := by
      simpa [a, mul_assoc] using ordered_widthRatio_tendsto.const_mul (Wm*s.Q)
    have htarget : 0 < 1/(8*Km^2) := by positivity
    exact (tendsto_order.1 ht).2 _ htarget
  have hImageSmall : ∀ᶠ n : ℕ in atTop,
      Cimg*s.Q*(root n)^40 < 1 := by
    have ht : Tendsto (fun n : ℕ => Cimg*s.Q*(root n)^40) atTop (𝓝 0) := by
      simpa [mul_assoc] using ordered_rootForty_tendsto.const_mul (Cimg*s.Q)
    exact (tendsto_order.1 ht).2 _ one_pos
  filter_upwards [eventually_ge_atTop k₀] with k hk0
  filter_upwards [hMom,hRatio,hImageSmall,eventually_ge_atTop 1] with n hmom hratio him hn
  intro d hkA
  let x := d.x
  let D := d.D
  have hNn : D.N = n := x.time.1
  have hN : 2 ≤ D.N := by rw [hNn]; exact x.size
  have hDβ : D.β = s.β := x.time.2.1
  have hMCout := hmom x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty
  have hMC : MomentComparison D Km (Wm*pressureWidth D) := hMCout.1
  have hRatioN := hratio
  have hrN : 0 < n := by omega
  have hradius : 0 < radius n := radius_pos hrN
  have hA : 1 ≤ x.A := x.one
  have hAupper : x.A ≤ (radius n)^(-(7/20:ℝ)) := by
    simpa [ShortCase.A, ShortCase.D, atProfile, x.time.1] using x.cap
  have hvLower : (radius n)^a ≤ x.v := by
    have hp := Real.rpow_le_rpow_of_nonpos
      (zero_lt_one.trans_le hA) hAupper
      (by norm_num : -(501/500:ℝ) ≤ 0)
    have heq : ((radius n)^(-(7/20:ℝ)))^(-(501/500:ℝ)) = (radius n)^a := by
      rw [← Real.rpow_mul hradius.le]
      congr 1
      norm_num [a]
    rw [← heq]
    exact hp.trans x.high
  have hDeltaSmall : Wm*pressureWidth D ≤ x.v/(8*Km^2) := by
    by_cases hpw : pressureWidth D < 0
    · have hv0 : 0 ≤ x.v := (Geometry.bandValue_pos D x.i).le
      have hW0 : 0 ≤ Wm := by linarith [hWm]
      have hDen : 0 < 8*Km^2 := by positivity
      have hRhs : 0 ≤ x.v/(8*Km^2) := div_nonneg hv0 hDen.le
      nlinarith
    · have hpw0 : 0 ≤ pressureWidth D := le_of_not_gt hpw
      have hP0 : 0 ≤ s.Q*(root n)^40 :=
        mul_nonneg (zero_le_one.trans s.q) (pow_nonneg (root_pos hrN).le 40)
      have hwidth : pressureWidth D ≤ s.Q*(root n)^40 := by
        have hmul : pressureWidth D ≤ s.Cw*pressureWidth D :=
          le_mul_of_one_le_left hpw0 s.cw
        exact hmul.trans (by simpa [ShortCase.D] using x.delta)
      have hRpos : 0 < (radius n)^a := Real.rpow_pos_of_pos hradius _
      have hRatio' : (Wm*s.Q)*(root n)^40 < (1/(8*Km^2))*(radius n)^a := by
        have hdiv : ((Wm*s.Q)*(root n)^40)/(radius n)^a < 1/(8*Km^2) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hradius.le]
          simpa [mul_assoc, mul_left_comm, mul_comm] using hratio
        exact (div_lt_iff₀ hRpos).1 hdiv
      have hTop : Wm*(s.Q*(root n)^40) ≤ x.v/(8*Km^2) := by
        have hcomp : (1/(8*Km^2))*(radius n)^a ≤
            (1/(8*Km^2))*x.v :=
          mul_le_mul_of_nonneg_left hvLower (by positivity)
        have hEq : (1/(8*Km^2))*x.v = x.v/(8*Km^2) := by ring
        calc
          Wm*(s.Q*(root n)^40) = (Wm*s.Q)*(root n)^40 := by ring
          _ ≤ (1/(8*Km^2))*(radius n)^a := hRatio'.le
          _ ≤ x.v/(8*Km^2) := hcomp.trans_eq hEq
      exact (mul_le_mul_of_nonneg_left hwidth (by linarith [hWm])).trans hTop
  have hetaDom := ordered_eta_dominates_band x
  have hEtaFree : x.η ≤ freeMeasure D := by simpa [ShortCase.D] using hetaDom.1
  have hEtaCDF : x.η ≤ (freeMeasure D).restrict (cdfBand D x.i) := by
    simpa [ShortCase.D] using hetaDom.2
  have hKeepMeas := ordered_keep_measurable x
  have hKeepAE : ∀ᵐ q ∂x.η, q ∈ earlyLongKeep D x.i s.K.far s.C :=
    ae_restrict_mem hKeepMeas
  have hBandAE : ∀ᵐ q ∂x.η, q ∈ cdfBand D x.i :=
    ae_mono hEtaCDF (ae_restrict_mem (ordered_cdfBand_measurable D x.i))
  let χ := d.χ
  have hχπ : χ ≤ d.π := d.pair.history.dominated
  have : IsFiniteMeasure d.π := d.pair.actual.finite
  have : IsFiniteMeasure x.η := x.finiteBand
  have : IsFiniteMeasure χ := isFiniteMeasure_of_le d.π hχπ
  have : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  have hEtaMass : x.η.real univ ≤ 2*x.v := by
    have h := ordered_real_univ_mono hEtaCDF
    exact h.trans x.near.2.2.2.2.1
  have hChiMass : χ.real univ ≤ 2*x.v := by
    have hMap : (d.π.map Prod.snd).real univ = d.π.real univ := by
      simp [Measure.real, Measure.map_apply measurable_snd MeasurableSet.univ]
    calc
      χ.real univ ≤ d.π.real univ := ordered_real_univ_mono hχπ
      _ = (d.π.map Prod.snd).real univ := hMap.symm
      _ ≤ x.η.real univ := ordered_real_univ_mono d.pair.actual.earlier
      _ ≤ 2*x.v := hEtaMass
  have hChiFinite : IsFiniteMeasure χ := isFiniteMeasure_of_le d.π hχπ
  have hrankNonneg : 0 ≤ 2*upperRankShift x.r x.A x.d :=
    mul_nonneg (by norm_num) (upperRankShift_pos (radius_pos D.positiveSize)
      (zero_lt_one.trans_le x.one) x.d).le
  have hRankDom : χ.map (rankMark x.η 0 ∘ pairRank x.η) ≤ x.η :=
    (d.pair.history.rank_shift (s:=0) ⟨le_rfl,hrankNonneg⟩).2
  have hLatest : (rankMark x.η 0 ∘ pairRank x.η) =ᵐ[χ] Prod.fst := by
    filter_upwards [d.pair.history.latest] with z hz
    exact hz
  have hLatestMap : χ.map Prod.fst = χ.map (rankMark x.η 0 ∘ pairRank x.η) := by
    rw [Measure.map_congr hLatest]
  have hDom : ∀ b : Bool, χ.map (shortOrderedEnd b) ≤ x.η := by
    intro b
    cases b
    · change χ.map Prod.snd ≤ x.η
      exact
        (Measure.map_mono hχπ measurable_snd).trans d.pair.actual.earlier
    · change χ.map Prod.fst ≤ x.η
      exact hLatestMap.trans_le hRankDom
  have hCDFctrl := hMC.2.2
  let Δ := Wm*pressureWidth D
  have hKreal : (k:ℝ) ≥ 8*Km^2 := by
    have hNat : ⌈(8*Km^2)⌉₊ ≤ k := by
      calc
        ⌈(8*Km^2)⌉₊ ≤ max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊ := le_max_right _ _
        _ ≤ max ⌈s.C⌉₊ (max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊) := le_max_right _ _
        _ ≤ max ⌈s.β⌉₊ (max ⌈s.C⌉₊ (max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊)) := le_max_right _ _
        _ ≤ k₀ := le_max_right _ _
        _ ≤ k := hk0
    have hCeil : 8*Km^2 ≤ ((⌈(8*Km^2)⌉₊:ℕ):ℝ) := Nat.le_ceil _
    exact hCeil.trans (by exact_mod_cast hNat)
  have hFarReal : s.K.far+2 ≤ (k:ℝ) := by
    have hNat : ⌈(s.K.far+2)⌉₊ ≤ k := by
      calc
        ⌈(s.K.far+2)⌉₊ ≤ max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊ := le_max_left _ _
        _ ≤ max ⌈s.C⌉₊ (max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊) := le_max_right _ _
        _ ≤ max ⌈s.β⌉₊ (max ⌈s.C⌉₊ (max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊)) := le_max_right _ _
        _ ≤ k₀ := le_max_right _ _
        _ ≤ k := hk0
    exact (Nat.le_ceil _).trans (by exact_mod_cast hNat)
  have hBetaReal : s.β ≤ (k:ℝ) := by
    have hNat : ⌈s.β⌉₊ ≤ k := by
      calc
        ⌈s.β⌉₊ ≤ max ⌈s.β⌉₊ (max ⌈s.C⌉₊ (max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊)) := le_max_left _ _
        _ ≤ k₀ := le_max_right _ _
        _ ≤ k := hk0
    exact (Nat.le_ceil _).trans (by exact_mod_cast hNat)
  have hCReal : s.C ≤ (k:ℝ) := by
    have hNat : ⌈s.C⌉₊ ≤ k := by
      calc
        ⌈s.C⌉₊ ≤ max ⌈s.C⌉₊ (max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊) := le_max_left _ _
        _ ≤ max ⌈s.β⌉₊ (max ⌈s.C⌉₊ (max ⌈(s.K.far+2)⌉₊ ⌈(8*Km^2)⌉₊)) := le_max_right _ _
        _ ≤ k₀ := le_max_right _ _
        _ ≤ k := hk0
    exact (Nat.le_ceil _).trans (by exact_mod_cast hNat)
  have hLarge : 100000 ≤ k := by
    exact (le_max_left _ _).trans hk0
  refine ⟨hLarge,hkA,⟨hBetaReal,⟨?_,hCReal⟩⟩,hMC.1,hChiFinite,hEtaFree,hChiMass,hDom,?_,?_⟩
  · linarith
  · filter_upwards [hKeepAE,hBandAE] with q hKeep hBand
    change q ∈ earlyNearKeep D x.i s.K.far ∧ (q:ℝ) ≤ 3*s.C*x.v at hKeep
    have hRet : q ∈ nativeNearRetained D x.i s.K.far := hKeep.1.1
    have hSupport : q ∈ freeSupport D := hKeep.1.2
    have hUpper : (q:ℝ) ≤ 3*s.C*x.v := hKeep.2
    change q ∈ (hardNear D x.i s.K.far ∩ physicalInterior) \
      nativeNearDeleted D x.i s.K.far at hRet
    have hHard : q ∈ hardNear D x.i s.K.far := hRet.1.1
    have hPhys : q ∈ physicalInterior := hRet.1.2
    have hVar : (varianceMap D q:ℝ) ≤ s.K.far*x.v := by
      change q ∈ cdfBand D x.i ∩ {q | (varianceMap D q:ℝ) ≤ s.K.far*bandValue D.s x.i} at hHard
      exact hHard.2
    have hCdfUpper : cdf D q ≤ 2*x.v := by
      have hb := hBand
      change x.v ≤ 1 ∧ x.v ≤ cdf D q ∧
        (cdf D q < 2*x.v ∨ (1 < 2*x.v ∧ cdf D q = 1)) at hb
      rcases hb.2.2 with h | h
      · exact h.le
      · linarith [h.1,h.2]
    have hPin : q ∈ pinCarrier D x.v := by
      change q ∈ freeSupport D ∩ (physicalInterior ∩ {q | x.v ≤ cdf D q})
      exact ⟨hSupport,⟨hPhys,hBand.2.1⟩⟩
    have hΔsmall' : Δ ≤ x.v/(8*Km^2) := by simpa [Δ] using hDeltaSmall
    have hKge : 1 ≤ Km := hKm
    have hK0 : 0 < Km := zero_lt_one.trans_le hKge
    have hv0 : 0 < x.v := Geometry.bandValue_pos D x.i
    have hDprod : Δ*(8*Km^2) ≤ x.v :=
      (le_div_iff₀ (by positivity : 0 < 8*Km^2)).mp hΔsmall'
    have hK8 : 8*Km^2*Δ ≤ x.v := by linarith [mul_comm Δ (8*Km^2)]
    have hKD : 8*Km*Δ ≤ x.v := by
      by_cases hΔ : 0 ≤ Δ
      · have h1 : Km*Δ ≤ Km^2*Δ :=
          mul_le_mul_of_nonneg_right (by nlinarith) hΔ
        nlinarith
      · nlinarith
    have hbase : x.v ≤ Km*(q:ℝ) + Km*Δ := by
      have h := hBand.2.1.trans (hCDFctrl q).1
      linarith [mul_add Km (q:ℝ) Δ]
    have hqprod : x.v ≤ 2*Km*(q:ℝ) := by nlinarith
    let qhalf : Level := SKSharp.Path.level ((q:ℝ)/2)
    have hqhalfVal : (qhalf:ℝ) = (q:ℝ)/2 := by
      dsimp [qhalf,SKSharp.Path.level]
      have hmem : (q:ℝ)/2 ∈ Icc (0:ℝ) 1 :=
        ⟨div_nonneg q.property.1 (by norm_num),by linarith [q.property.2]⟩
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one hmem)
    have hhalfCmp : (q:ℝ)/2 ≤ Km*cdf D ((q:ℝ)/2) + Km*Δ := by
      have h := (hCDFctrl qhalf).2
      rw [hqhalfVal] at h
      linarith [mul_add Km (cdf D ((q:ℝ)/2)) Δ]
    have hCDFhalfProd : x.v ≤ cdf D ((q:ℝ)/2)*(8*Km^2) := by
      have hm := mul_le_mul_of_nonneg_left hhalfCmp hK0.le
      nlinarith
    have hCDFhalf : x.v/(8*Km^2) ≤ cdf D ((q:ℝ)/2) :=
      (div_le_iff₀ (by positivity : 0 < 8*Km^2)).2 hCDFhalfProd
    have hk8 : x.v/(k:ℝ) ≤ x.v/(8*Km^2) :=
      div_le_div_of_nonneg_left hv0.le (by positivity) hKreal
    have huq : x.v/(k:ℝ) ≤ (q:ℝ) := by
      have h2 : x.v/(8*Km^2) ≤ (q:ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [q.property.1]
      exact hk8.trans h2
    have hucdf : x.v/(k:ℝ) ≤ cdf D ((q:ℝ)/2) := hk8.trans hCDFhalf
    have hMassCut : cdf D q+(varianceMap D q:ℝ) ≤ (k:ℝ)*x.v := by
      have hsum : cdf D q+(varianceMap D q:ℝ) ≤ (s.K.far+2)*x.v := by
        nlinarith [hCdfUpper,hVar, (Geometry.bandValue_pos D x.i).le]
      exact hsum.trans (mul_le_mul_of_nonneg_right hFarReal (Geometry.bandValue_pos D x.i).le)
    have hCurvNot : varianceMap D q ∉ curvatureSelection D
        (scalarNearBand D x.i s.K.far) (nativeNearHeight D) := by
      intro hc
      have hNotDel : q ∉ nativeNearDeleted D x.i s.K.far := hRet.2
      apply hNotDel
      exact ⟨Or.inl hc,hPhys⟩
    have hHpos : 0 < nativeNearHeight D :=
      mul_pos (radius_pos D.positiveSize)
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le x.one) _)
    have hNearCurv := curvatureSelection_receipt (H := nativeNearHeight D)
      s.cv hHpos x.near
    have hCurv := hNearCurv.2 (varianceMap D q)
      ⟨⟨q,hHard,rfl⟩,hCurvNot⟩
    have hB₀ : 0 ≤ x.b₀ := by
      dsimp [ShortCase.b₀]
      exact mul_nonneg (radius_pos D.positiveSize).le
        (Real.rpow_nonneg (zero_le_one.trans x.one) _)
    have hCurvFinal : |rightCurvature D (varianceMap D q)| ≤ 3*x.b₀ := by
      have heq : nativeNearHeight D = x.b₀ := rfl
      rw [heq] at hCurv
      linarith
    have hImageUpper : imageMultiplier D (varianceMap D q:ℝ) ≤ 2 := by
      have hz : ((varianceMap D q:Level):ℝ) ∈ Icc (0:ℝ) 1 := (varianceMap D q).property
      have hu := hImage n x.size x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty
        _ hz
      have hpow : pressureWidth D ≤ s.Q*(root n)^40 := by
        by_cases hpw : pressureWidth D < 0
        · exact hpw.le.trans (mul_nonneg (zero_le_one.trans s.q) (pow_nonneg (root_pos hrN).le 40))
        · have hmul : pressureWidth D ≤ s.Cw*pressureWidth D :=
            le_mul_of_one_le_left (le_of_not_gt hpw) s.cw
          exact hmul.trans (by simpa [ShortCase.D] using x.delta)
      have hmul : Cimg*pressureWidth D ≤ Cimg*(s.Q*(root n)^40) :=
        mul_le_mul_of_nonneg_left hpow hCimg.le
      have hsi : Cimg*(s.Q*(root n)^40) < 1 := by rw [← mul_assoc]; exact him
      change imageMultiplier D ((varianceMap D q:Level):ℝ) ≤ 1+Cimg*pressureWidth D at hu
      linarith
    have hImageLower : 0 ≤ imageMultiplier D (varianceMap D q:ℝ) :=
      ordered_imageMultiplier_nonneg D hN _
    refine ⟨⟨ordered_phys_mem_Ioo hPhys,hSupport⟩,hPin,huq,hucdf,hMassCut,
      hCurvFinal,?_⟩
    exact abs_le.mpr ⟨by linarith [hImageLower],hImageUpper⟩
  · intro q
    have hstrip := d.pair.actual.strip q
    have hm := hχπ {z | z.2 ≤ q ∧ q ≤ z.1}
    exact (ENNReal.toReal_mono (measure_ne_top d.π _) hm).trans hstrip

end SKSharp.Short.Proofs
