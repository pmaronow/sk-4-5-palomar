module
public import SX.Short.Statements.TwigShift

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper SKSharp.UpperFlank SKSharp.Twig ProbabilityTheory
open scoped Classical InnerProductSpace

private theorem rankWidth_le_upperShift' {r A : ℝ} (hr : 0 < r) (hA : 16 ≤ A) (i : ℕ) :
    SKSharp.rankWidth r A ≤ upperShift r A i := by
  have hA₁ : (1:ℝ) ≤ A := by linarith
  unfold SKSharp.rankWidth upperShift
  refine (mul_le_mul_of_nonneg_left ?_ hr.le).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  exact (Real.rpow_le_rpow_of_exponent_le hA₁ (by unfold upperShiftExponent; norm_num)).trans_eq
    (Real.rpow_natCast A _)

private theorem upperSlope_le_pow {A v : ℝ} (hA : 1 ≤ A) (hv1 : v ≤ 1) :
    upperSlope A v ≤ A^(52/100:ℝ) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hs : Real.sqrt (A*v) ≤ A^(1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_right hA0.le hv1)
  unfold upperSlope
  calc A^(1/50:ℝ) * Real.sqrt (A*v) ≤ A^(1/50:ℝ) * A^(1/2:ℝ) :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hA0.le _)
    _ = A^(52/100:ℝ) := by rw [← Real.rpow_add hA0]; norm_num

private theorem free_real_Ioc {D : Trial} (hfl : D.s ∈ Icc (0:ℝ) 1) {p q : Level} (hpq : p ≤ q) :
    (freeMeasure D).real (Ioc p q) = cdf D q - cdf D p :=
  QuantitativeFollowup.nativeStreaming_free_real_Ioc D.profile.val D.s hfl D.profile.property p q hpq

private theorem cdf_le_of_le {D : Trial} (hfl : D.s ∈ Icc (0:ℝ) 1) {p q : Level} (hpq : p ≤ q) :
    cdf D p ≤ cdf D q := by
  have h := free_real_Ioc hfl hpq
  have h0 : 0 ≤ (freeMeasure D).real (Ioc p q) := measureReal_nonneg
  linarith

private theorem free_atomless' {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (q : Level) : freeMeasure D {q} = 0 := by
  obtain ⟨_, _, _, ⟨e, he⟩, strict, _⟩ := clock
  have hm : Measurable (varianceMap D) := by
    have h : (varianceMap D) = e := (funext he).symm
    rw [h]
    exact e.continuous.measurable
  have ha := mass.2.2.2.2.2.1 (varianceMap D q)
  rw [imageFreeMeasure, Measure.map_apply hm (measurableSet_singleton _)] at ha
  have hs : varianceMap D ⁻¹' {varianceMap D q} = {q} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, strict.injective.eq_iff]
  rwa [hs] at ha

private theorem flat_null {D : Trial} (hfl : D.s ∈ Icc (0:ℝ) 1)
    (hcont : Continuous (fun q : Level => cdf D q)) (hatom : ∀ q : Level, freeMeasure D {q} = 0)
    (c : ℝ) : freeMeasure D {q : Level | cdf D q = c} = 0 := by
  have : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  set N : Set Level := {q : Level | cdf D q = c} with hN
  rcases N.eq_empty_or_nonempty with hE | hne
  · rw [hE, measure_empty]
  have hcl : IsClosed N := isClosed_eq hcont continuous_const
  obtain ⟨a, haN, hamin⟩ := hcl.isCompact.exists_isMinOn hne continuousOn_id
  obtain ⟨b, hbN, hbmax⟩ := hcl.isCompact.exists_isMaxOn hne continuousOn_id
  have ha : cdf D a = c := haN
  have hb : cdf D b = c := hbN
  have hab : a ≤ b := isMinOn_iff.mp hamin b hbN
  have hsub : N ⊆ Icc a b := fun q hq => ⟨isMinOn_iff.mp hamin q hq, isMaxOn_iff.mp hbmax q hq⟩
  have hae : Ioc a b =ᵐ[freeMeasure D] Icc a b := Ioc_ae_eq_Icc' (hatom a)
  have hI : (freeMeasure D).real (Icc a b) = 0 := by
    rw [← measureReal_congr hae, free_real_Ioc hfl hab, ha, hb, sub_self]
  have hfin : freeMeasure D (Icc a b) = 0 := by
    have h0 : (freeMeasure D (Icc a b)).toReal = 0 := hI
    rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with h | h
    · exact h
    · exact absurd h (measure_ne_top _ _)
  exact measure_mono_null hsub hfin

private theorem slope_free_le {D : Trial} (hfl : D.s ∈ Icc (0:ℝ) 1) (hClock : VarianceClockGeometry D)
    (hcont : Continuous (fun q : Level => cdf D q)) (hatom : ∀ q : Level, freeMeasure D {q} = 0)
    {i : ℕ} {K H : ℝ} {p p' : Level} (hpp : p ≤ p')
    (hlo : bandValue D.s i ≤ cdf D p) (hhi : cdf D p' ≤ 2 * bandValue D.s i)
    (hv1 : bandValue D.s i ≤ 1)
    (hco : ∀ a b : ℝ, (varianceMap D p : ℝ) ∈ Icc a b →
      (((freeMeasure D).restrict (cdfBand D i)).map (BandIntervalAxis.coordinate D .scalar)).real
        (Icc a b) ≤ K * (b - a + H)) :
    (freeMeasure D).real (Ioc p p') ≤ K * ((varianceMap D p' : ℝ) - (varianceMap D p : ℝ) + H) := by
  have : IsFiniteMeasure (freeMeasure D) := freeMeasure_finite_reserve D
  have hmono : Monotone (fun q : Level => (varianceMap D q : ℝ)) := fun x y hxy =>
    Subtype.coe_le_coe.mpr (hClock.2.2.2.2.1.monotone hxy)
  have hθ : Measurable (BandIntervalAxis.coordinate D .scalar) :=
    (continuous_subtype_val.comp (varianceMap_continuous hClock)).measurable
  have hN := flat_null hfl hcont hatom (2 * bandValue D.s i)
  have hsub : Ioc p p' ⊆ (Ioc p p' ∩ cdfBand D i) ∪
      {q : Level | cdf D q = 2 * bandValue D.s i} := by
    intro q hq
    by_cases hc : q ∈ cdfBand D i
    · exact Or.inl ⟨hq, hc⟩
    · right
      have h1 : cdf D p ≤ cdf D q := cdf_le_of_le hfl hq.1.le
      have h2 : cdf D q ≤ cdf D p' := cdf_le_of_le hfl hq.2
      have hge : 2 * bandValue D.s i ≤ cdf D q := by
        by_contra hlt
        have hlt' : cdf D q < 2 * bandValue D.s i := not_le.mp hlt
        apply hc
        show bandValue D.s i ≤ 1 ∧ bandValue D.s i ≤ cdf D q ∧
          (cdf D q < 2 * bandValue D.s i ∨ (1 < 2 * bandValue D.s i ∧ cdf D q = 1))
        exact ⟨hv1, by linarith [hlo], Or.inl hlt'⟩
      exact le_antisymm (h2.trans hhi) hge
  have hle1 : freeMeasure D (Ioc p p') ≤ ((freeMeasure D).restrict (cdfBand D i)) (Ioc p p') := by
    calc freeMeasure D (Ioc p p')
        ≤ freeMeasure D ((Ioc p p' ∩ cdfBand D i) ∪ {q : Level | cdf D q = 2 * bandValue D.s i}) :=
          measure_mono hsub
      _ ≤ freeMeasure D (Ioc p p' ∩ cdfBand D i) +
            freeMeasure D {q : Level | cdf D q = 2 * bandValue D.s i} := measure_union_le _ _
      _ = ((freeMeasure D).restrict (cdfBand D i)) (Ioc p p') := by
          rw [hN, add_zero, Measure.restrict_apply measurableSet_Ioc]
  have hle2 : ((freeMeasure D).restrict (cdfBand D i)) (Ioc p p') ≤
      ((freeMeasure D).restrict (cdfBand D i)) (Icc p p') :=
    measure_mono Ioc_subset_Icc_self
  have hle3 : ((freeMeasure D).restrict (cdfBand D i)) (Icc p p') ≤
      (((freeMeasure D).restrict (cdfBand D i)).map (BandIntervalAxis.coordinate D .scalar))
        (Icc (varianceMap D p : ℝ) (varianceMap D p' : ℝ)) := by
    rw [Measure.map_apply hθ measurableSet_Icc]
    apply measure_mono
    intro q hq
    simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨hmono hq.1, hmono hq.2⟩
  have hreal : (freeMeasure D).real (Ioc p p') ≤
      ((((freeMeasure D).restrict (cdfBand D i)).map (BandIntervalAxis.coordinate D .scalar)).real
        (Icc (varianceMap D p : ℝ) (varianceMap D p' : ℝ))) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (hle1.trans (hle2.trans hle3))
  have hcoarse := hco (varianceMap D p : ℝ) (varianceMap D p' : ℝ) ⟨le_rfl, hmono hpp⟩
  exact hreal.trans hcoarse

private theorem rankHistoryMark_meas {T : Type} [MeasurableSpace T] {ζ : Measure Level}
    [IsFiniteMeasure ζ] {x : T → ℝ} {q : T → Level} (hx : Measurable x) (hq : Measurable q)
    (u : Option ℝ) : Measurable (rankHistoryMark ζ x q u) := by
  cases u with
  | none => exact hq
  | some w => exact (rankMark_measurable ζ w).comp hx

public theorem TwigReady : SKSharp.Twig.ReadyStatement := by
  intro f b Z _ a s
  unfold SKSharp.Twig.Ready
  have := s.finiteζ
  have := s.finiteχ
  obtain ⟨hA16, hClock, hMass, -, -, hfreeLe, hcl, hgeo⟩ := b.geometry
  have : IsFiniteMeasure (freeMeasure b.D) := freeMeasure_finite_reserve b.D
  have hfree_le : s.ζ ≤ freeMeasure b.D := s.dom.trans (hfreeLe.trans Measure.restrict_le_self)
  have hr : 0 < b.r := SKSharp.radius_pos b.D.positiveSize
  have hA0 : 0 < b.A := by linarith [hA16]
  have hA1 : 1 ≤ b.A := by linarith [hA16]
  have hv0 : 0 < bandValue b.D.s b.h :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _) b.floor
  have hv1 : bandValue b.D.s b.h ≤ 1 := b.cap
  have hh0 : 0 < s.h := upperShift_pos hr hA0 s.m
  have hF0 : 0 < b.F := by
    show 0 < fineDensity b.A b.v
    unfold fineDensity
    exact mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hA0 _)) (Real.sqrt_pos.mpr hv0)
  have hpos : ∀ i, 0 < upperRankShift b.r b.A i := fun i => upperRankShift_pos hr hA0 i
  have hfl : b.D.s ∈ Icc (0:ℝ) 1 :=
    ⟨b.D.floorRange.1.le, b.D.floorRange.2.trans (by norm_num)⟩

  have hx : Measurable s.x := s.mx
  have hχx : s.χ.map s.x ≤ scheduledRankLaw s.ζ b.r b.A b.d s.j := s.xdom
  have hχvol : s.χ.map s.x ≤ volume := hχx.trans Measure.restrict_le_self
  have hwin : ∀ᵐ z ∂s.χ, s.x z ∈ scheduledRanks s.ζ b.r b.A b.d s.j :=
    ae_of_ae_map hx.aemeasurable
      ((ae_restrict_mem (scheduledRanks_measurable (ζ := s.ζ) b.r b.A b.d s.j)).filter_mono
        (ae_mono hχx))
  have hwinU : ∀ᵐ z ∂s.χ, ∀ u ∈ Icc (0:ℝ) (2 * upperRankShift b.r b.A s.m),
      s.x z + u ∈ Ioo (0:ℝ) (s.ζ.real univ) := by
    filter_upwards [hwin] with z hz
    intro u hu
    exact (goodRanks_shift hz).1 u
      ⟨hu.1, hu.2.trans (by linarith [upperRankShift_mono hr.le hA0.le s.hm])⟩
  have hact : ∀ i, rankHistoryActive s.ζ s.x s.χ (s.u i) := by
    intro i
    cases hui : s.u i with
    | none => exact trivial
    | some w =>
      have hw := s.hu i w hui
      exact hwinU.mono fun z hz => hz w ⟨hw.1, hw.2.trans (by linarith [hpos s.m])⟩
  have hqζ : s.χ.map s.q ≤ s.ζ := s.qdom
  have hτmarg : ∀ i, s.χ.map (fun z => s.τ z i) ≤ s.ζ :=
    fun i => rankHistory_marginal hx hχvol hqζ (hact i)
  have hτmeas : ∀ i, Measurable (fun z => s.τ z i) :=
    fun i => rankHistoryMark_meas s.mx s.mq (s.u i)
  have hpact : ∀ᵐ z ∂s.χ, s.x z + upperRankShift b.r b.A s.m ∈ Ioo (0:ℝ) (s.ζ.real univ) :=
    hwinU.mono fun z hz => hz (upperRankShift b.r b.A s.m) ⟨(hpos s.m).le, by linarith [hpos s.m]⟩
  have hpact' : ∀ᵐ z ∂s.χ, s.x z + 2 * upperRankShift b.r b.A s.m ∈ Ioo (0:ℝ) (s.ζ.real univ) :=
    hwinU.mono fun z hz => hz (2 * upperRankShift b.r b.A s.m) ⟨by linarith [hpos s.m], le_rfl⟩
  have hp_marg : s.χ.map s.p ≤ s.ζ := rankMark_list_marginal hx hχvol hpact
  have hp'_marg : s.χ.map s.p' ≤ s.ζ := rankMark_list_marginal hx hχvol hpact'
  have hpmeas : Measurable s.p := (rankMark_measurable s.ζ _).comp hx
  have hp'meas : Measurable s.p' := (rankMark_measurable s.ζ _).comp hx

  have hgap_ae : ∀ᵐ z ∂s.χ, s.h ≤ s.δ z := by
    have hG := ((hgeo s.j s.hj).2 s.m s.hm).2 s.ζ s.dom
    have hG' := ae_of_ae_map hx.aemeasurable (hG.filter_mono (ae_mono hχx))
    filter_upwards [hG'] with z hz
    have hz0 := hz 0 ⟨le_rfl, div_nonneg (hpos s.m).le (by norm_num)⟩
    exact hz0.2.1

  have hζae : ∀ᵐ q ∂s.ζ, q ∈ closedBand b.D f.top b.A b.v ∧
      BandIntervalAxis.coordinate b.D .scalar q ∉ coarseDiscard b.U :=
    hcl.filter_mono (ae_mono s.dom)
  have hp_cb : ∀ᵐ z ∂s.χ, s.p z ∈ closedBand b.D f.top b.A b.v ∧
      BandIntervalAxis.coordinate b.D .scalar (s.p z) ∉ coarseDiscard b.U :=
    ae_of_ae_map hpmeas.aemeasurable (hζae.filter_mono (ae_mono hp_marg))
  have hp'_cb : ∀ᵐ z ∂s.χ, s.p' z ∈ closedBand b.D f.top b.A b.v ∧
      BandIntervalAxis.coordinate b.D .scalar (s.p' z) ∉ coarseDiscard b.U :=
    ae_of_ae_map hp'meas.aemeasurable (hζae.filter_mono (ae_mono hp'_marg))
  have hτ_cb : ∀ᵐ z ∂s.χ, s.τ z s.last ∈ closedBand b.D f.top b.A b.v :=
    (ae_of_ae_map (hτmeas s.last).aemeasurable
      (hζae.filter_mono (ae_mono (hτmarg s.last)))).mono fun z hz => hz.1
  have hspan : ∀ᵐ z ∂s.χ, ∀ i, s.h ≤ b.F * ((s.p z : ℝ) - s.τ z i) :=
    s.span.mono fun z hz i => (hz.2 i).1

  have hvm : Measurable (fun q : Level => (varianceMap b.D q : ℝ)) :=
    (continuous_subtype_val.comp (varianceMap_continuous hClock)).measurable
  have hδmeas : Measurable s.δ := by
    have h1 : Measurable (fun z => (varianceMap b.D
        (rankMark s.ζ (2 * upperRankShift b.r b.A s.m) (s.x z)) : ℝ)) :=
      hvm.comp ((rankMark_measurable s.ζ _).comp hx)
    have h2 : Measurable (fun z => (varianceMap b.D
        (rankMark s.ζ (upperRankShift b.r b.A s.m) (s.x z)) : ℝ)) :=
      hvm.comp ((rankMark_measurable s.ζ _).comp hx)
    exact h1.sub h2

  have hMle : s.ζ.real univ ≤ 1 := by
    have h1 : s.ζ.real univ ≤ (freeMeasure b.D).real univ :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.le_iff'.mp hfree_le) univ)
    linarith [freeMeasure_real_univ_reserve b.D, b.D.floorRange.1]
  have hχmass : s.χ.real univ ≤ 1 := by
    have hmap := (Measure.le_iff'.mp hχx) univ
    rw [Measure.map_apply hx MeasurableSet.univ, preimage_univ] at hmap
    have hsub : scheduledRanks s.ζ b.r b.A b.d s.j ⊆ Ioo (0:ℝ) (s.ζ.real univ) := by
      intro y hy
      have hy0 := (goodRanks_shift hy).1 0 ⟨le_rfl, by linarith [hpos b.d]⟩
      simpa using hy0
    have hvol : scheduledRankLaw s.ζ b.r b.A b.d s.j univ ≤ ENNReal.ofReal 1 := by
      rw [scheduledRankLaw, Measure.restrict_apply_univ]
      calc volume (scheduledRanks s.ζ b.r b.A b.d s.j)
          ≤ volume (Ioo (0:ℝ) (s.ζ.real univ)) := measure_mono hsub
        _ = ENNReal.ofReal (s.ζ.real univ) := by rw [Real.volume_Ioo, sub_zero]
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hMle
    have hfin1 : s.χ univ ≤ ENNReal.ofReal 1 := hmap.trans hvol
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one hfin1

  have hfin : ∀ᵐ z ∂s.χ, s.h ≤ s.δ z ∧ s.p z < s.p' z ∧ s.t z < s.p z ∧
      b.v ≤ cdf b.D (s.t z) ∧
      b.slope (s.p z) (s.p' z) ≤ 3 * b.A ^ (52/100:ℝ) * s.δ z := by
    filter_upwards [hgap_ae, hp_cb, hp'_cb, hτ_cb, hspan] with z hδz hpz hp'z hτz hsz
    have hδr : s.h ≤ (varianceMap b.D (s.p' z) : ℝ) - (varianceMap b.D (s.p z) : ℝ) := hδz
    have hlt_r : (varianceMap b.D (s.p z) : ℝ) < varianceMap b.D (s.p' z) := by
      linarith [hh0]
    have hlt2 : s.p z < s.p' z :=
      hClock.2.2.2.2.1.lt_iff_lt.mp (by exact_mod_cast hlt_r)
    have hpos_r : (0:ℝ) < (s.p z : ℝ) - (s.τ z s.last : ℝ) := by
      have h1 := hsz s.last
      by_contra hc
      have hc' : (s.p z : ℝ) - (s.τ z s.last : ℝ) ≤ 0 := not_lt.mp hc
      nlinarith [mul_nonneg hF0.le (by linarith : (0:ℝ) ≤ -((s.p z : ℝ) - (s.τ z s.last : ℝ)))]
    have htp : s.τ z s.last < s.p z := by
      have : (s.τ z s.last : ℝ) < (s.p z : ℝ) := by linarith
      exact_mod_cast this
    have hτv : b.v ≤ cdf b.D (s.τ z s.last) := by
      unfold closedBand at hτz
      exact hτz.1.1
    have hlo : bandValue b.D.s b.h ≤ cdf b.D (s.p z) := by
      unfold closedBand at hpz
      exact hpz.1.1.1
    have hhi : cdf b.D (s.p' z) ≤ 2 * bandValue b.D.s b.h := by
      unfold closedBand at hp'z
      exact hp'z.1.1.2
    have hcoP : ∀ a' b' : ℝ, (varianceMap b.D (s.p z) : ℝ) ∈ Icc a' b' →
        ((((freeMeasure b.D).restrict (cdfBand b.D b.h)).map
          (BandIntervalAxis.coordinate b.D .scalar)).real (Icc a' b')) ≤
          upperSlope b.A (bandValue b.D.s b.h) * (b' - a' + rankWidth b.r b.A) :=
      fun a' b' hab => b.coarse _ hpz.2 a' b' hab
    have hslope := slope_free_le hfl hClock hMass.2.2.2.1 (free_atomless' hClock hMass)
      hlt2.le hlo hhi hv1 hcoP
    have hKa := upperSlope_le_pow hA1 hv1
    have hH := rankWidth_le_upperShift' hr hA16 s.m
    have hH0 : 0 ≤ SKSharp.rankWidth b.r b.A :=
      mul_nonneg hr.le (Real.rpow_nonneg hA0.le _)
    have hδ0 : 0 ≤ (varianceMap b.D (s.p' z) : ℝ) - (varianceMap b.D (s.p z) : ℝ) :=
      hh0.le.trans hδr
    have hHδ : SKSharp.rankWidth b.r b.A ≤ (varianceMap b.D (s.p' z) : ℝ) - (varianceMap b.D (s.p z) : ℝ) :=
      hH.trans hδr
    have ha1 : 1 ≤ b.A ^ (52/100:ℝ) := Real.one_le_rpow hA1 (by norm_num)
    have ha0 : 0 ≤ b.A ^ (52/100:ℝ) := by linarith
    have hK1 : upperSlope b.A (bandValue b.D.s b.h) * ((varianceMap b.D (s.p' z) : ℝ)
        - (varianceMap b.D (s.p z) : ℝ) + SKSharp.rankWidth b.r b.A)
        ≤ b.A ^ (52/100:ℝ) * ((varianceMap b.D (s.p' z) : ℝ)
        - (varianceMap b.D (s.p z) : ℝ) + SKSharp.rankWidth b.r b.A) :=
      mul_le_mul_of_nonneg_right hKa (by linarith)
    have hK2 : b.A ^ (52/100:ℝ) * ((varianceMap b.D (s.p' z) : ℝ)
        - (varianceMap b.D (s.p z) : ℝ) + SKSharp.rankWidth b.r b.A)
        ≤ b.A ^ (52/100:ℝ) * (2 * ((varianceMap b.D (s.p' z) : ℝ)
        - (varianceMap b.D (s.p z) : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) ha0
    refine ⟨hδz, hlt2, htp, hτv, ?_⟩
    show ((varianceMap b.D (s.p' z) : ℝ) - (varianceMap b.D (s.p z) : ℝ))
      + (freeMeasure b.D).real (Ioc (s.p z) (s.p' z))
      ≤ 3 * b.A ^ (52/100:ℝ) * ((varianceMap b.D (s.p' z) : ℝ) - (varianceMap b.D (s.p z) : ℝ))
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) hδ0]
  exact ⟨hχmass, hpmeas, hp'meas, hδmeas, hp_marg.trans s.dom,
    fun i => ⟨hτmeas i, (hτmarg i).trans s.dom⟩, hfin⟩

end SKSharp.Short.Proofs
