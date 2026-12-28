module
public import SX.Short.Statements.TwigOrdered
public import UShortClip

set_option maxHeartbeats 1000000

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical InnerProductSpace
open SKSharp.UpperFlank
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c

namespace SKSharp.Short.Proofs

private theorem twig_memBand {D : Trial} {j : ℕ} {q : Level} :
    q ∈ cdfBand D j ↔ bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j := by
  constructor
  · rintro ⟨_, hlow, hhi | ⟨h, heq⟩⟩
    · exact ⟨hlow, hhi⟩
    · exact ⟨hlow, by rw [heq]; exact h⟩
  · exact fun h => ⟨h.1.trans (Paper.parisiCDF_le_one ..), h.1, Or.inl h.2⟩

private theorem twig_bandBorel (D : Trial) (j : ℕ) : MeasurableSet (cdfBand D j) := by
  have h : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  rw [show cdfBand D j =
    {q : Level | bandValue D.s j ≤ cdf D q ∧ cdf D q < 2 * bandValue D.s j} from
    Set.ext fun _ => twig_memBand]
  exact (measurableSet_le measurable_const h).inter (measurableSet_lt h measurable_const)

private theorem twig_bandMass (D : Trial) (j : ℕ) :
    ((freeMeasure D).restrict (cdfBand D j)).real univ ≤ 2 * bandValue D.s j := by
  let v := bandValue D.s j
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hv : 0 < v := mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) _) D.floorRange.1
  have hq := QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  rw [measureReal_def, Measure.restrict_apply_univ, freeMeasure,
    ← QuantitativeFollowup.parisiFreeQuantile_printed_open_map D.profile.val D.s,
    Measure.map_apply hq (twig_bandBorel D j), Measure.restrict_apply (hq (twig_bandBorel D j))]
  apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hv.le)
  rw [← sub_zero (2 * bandValue D.s j), ← Real.volume_Ioo]
  apply measure_mono
  rintro w ⟨hBand, hFree⟩
  have hc := QuantitativeFollowup.parisiFreeQuantile_printed_cumulative D.profile.val D.s hs hFree
  change D.s + w ≤ cdf D (freeQuantile D w) at hc
  have hb : freeQuantile D w ∈ cdfBand D j := hBand
  exact ⟨hFree.1, by linarith only [(twig_memBand.mp hb).2, D.floorRange.1, hc]⟩

private theorem twig_rpow_cap_bound {r A s : ℝ} (hr : 0 < r) (hA : 0 < A)
    (hAr : A ≤ r ^ (-(1 / 100 : ℝ))) (hs : 0 ≤ s) :
    A ^ s ≤ r ^ (-s / 100) := by
  calc
    A ^ s ≤ (r ^ (-(1 / 100 : ℝ))) ^ s := Real.rpow_le_rpow hA.le hAr hs
    _ = r ^ (-s / 100) := by
      rw [← Real.rpow_mul hr.le]
      congr 1
      ring

private theorem twig_clipG_measurable {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) :
    ∀ y, Measurable (fun z : SKSharp.Twig.PairZ => SKSharp.Twig.clipG b z.2 y) := by
  intro y
  unfold SKSharp.Twig.clipG
  exact ((clip_cont b.H).measurable.comp
    (measurable_const.sub ((mE b.D).comp measurable_snd))).sub
      ((SKSharp.UpperFlank.clipMeanAt_measurable b.D b.ht.1 b.H).comp measurable_snd)

private theorem twig_scal {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f)
    (hpoly : 1 * SKSharp.BudgetScale.ell b.n ^ f.B ≤ (SKSharp.BudgetScale.root b.n)⁻¹)
    (hn : 1 ≤ b.n) :
    0 < b.v ∧ b.v ≤ 1 ∧ 1 ≤ b.L ∧ 0 < b.M ∧ 0 < b.H ∧
      b.u + b.Δ ≤ (1 + f.Q) * b.v ∧ 0 ≤ b.R ∧ b.R ≤ 4320 / b.M := by
  have hN : b.D.N = b.n := b.node.1
  have hr : b.r = radius b.n := by
    change radius b.D.N = radius b.n
    rw [hN]
  have hr0 : 0 < b.r := by rw [hr]; exact radius_pos (by omega)
  have hr1 : b.r ≤ 1 := by rw [hr]; exact radius_le (by omega)
  obtain ⟨hA16, -, -, -, -, -, -, -⟩ := b.geometry
  have hA1 : 1 ≤ b.A := le_trans (by norm_num) hA16
  have hA0 : 0 < b.A := lt_of_lt_of_le (by norm_num) hA1
  have hroot : SKSharp.BudgetScale.root b.n = b.r ^ (1 / 100 : ℝ) := by
    rw [SKSharp.BudgetScale.root, hr]
  have hAr : b.A ≤ b.r ^ (-(1 / 100 : ℝ)) := by
    have hApoly : b.A ≤ (SKSharp.BudgetScale.root b.n)⁻¹ := b.poly.trans (by simpa using hpoly)
    rw [hroot, ← Real.rpow_neg hr0.le] at hApoly
    exact hApoly
  have hv0 : 0 < b.v := lt_of_lt_of_le (Real.rpow_pos_of_pos hA0 _ ) b.floor
  have hv1 : b.v ≤ 1 := b.cap
  have hL1 : 1 ≤ b.L := by
    change 1 ≤ 1 + Real.log b.A
    linarith [Real.log_nonneg hA1]
  have hM : 0 < b.M := by
    change 0 < clockMass b.D.N b.D.β b.D.ρ
    unfold clockMass
    have hρ : 0 < b.D.ρ := b.ht.1
    exact mul_pos (Nat.cast_pos.mpr b.D.positiveSize)
      (mul_pos (sq_pos_of_pos b.D.positiveBeta) hρ)
  have hH : 0 < b.H := by
    change 0 < b.r * b.A ^ (1 / 250 : ℝ)
    exact mul_pos hr0 (Real.rpow_pos_of_pos hA0 _)
  have hu : 0 < b.u := by
    change 0 < b.r ^ (1 / 10 : ℝ)
    exact Real.rpow_pos_of_pos hr0 _
  have hpInv : b.A ^ (501 / 500 : ℝ) * b.A ^ (-(501 / 500 : ℝ)) = 1 := by
    rw [← Real.rpow_add hA0]
    norm_num
  have hfloorMul : 1 ≤ b.A ^ (501 / 500 : ℝ) * b.v := by
    calc
      1 = b.A ^ (501 / 500 : ℝ) * b.A ^ (-(501 / 500 : ℝ)) := hpInv.symm
      _ ≤ b.A ^ (501 / 500 : ℝ) * b.v :=
        mul_le_mul_of_nonneg_left b.floor (Real.rpow_nonneg hA0.le _)
  have hcapPow := twig_rpow_cap_bound hr0 hA0 hAr (show 0 ≤ (501 / 500 : ℝ) by norm_num)
  have huMul : b.u * b.A ^ (501 / 500 : ℝ) ≤ 1 := by
    change b.r ^ (1 / 10 : ℝ) * b.A ^ (501 / 500 : ℝ) ≤ 1
    calc
      _ ≤ b.r ^ (1 / 10 : ℝ) * b.r ^ (-(501 / 500 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_left hcapPow (Real.rpow_nonneg hr0.le _)
      _ = b.r ^ (1 / 10 - (501 / 500 : ℝ) / 100) := by
        rw [← Real.rpow_add hr0]
        congr 1
        ring
      _ ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
  have huv : b.u ≤ b.v := by
    have hlow : b.u ≤ b.u * (b.A ^ (501 / 500 : ℝ) * b.v) := by
      simpa using mul_le_mul_of_nonneg_left hfloorMul hu.le
    have hhigh : b.u * (b.A ^ (501 / 500 : ℝ) * b.v) ≤ b.v := by
      calc
        b.u * (b.A ^ (501 / 500 : ℝ) * b.v) =
            (b.u * b.A ^ (501 / 500 : ℝ)) * b.v := by ring
        _ ≤ 1 * b.v := mul_le_mul_of_nonneg_right huMul hv0.le
        _ = b.v := by ring
    exact hlow.trans hhigh
  have hroot40 : (SKSharp.BudgetScale.root b.n) ^ 40 = b.r ^ (2 / 5 : ℝ) := by
    rw [hroot, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
    congr 1
    norm_num
  have hrootCap : b.r ^ (2 / 5 : ℝ) * b.A ^ (501 / 500 : ℝ) ≤ 1 := by
    calc
      _ ≤ b.r ^ (2 / 5 : ℝ) * b.r ^ (-(501 / 500 : ℝ) / 100) :=
        mul_le_mul_of_nonneg_left hcapPow (Real.rpow_nonneg hr0.le _)
      _ = b.r ^ (2 / 5 - (501 / 500 : ℝ) / 100) := by
        rw [← Real.rpow_add hr0]
        congr 1
        ring
      _ ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
  have hrootLeV : b.r ^ (2 / 5 : ℝ) ≤ b.v := by
    calc
      b.r ^ (2 / 5 : ℝ) ≤ (b.r ^ (2 / 5 : ℝ) * b.A ^ (501 / 500 : ℝ)) * b.v := by
        nlinarith [mul_nonneg (Real.rpow_nonneg hr0.le (2 / 5 : ℝ)) (sub_nonneg.mpr hfloorMul)]
      _ ≤ 1 * b.v := mul_le_mul_of_nonneg_right hrootCap hv0.le
      _ = b.v := by ring
  have hΔv : b.Δ ≤ f.Q * b.v := by
    have hQ0 : 0 ≤ f.Q := by linarith [f.hQ]
    have hΔ : b.Δ ≤ f.Q * (SKSharp.BudgetScale.root b.n) ^ 40 := by
      change f.Cw * pressureWidth b.D ≤ f.Q * (SKSharp.BudgetScale.root b.n) ^ 40
      exact b.widthCtrl
    rw [hroot40] at hΔ
    exact hΔ.trans (mul_le_mul_of_nonneg_left hrootLeV hQ0)
  have huΔ : b.u + b.Δ ≤ (1 + f.Q) * b.v := by
    nlinarith [huv, hΔv, hv0]
  have hsCap : b.A ^ (1 / 250 : ℝ) * b.A ^ (2 * (501 / 500 : ℝ)) =
      b.A ^ (1 / 250 + 2 * (501 / 500 : ℝ)) := by
    rw [← Real.rpow_add hA0]
  have hAthermal := twig_rpow_cap_bound hr0 hA0 hAr
    (show 0 ≤ (1 / 250 + 2 * (501 / 500 : ℝ)) by norm_num)
  have hHmult : b.H * b.A ^ (2 * (501 / 500 : ℝ)) ≤ b.u := by
    calc
      b.H * b.A ^ (2 * (501 / 500 : ℝ)) =
          b.r * (b.A ^ (1 / 250 : ℝ) * b.A ^ (2 * (501 / 500 : ℝ))) := by
        change b.r * b.A ^ (1 / 250 : ℝ) * b.A ^ (2 * (501 / 500 : ℝ)) = _
        ring
      _ = b.r * b.A ^ (1 / 250 + 2 * (501 / 500 : ℝ)) := by rw [hsCap]
      _ ≤ b.r * b.r ^ (-(1 / 250 + 2 * (501 / 500 : ℝ)) / 100) :=
        mul_le_mul_of_nonneg_left hAthermal hr0.le
      _ = b.r ^ (1 - (1 / 250 + 2 * (501 / 500 : ℝ)) / 100) := by
        rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one, neg_div]
      _ ≤ b.r ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num)
  have hfloorSq : 1 ≤ b.A ^ (2 * (501 / 500 : ℝ)) * b.v ^ 2 := by
    have hpow : (b.A ^ (501 / 500 : ℝ)) ^ 2 = b.A ^ (2 * (501 / 500 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA0.le]
      congr 1
      ring
    have h := one_le_pow₀ (n := 2) hfloorMul
    rw [mul_pow, hpow] at h
    exact h
  have hHle : b.H ≤ b.v ^ 2 * b.u := by
    have hP0 : 0 < b.A ^ (2 * (501 / 500 : ℝ)) := Real.rpow_pos_of_pos hA0 _
    have h1 : b.H ≤ b.H * (b.A ^ (2 * (501 / 500 : ℝ)) * b.v ^ 2) := by
      nlinarith [hfloorSq, hH]
    have h2 : b.H * (b.A ^ (2 * (501 / 500 : ℝ)) * b.v ^ 2) ≤ b.u * b.v ^ 2 := by
      have := mul_le_mul_of_nonneg_right hHmult (sq_nonneg b.v)
      linarith [this]
    linarith
  have hR0 : 0 ≤ b.R := by
    change 0 ≤ 4320 * b.H / (b.M * b.v ^ 2 * b.u)
    positivity
  have hRcap : b.R ≤ 4320 / b.M := by
    change 4320 * b.H / (b.M * b.v ^ 2 * b.u) ≤ 4320 / b.M
    rw [div_le_div_iff₀ (mul_pos (mul_pos hM (sq_pos_of_pos hv0)) hu) hM]
    have := mul_le_mul_of_nonneg_left hHle (show (0:ℝ) ≤ 4320 * b.M by positivity)
    nlinarith [this]
  exact ⟨hv0, hv1, hL1, hM, hH, huΔ, hR0, hRcap⟩

private theorem twig_sel {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f)
    (π : Measure SKSharp.Twig.PairZ) (hOrd : SKSharp.Twig.Ord b π) :
    IsFiniteMeasure (SKSharp.Twig.selected b π) ∧
      (SKSharp.Twig.selected b π).map Prod.snd ≤ b.η ∧
      (SKSharp.Twig.selected b π).real univ ≤ 2 * b.v ∧
      ∀ᵐ z ∂(SKSharp.Twig.selected b π), z.2 < z.1 := by
  have hEtaBand : b.η ≤ (freeMeasure b.D).restrict (cdfBand b.D b.h) := by
    change earlyLongOriginal b.O b.D f.top b.h f.K.far b.U ≤ _
    unfold earlyLongOriginal
    calc
      _ ≤ coarseRetainedBand b.O b.D f.top b.A b.W b.h b.U := Measure.restrict_le_self
      _ ≤ trimmedMeasure (baseBand b.O b.D f.top b.A b.h) b.W
          (b.W / flankFactor b.A b.v) := coarseRetainedBand_le
      _ ≤ baseBand b.O b.D f.top b.A b.h := Measure.restrict_le_self
      _ ≤ (freeMeasure b.D).restrict (cdfBand b.D b.h) :=
        (baseBand_le b.O b.D f.top b.A b.h).2
  have hEtaFree : b.η ≤ freeMeasure b.D := hEtaBand.trans Measure.restrict_le_self
  have : IsFiniteMeasure (freeMeasure b.D) := freeMeasure_finite_reserve b.D
  have : IsFiniteMeasure b.η := isFiniteMeasure_of_le _ hEtaFree
  have hEtaMass : b.η.real univ ≤ 2 * b.v := by
    apply (ENNReal.toReal_mono
      (measure_ne_top ((freeMeasure b.D).restrict (cdfBand b.D b.h)) univ)
      (hEtaBand univ)).trans
    exact twig_bandMass b.D b.h
  change ActualOrderedGeometry b.D
      (earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U)
      (earlyLongKeep b.D b.h f.K.far f.C) b.H b.W (nativeNearHeight b.D) π at hOrd
  have hLongBand : earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U ≤ b.η := by
    unfold earlyLongBand
    exact Measure.restrict_le_self
  have : IsFiniteMeasure π := hOrd.finite
  have hChiLe : SKSharp.Twig.selected b π ≤ π := selectedPairList_le _ _ _ _ _ _
  have : IsFiniteMeasure (SKSharp.Twig.selected b π) := isFiniteMeasure_of_le π hChiLe
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · exact (Measure.map_mono hChiLe measurable_snd).trans (hOrd.earlier.trans hLongBand)
  · have hχπ := hChiLe univ
    have hπη : π univ ≤ b.η univ := by
      have h := hOrd.earlier univ
      rw [Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ] at h
      exact h.trans (hLongBand univ)
    change ENNReal.toReal ((SKSharp.Twig.selected b π) univ) ≤ 2 * b.v
    calc
      _ ≤ ENNReal.toReal (π univ) := ENNReal.toReal_mono (measure_ne_top π univ) hχπ
      _ ≤ ENNReal.toReal (b.η univ) := ENNReal.toReal_mono (measure_ne_top b.η univ) hπη
      _ ≤ 2 * b.v := hEtaMass
  · have hPairπ : ∀ᵐ z ∂π, z.2 < z.1 := hOrd.pair.mono fun _ hz => hz.1
    exact hPairπ.filter_mono (ae_mono hChiLe)

private theorem twig_therm {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f) (G : ℝ)
    (hT : SKSharp.Twig.Therm b G) (χ : Measure SKSharp.Twig.PairZ)
    (h : χ.map Prod.snd ≤ b.η) :
    Integrable (fun z : SKSharp.Twig.PairZ => physicalThermalSquare b.D z.2) χ ∧
      ∫ z, physicalThermalSquare b.D z.2 ∂χ ≤ G * b.L / (b.M * b.v) := by
  have hPay := hT (χ.map Prod.snd) h
  have hInt : Integrable (physicalThermalSquare b.D) (χ.map Prod.snd) := hPay.1
  have hNonneg (q : Level) : 0 ≤ physicalThermalSquare b.D q :=
    integral_nonneg fun _ => sq_nonneg _
  refine ⟨(integrable_map_measure hInt.aestronglyMeasurable
    measurable_snd.aemeasurable).1 hInt, ?_⟩
  have hAbs : UpperFlank.listAbs (χ.map Prod.snd) (physicalThermalSquare b.D) =
      ∫ q, physicalThermalSquare b.D q ∂(χ.map Prod.snd) := by
    unfold UpperFlank.listAbs
    exact integral_congr_ae (ae_of_all _ fun q => abs_of_nonneg (hNonneg q))
  have hMap := integral_map measurable_snd.aemeasurable hInt.aestronglyMeasurable
  rw [← hMap, ← hAbs]
  exact hPay.2

private theorem twig_meas {f : SKSharp.Twig.Fixed} (b : SKSharp.Twig.Band f)
    (hB : SKSharp.Twig.Borel b) (χ : Measure SKSharp.Twig.PairZ) (e : SKSharp.Twig.Arm 1)
    (hPair : ∀ᵐ z ∂χ, z.2 < z.1) :
    AEStronglyMeasurable (SKSharp.Twig.ordE b e) χ := by
  have hτm : ∀ i : Fin 1,
      Measurable (fun z : SKSharp.Twig.PairZ => (fun _ : Fin 1 => z.2) i) :=
    fun _ => measurable_snd
  have hGm := twig_clipG_measurable b
  have hGood : ∀ᵐ z ∂χ,
      Monotone (fun _ : Fin 1 => z.2) ∧ ∀ _ : Fin 1, z.2 ≤ z.1 ∧ z.2 ≤ z.1 := by
    filter_upwards [hPair] with z hz
    exact ⟨monotone_const, fun _ => ⟨hz.le, hz.le⟩⟩
  have hGood₂ : ∀ᵐ z ∂χ,
      Monotone (fun _ : Fin 1 => z.2) ∧ ∀ _ : Fin 1, z.2 ≤ z.1 ∧ z.2 ≤ z.2 := by
    filter_upwards [hPair] with z hz
    exact ⟨monotone_const, fun _ => ⟨hz.le, le_rfl⟩⟩
  have h₁ := hB SKSharp.Twig.PairZ 1 e (fun z _ => z.2) (fun z => SKSharp.Twig.clipG b z.2)
      Prod.fst Prod.fst hτm hGm measurable_fst measurable_fst χ hGood
  have h₂ := hB SKSharp.Twig.PairZ 1 e (fun z _ => z.2) (fun z => SKSharp.Twig.clipG b z.2)
      Prod.fst Prod.snd hτm hGm measurable_fst measurable_snd χ hGood₂
  exact h₁.sub h₂

private theorem twig_core {Z : Type} [MeasurableSpace Z] (χ : Measure Z) [IsFiniteMeasure χ]
    (F Th : Z → ℝ) (H v R L M C J G Q : ℝ)
    (hv0 : 0 < v) (hv1 : v ≤ 1) (hL : 1 ≤ L) (hM : 0 < M) (hH : 0 < H) (hR0 : 0 ≤ R)
    (hR : R ≤ 4320 / M) (hQ : 0 ≤ Q) (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hF : AEStronglyMeasurable F χ) (hThI : Integrable Th χ) (hTh0 : ∀ z, 0 ≤ Th z)
    (hThB : ∫ z, Th z ∂χ ≤ G * L / (M * v)) (hmass : χ.real univ ≤ 2 * v)
    (hpt : ∀ᵐ z ∂χ, |F z| ≤ J * H * (Q * v * (8 * Th z + 2 * R) +
        Real.sqrt R * Real.sqrt (8 * Th z + 2 * R)) + 2 * H * (8 * Th z + 2 * R) * (C * v)) :
    Integrable F χ ∧ ∫ z, |F z| ∂χ ≤
      ((2 * C + J * (Q + 1 / 2)) * (8 * G + 17280) + 4320 * J) * (H * L / M) := by
  set P := 2 * C + J * (Q + 1 / 2) with hPdef
  have hP0 : 0 ≤ P := by positivity
  have hpt2 : ∀ᵐ z ∂χ, |F z| ≤ (H * v * P) * (8 * Th z + 2 * R) + J * H * R / (2 * v) := by
    filter_upwards [hpt] with z hz
    set T := 8 * Th z + 2 * R with hTdef
    have hT0 : 0 ≤ T := by have := hTh0 z; rw [hTdef]; linarith
    have hS : Real.sqrt R * Real.sqrt T ≤ (v * T + R / v) / 2 := by
      have hcore : 2 * v * (Real.sqrt R * Real.sqrt T) ≤ R + v ^ 2 * T := by
        nlinarith [sq_nonneg (Real.sqrt R - v * Real.sqrt T),
          Real.sq_sqrt hR0, Real.sq_sqrt hT0]
      have hdiv : v * (R / v) = R := by field_simp
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      nlinarith [hcore]
    have hJH : 0 ≤ J * H := by positivity
    have h1 : J * H * (Q * v * T + Real.sqrt R * Real.sqrt T) ≤
        J * H * (Q * v * T + (v * T + R / v) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hJH
    calc
      |F z| ≤ _ := hz
      _ ≤ J * H * (Q * v * T + (v * T + R / v) / 2) + 2 * H * T * (C * v) := by linarith
      _ = (H * v * P) * T + J * H * R / (2 * v) := by
        rw [hPdef]; field_simp; ring
  have hTI : Integrable (fun z => 8 * Th z + 2 * R) χ :=
    (hThI.const_mul 8).add (integrable_const (2 * R))
  have hMaj : Integrable (fun z => (H * v * P) * (8 * Th z + 2 * R) + J * H * R / (2 * v)) χ :=
    (hTI.const_mul (H * v * P)).add (integrable_const _)
  have hFI : Integrable F χ :=
    hMaj.mono' hF (hpt2.mono fun z hz => by rw [Real.norm_eq_abs]; exact hz)
  refine ⟨hFI, ?_⟩
  have hInt : ∫ z, |F z| ∂χ ≤
      ∫ z, (H * v * P) * (8 * Th z + 2 * R) + J * H * R / (2 * v) ∂χ :=
    integral_mono_ae hFI.abs hMaj hpt2
  have hEval : ∫ z, (H * v * P) * (8 * Th z + 2 * R) + J * H * R / (2 * v) ∂χ =
      (H * v * P) * (8 * (∫ z, Th z ∂χ) + 2 * R * χ.real univ) +
        J * H * R / (2 * v) * χ.real univ := by
    rw [integral_add (hTI.const_mul (H * v * P)) (integrable_const _), integral_const_mul,
      integral_add (hThI.const_mul 8) (integrable_const _), integral_const_mul,
      integral_const, integral_const, smul_eq_mul, smul_eq_mul]
    ring
  set I := ∫ z, Th z ∂χ
  set m := χ.real univ
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hHM : 0 ≤ H / M := div_nonneg hH.le hM.le
  have hHL : H * L / M = L * (H / M) := by ring
  have hHMle : H / M ≤ H * L / M := by
    rw [hHL]; nlinarith
  have hHR : H * R ≤ 4320 * (H / M) := by
    have := mul_le_mul_of_nonneg_left hR hH.le
    calc H * R ≤ H * (4320 / M) := this
      _ = 4320 * (H / M) := by ring
  have ha : (H * v * P) * (8 * I) ≤ (8 * G * P) * (H * L / M) := by
    have h := mul_le_mul_of_nonneg_left hThB (show 0 ≤ 8 * (H * v * P) by positivity)
    calc (H * v * P) * (8 * I) = 8 * (H * v * P) * I := by ring
      _ ≤ 8 * (H * v * P) * (G * L / (M * v)) := h
      _ = (8 * G * P) * (H * L / M) := by field_simp
  have hb : (H * v * P) * (2 * R * m) ≤ (17280 * P) * (H * L / M) := by
    have h1 : (H * v * P) * (2 * R * m) ≤ (H * v * P) * (2 * R * (2 * v)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have hv2 : v * v ≤ 1 := by nlinarith
    have h2 : (H * v * P) * (2 * R * (2 * v)) ≤ 4 * P * (H * R) := by
      have : 0 ≤ 4 * P * (H * R) := by positivity
      nlinarith
    have h3 : 4 * P * (H * R) ≤ 4 * P * (4320 * (H / M)) :=
      mul_le_mul_of_nonneg_left hHR (by positivity)
    have h4 : 4 * P * (4320 * (H / M)) ≤ (17280 * P) * (H * L / M) := by
      nlinarith
    linarith
  have hc : J * H * R / (2 * v) * m ≤ 4320 * J * (H * L / M) := by
    have h1 : J * H * R / (2 * v) * m ≤ J * H * R / (2 * v) * (2 * v) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    have h2 : J * H * R / (2 * v) * (2 * v) = J * (H * R) := by field_simp
    have h3 : J * (H * R) ≤ J * (4320 * (H / M)) := mul_le_mul_of_nonneg_left hHR hJ
    have h4 : J * (4320 * (H / M)) ≤ 4320 * J * (H * L / M) := by nlinarith
    linarith
  calc ∫ z, |F z| ∂χ ≤ _ := hInt
    _ = _ := hEval
    _ ≤ (8 * G * P) * (H * L / M) + (17280 * P) * (H * L / M) + 4320 * J * (H * L / M) := by
      nlinarith [ha, hb, hc]
    _ = (P * (8 * G + 17280) + 4320 * J) * (H * L / M) := by ring

public theorem TwigOrdPhysical : SKSharp.Twig.OrdPhysicalStatement := by
  intro f C J G hC hJ hG
  refine ⟨max 1 ((2 * C + J * ((1 + f.Q) + 1 / 2)) * (8 * G + 17280) + 4320 * J),
    le_max_left _ _, ?_⟩
  filter_upwards [SKSharp.BudgetScale.polylog_to_root (A := 1) le_rfl f.B,
    eventually_ge_atTop (1 : ℕ)] with n hpoly hn b hbn
  subst hbn
  intro hB hSigned hRep hTherm π hOrd e
  obtain ⟨hv0, hv1, hL1, hM, hH, huΔ, hR0, hR⟩ := twig_scal b hpoly hn
  obtain ⟨hfin, hsnd, hmass, hpair⟩ := twig_sel b π hOrd
  obtain ⟨hThI, hThB⟩ := twig_therm b G hTherm _ hsnd
  have hF := twig_meas b hB _ e hpair
  have hQ : 0 ≤ 1 + f.Q := by linarith [f.hQ]
  have hpt : ∀ᵐ z ∂(SKSharp.Twig.selected b π), |SKSharp.Twig.ordE b e z| ≤
      J * b.H * ((1 + f.Q) * b.v * (8 * physicalThermalSquare b.D z.2 + 2 * b.R) +
        Real.sqrt b.R * Real.sqrt (8 * physicalThermalSquare b.D z.2 + 2 * b.R)) +
      2 * b.H * (8 * physicalThermalSquare b.D z.2 + 2 * b.R) * (C * b.v) := by
    filter_upwards [hSigned π hOrd e, hRep π hOrd e] with z hs hr
    obtain ⟨hr1, hr2⟩ := hr
    have hT0 : 0 ≤ 8 * physicalThermalSquare b.D z.2 + 2 * b.R := by
      have : 0 ≤ physicalThermalSquare b.D z.2 := integral_nonneg fun _ => sq_nonneg _
      linarith
    have h1 := abs_sub_abs_le_abs_sub (SKSharp.Twig.ordE b e z)
      (SKSharp.Twig.frozen b z * SKSharp.Twig.exterior b.D z.2 e (SKSharp.Twig.allCoeff b e z))
    rw [abs_mul] at h1
    have h2 := mul_le_mul hr1 hs (abs_nonneg _) (by positivity)
    have h3 := mul_le_mul_of_nonneg_right huΔ hT0
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ J * b.H by positivity)
    have h5 : J * b.H * ((b.u + b.Δ) * (8 * physicalThermalSquare b.D z.2 + 2 * b.R) +
        Real.sqrt b.R * Real.sqrt (8 * physicalThermalSquare b.D z.2 + 2 * b.R)) ≤
        J * b.H * ((1 + f.Q) * b.v * (8 * physicalThermalSquare b.D z.2 + 2 * b.R) +
        Real.sqrt b.R * Real.sqrt (8 * physicalThermalSquare b.D z.2 + 2 * b.R)) := by
      nlinarith [h4]
    linarith [hr2, h1, h2, h5]
  obtain ⟨hFI, hFB⟩ := twig_core (SKSharp.Twig.selected b π) (SKSharp.Twig.ordE b e)
    (fun z => physicalThermalSquare b.D z.2) b.H b.v b.R b.L b.M C J G (1 + f.Q)
    hv0 hv1 hL1 hM hH hR0 hR hQ (by linarith) (by linarith) hF hThI
    (fun z => integral_nonneg fun _ => sq_nonneg _) hThB hmass hpt
  refine ⟨hFI, ?_⟩
  unfold UpperFlank.listAbs
  refine hFB.trans ?_
  have hHM : 0 ≤ b.H / b.M := div_nonneg hH.le hM.le
  have hLL : b.L ≤ b.L ^ 2 := by nlinarith
  have hK := le_max_right 1 ((2 * C + J * ((1 + f.Q) + 1 / 2)) * (8 * G + 17280) + 4320 * J)
  have hK0 : (0 : ℝ) ≤ (2 * C + J * ((1 + f.Q) + 1 / 2)) * (8 * G + 17280) + 4320 * J := by
    positivity
  have e1 : b.H * b.L / b.M = b.L * (b.H / b.M) := by ring
  rw [e1]
  have h1 : b.L * (b.H / b.M) ≤ b.L ^ 2 * (b.H / b.M) := mul_le_mul_of_nonneg_right hLL hHM
  calc _ ≤ ((2 * C + J * ((1 + f.Q) + 1 / 2)) * (8 * G + 17280) + 4320 * J) *
        (b.L ^ 2 * (b.H / b.M)) := mul_le_mul_of_nonneg_left h1 hK0
    _ ≤ max 1 ((2 * C + J * ((1 + f.Q) + 1 / 2)) * (8 * G + 17280) + 4320 * J) *
        (b.L ^ 2 * (b.H / b.M)) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = _ := by ring

end SKSharp.Short.Proofs
