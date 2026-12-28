module
public import SX.Short.Statements.ShiftPaths

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open SKSharp SKSharp.UpperFlank SKUpper

noncomputable section

private theorem integrable_sq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H F : Ω → ℝ} (hH : MemLp H ⊤ P) (hF : MemLp F ⊤ P) :
    Integrable (fun ω => H ω * F ω ^ 2) P :=
  (hH.fun_mul (Power.boundedPow hF 2)).integrable le_top

private theorem freeMeasure_fin (D : SKUpper.Trial) : IsFiniteMeasure (freeMeasure D) := by
  unfold freeMeasure
  infer_instance

private theorem budget_fit {A r b Pa Pk J M B : ℝ} (hA : 16 ≤ A) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hb0 : 0 ≤ b) (hbA : b ≤ A) (hM : 0 < M) (hMr : M * r ^ 3 = b * A)
    (hPa0 : 0 ≤ Pa) (hPa : Pa ≤ Pk) (hPk : 1 ≤ Pk) (hJ : 1 ≤ J)
    (hB : M * B ≤ A ^ 4) :
    2 * (96 * (100 * ((Pa + (1 + 4 * A ^ 2)) * B + Pa * r ^ 12 * 18) + r ^ 12)) ≤
      Pk * J * A ^ 150 / M := by
  have hA1 : (1:ℝ) ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hPk0 : 0 ≤ Pk := by linarith
  have hbA0 : 0 ≤ b * A := mul_nonneg hb0 hA0
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA1
  have e1 : Pk ≤ A ^ 2 * Pk := le_mul_of_one_le_left hPk0 hA2
  have e2 : 1 ≤ A ^ 2 * Pk := one_le_mul_of_one_le_of_one_le hA2 hPk
  have e3 : 4 * A ^ 2 ≤ 4 * A ^ 2 * Pk := le_mul_of_one_le_right (by positivity) hPk
  have hR : Pa + (1 + 4 * A ^ 2) ≤ 6 * A ^ 2 * Pk := by linarith
  have hPR0 : 0 ≤ Pa + (1 + 4 * A ^ 2) := add_nonneg hPa0 (by positivity)
  have hA4 : 0 ≤ A ^ 4 := by positivity
  have h1 : (Pa + (1 + 4 * A ^ 2)) * (M * B) ≤ 6 * A ^ 2 * Pk * A ^ 4 :=
    (mul_le_mul_of_nonneg_left hB hPR0).trans (mul_le_mul_of_nonneg_right hR hA4)
  have hr9 : r ^ 9 ≤ 1 := pow_le_one₀ hr0.le hr1
  have h2 : M * r ^ 12 ≤ b * A := by
    have e : M * r ^ 12 = (M * r ^ 3) * r ^ 9 := by ring
    rw [e, hMr]
    exact mul_le_of_le_one_right hbA0 hr9
  have h3 : Pa * (M * r ^ 12) ≤ Pk * (b * A) :=
    mul_le_mul hPa h2 (mul_nonneg hM.le (pow_nonneg hr0.le _)) hPk0
  have hbA2 : b * A ≤ A ^ 2 := by
    have := mul_le_mul_of_nonneg_right hbA hA0
    nlinarith
  have hPkbA : Pk * (b * A) ≤ Pk * A ^ 2 := mul_le_mul_of_nonneg_left hbA2 hPk0
  have h4 : b * A ≤ Pk * A ^ 2 :=
    hbA2.trans (le_mul_of_one_le_left (sq_nonneg A) hPk)
  have hA6 : A ^ 2 ≤ A ^ 6 := pow_le_pow_right₀ hA1 (by norm_num)
  have h16 : (192 * 2401 : ℝ) ≤ A ^ 144 := by
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 16) hA 144
    have h'' : (192 * 2401 : ℝ) ≤ 16 ^ 144 := by norm_num
    linarith
  have hpoly : 192 * (600 * A ^ 6 + 1801 * A ^ 2) ≤ A ^ 150 := by
    have hA150 : A ^ 150 = A ^ 6 * A ^ 144 := by ring
    rw [hA150]
    have := mul_le_mul_of_nonneg_left h16 (pow_nonneg hA0 6)
    nlinarith
  have hJA : A ^ 150 ≤ J * A ^ 150 := le_mul_of_one_le_left (by positivity) hJ
  have key : 2 * (96 * (100 * ((Pa + (1 + 4 * A ^ 2)) * B + Pa * r ^ 12 * 18) + r ^ 12)) * M
      = 192 * (100 * ((Pa + (1 + 4 * A ^ 2)) * (M * B) + 18 * (Pa * (M * r ^ 12)))
          + M * r ^ 12) := by
    ring
  have hmain : 192 * (100 * ((Pa + (1 + 4 * A ^ 2)) * (M * B) + 18 * (Pa * (M * r ^ 12)))
      + M * r ^ 12) ≤ Pk * (192 * (600 * A ^ 6 + 1801 * A ^ 2)) := by
    nlinarith [h1, h2, h3, hPkbA, h4]
  have hfin : Pk * (192 * (600 * A ^ 6 + 1801 * A ^ 2)) ≤ Pk * (J * A ^ 150) :=
    mul_le_mul_of_nonneg_left (hpoly.trans hJA) hPk0
  rw [le_div_iff₀ hM, key]
  calc 192 * (100 * ((Pa + (1 + 4 * A ^ 2)) * (M * B) + 18 * (Pa * (M * r ^ 12)))
          + M * r ^ 12)
      ≤ Pk * (192 * (600 * A ^ 6 + 1801 * A ^ 2)) := hmain
    _ ≤ Pk * (J * A ^ 150) := hfin
    _ = Pk * J * A ^ 150 := by ring

private theorem fine_le {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    fineDensity x.A x.v ≤ 1 + 4 * x.A ^ 2 := by
  have hA16 : (16:ℝ) ≤ x.A := x.geometry.1
  have hA1 : (1:ℝ) ≤ x.A := by linarith
  have hv1 : x.v ≤ 1 := x.band
  have hsq : Real.sqrt x.v ≤ 1 := by
    have := Real.sqrt_le_sqrt hv1
    rwa [Real.sqrt_one] at this
  have hpow : x.A ^ (51/50:ℝ) ≤ x.A ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hA1 (by norm_num)
  have hpos : 0 ≤ x.A ^ (51/50:ℝ) := Real.rpow_nonneg (by linarith) _
  have hsq0 : 0 ≤ Real.sqrt x.v := Real.sqrt_nonneg _
  unfold fineDensity
  nlinarith [sq_nonneg x.A, mul_le_mul hpow hsq hsq0 (by positivity)]

private theorem sched_ae {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) :
    ∀ᵐ z ∂u.χ, u.o z ∈ scheduledRanks u.ζ x.r x.A x.d u.j := by
  have := hV.finite
  have hS := scheduledRanks_measurable (ζ := u.ζ) x.r x.A x.d u.j
  have hsch : u.χ.map u.o ≤ volume.restrict (scheduledRanks u.ζ x.r x.A x.d u.j) := hV.scheduled
  exact ae_of_ae_map hV.growth.rankMeas.aemeasurable
    ((ae_restrict_mem hS).filter_mono (ae_mono hsch))

private theorem zeta_mass_le {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) : u.ζ.real univ ≤ 1 := by
  have := hV.finite
  have := freeMeasure_fin x.D
  obtain ⟨b, hcap⟩ := hV.caps
  have hζfree : u.ζ ≤ freeMeasure x.D :=
    hcap.sub.trans (x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self)
  have h1 := ENNReal.toReal_mono (measure_ne_top (freeMeasure x.D) univ)
    ((Measure.le_iff'.mp hζfree) univ)
  have h2 : u.ζ.real univ ≤ (freeMeasure x.D).real univ := h1
  linarith [freeMeasure_real_univ_reserve x.D, x.D.floorRange.1]

private theorem rank_window {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) (w : History.Word)
    (hw : w.length ≤ x.d) (b : Bool) :
    ∀ᵐ z ∂u.χ, u.o z + upperChoiceShift x.r x.A w.length b ∈ Ioo 0 (u.ζ.real univ) := by
  have hA16 : (16:ℝ) ≤ x.A := x.geometry.1
  have hA : 0 < x.A := by linarith
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  filter_upwards [sched_ae u hV] with z hz
  have hz' : u.o z ∈ Ioo 0 (u.ζ.real univ - 2 * upperRankShift x.r x.A x.d) := hz.1
  have hmem := upperChoiceShift_mem hr hA hw b
  exact ⟨by linarith [hmem.1, hz'.1], by linarith [hmem.2, hz'.2]⟩

private theorem lo_le_hi {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) (w : History.Word)
    (hw : w.length ≤ x.d) :
    ∀ᵐ z ∂u.χ, u.lo w z ≤ u.hi w z := by
  have := hV.finite
  have hA16 : (16:ℝ) ≤ x.A := x.geometry.1
  have hA : 0 < x.A := by linarith
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hU : upperChoiceShift x.r x.A w.length false ≤ upperChoiceShift x.r x.A w.length true := by
    have e1 : upperChoiceShift x.r x.A w.length false = upperRankShift x.r x.A w.length := by
      simp [upperChoiceShift]
    have e2 : upperChoiceShift x.r x.A w.length true = 2 * upperRankShift x.r x.A w.length := by
      simp [upperChoiceShift]
    have := upperRankShift_pos hr hA w.length
    rw [e1, e2]
    linarith
  filter_upwards [rank_window u hV w hw false, rank_window u hV w hw true] with z h0 h1
  have hm0 : u.o z + upperChoiceShift x.r x.A w.length false ∈ Iic (u.ζ.real univ) :=
    Set.mem_Iic.2 h0.2.le
  have hm1 : u.o z + upperChoiceShift x.r x.A w.length true ∈ Iic (u.ζ.real univ) :=
    Set.mem_Iic.2 h1.2.le
  exact quantile_monoOn hm0 hm1 (by linarith [hU])

private theorem chi_mass_le {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) : u.χ.real univ ≤ 1 := by
  have := hV.finite
  have hm1 := zeta_mass_le u hV
  have hA16 : (16:ℝ) ≤ x.A := x.geometry.1
  have hA : 0 < x.A := by linarith
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hL : 0 < 2 * upperRankShift x.r x.A x.d := by
    have := upperRankShift_pos hr hA x.d
    linarith
  have h1 := (Measure.le_iff'.mp hV.scheduled) univ
  unfold scheduledRankLaw at h1
  rw [Measure.restrict_apply_univ, Measure.map_apply hV.growth.rankMeas MeasurableSet.univ,
    preimage_univ] at h1
  have hsub : scheduledRanks u.ζ x.r x.A x.d u.j ⊆ Ioo 0 (u.ζ.real univ) := by
    intro t ht
    have ht' : t ∈ Ioo 0 (u.ζ.real univ - 2 * upperRankShift x.r x.A x.d) := ht.1
    exact ⟨ht'.1, by linarith [ht'.2]⟩
  have h2 := measure_mono (μ := volume) hsub
  rw [Real.volume_Ioo, sub_zero] at h2
  have h3 : u.χ univ ≤ ENNReal.ofReal 1 :=
    h1.trans (h2.trans (ENNReal.ofReal_le_ofReal hm1))
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one h3

private theorem hi_endpoint {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) (w : History.Word)
    (hw : w.length ≤ x.d) :
    Moving.Endpoint u.χ (u.hi w) (1 + 4 * x.A ^ 2) := by
  have := hV.finite
  have := hV.listFinite
  have hx : Measurable u.o := hV.growth.rankMeas
  have hhi : Measurable (u.hi w) := (rankMark_measurable u.ζ _).comp hx
  have hwin := rank_window u hV w hw true
  obtain ⟨b, hcap⟩ := hV.caps
  have hζK : u.ζ ≤ ENNReal.ofReal (fineDensity x.A x.v) • levelLength :=
    hcap.sub.trans x.geometry.2.2.2.2.1
  have hmarg : u.χ.map (u.hi w) ≤ u.ζ := rankMark_list_marginal hx hV.growth.rankDom hwin
  refine Or.inr ⟨hhi, ?_⟩
  refine ⟨(measurable_subtype_coe.comp hhi).aemeasurable, chi_mass_le u hV, by positivity, ?_⟩
  have hcomp : u.χ.map (fun z => ((u.hi w z : Level) : ℝ))
      = (u.χ.map (u.hi w)).map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe hhi]
    rfl
  rw [hcomp]
  have h1 := Measure.map_mono hζK measurable_subtype_coe
  rw [Measure.map_smul _ measurable_subtype_coe.aemeasurable, levelLength_map] at h1
  have h2 : ENNReal.ofReal (fineDensity x.A x.v) • volume.restrict (Icc (0:ℝ) 1)
      = ENNReal.ofReal (fineDensity x.A x.v) • volume.restrict (Ioc (0:ℝ) 1) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hKR := fine_le x
  have h3 : ENNReal.ofReal (fineDensity x.A x.v) • volume.restrict (Ioc (0:ℝ) 1)
      ≤ ENNReal.ofReal (1 + 4 * x.A ^ 2) • volume.restrict (Ioc (0:ℝ) 1) := by
    refine Measure.le_iff'.2 fun t => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hKR) (by positivity)
  exact ((Measure.map_mono hmarg measurable_subtype_coe).trans h1).trans (h2.le.trans h3)

private theorem later_of {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (hV : u.Valid) (f : ShortFrame x)
    (w : History.Word) (hw : w.length ≤ x.d) (a k : ℕ) (hak : a ≤ k) (hkA : (k:ℝ) ≤ x.A)
    (hβ : x.D.β ^ 2 ≤ (k:ℝ)) (hrank : x.rankCost k) (hW : u.Weighted f w a) :
    u.Later f w k := by
  intro l r
  obtain ⟨hWt, hWm⟩ := hW
  have := hV.finite
  have := hV.listFinite
  have hA16 : (16:ℝ) ≤ x.A := x.geometry.1
  have hA : 0 < x.A := by linarith
  have hr : 0 < x.r := SKSharp.radius_pos x.D.positiveSize
  have hr1 : x.r ≤ 1 := SKSharp.radius_le x.D.positiveSize
  have hN : 2 ≤ x.D.N := by
    rw [f.size]
    have := f.hm
    omega
  have hν : x.future ≤ freeMeasure x.D := Measure.restrict_le_self
  have hχ := chi_mass_le u hV
  have := freeMeasure_fin x.D
  have hL : (ShortRun.upperClock f).measure.real univ ≤ 1 :=
    SKSharp.Heat.Sites.placementClock_mass x.D f.hc x.geometry.2.2.1
  have hR : (1:ℝ) ≤ 1 + 4 * x.A ^ 2 := by nlinarith [sq_nonneg x.A]
  have hε : (0:ℝ) < x.r ^ 12 := pow_pos hr 12
  have hk : ∀ᵐ z ∂u.χ, u.lo w z ≤ u.hi w z ∧
      StronglyMeasurable[SKSharp.Path.past x.D (u.lo w z)] (u.side f w z) :=
    (lo_le_hi u hV w hw).and hWm
  have hEnd := hi_endpoint u hV w hw
  have hEl : Moving.Endpoint u.χ (fun _ => l) (1 + 4 * x.A ^ 2) := Or.inl ⟨l, rfl⟩
  have hEr : Moving.Endpoint u.χ (fun _ => r) (1 + 4 * x.A ^ 2) := Or.inl ⟨r, rfl⟩
  have N1 := Moving.forecastDiff_cost hN f.ht.1 hν hWt hχ hL hR hε hEl hEr hk
  have N2 := Moving.forecastDiff_cost hN f.ht.1 hν hWt hχ hL hR hε hEnd hEr hk

  have hβpos : 0 < x.D.β := x.D.positiveBeta
  have hMeq : x.M = x.D.β ^ 2 * x.A / x.r ^ 3 :=
    physical_clockMass (D := x.D) (n := x.D.N) x.D.positiveSize rfl
  have hMpos : 0 < x.M := by
    rw [hMeq]
    exact div_pos (mul_pos (pow_pos hβpos 2) hA) (pow_pos hr 3)
  have hMr : x.M * x.r ^ 3 = x.D.β ^ 2 * x.A := by
    rw [hMeq, div_mul_cancel₀ _ (pow_ne_zero 3 hr.ne')]
  have hbA : x.D.β ^ 2 ≤ x.A := hβ.trans hkA
  have hB := hrank.2
  have hMB : x.M * (∫ q, Moving.scoreRate x.D q ∂x.future) ≤ x.A ^ 4 := by
    have h1 : (∫ q, Moving.scoreRate x.D q ∂x.future) * x.M ≤ (k:ℝ) * x.A ^ 3 :=
      (le_div_iff₀ hMpos).1 hB
    have h2 : (k:ℝ) * x.A ^ 3 ≤ x.A * x.A ^ 3 :=
      mul_le_mul_of_nonneg_right hkA (pow_nonneg hA.le 3)
    rw [mul_comm]
    nlinarith
  have hPa0 : 0 ≤ SKSharp.Sides.price w.length a := (SKSharp.Sides.price_pos _ _).le
  have hPa : SKSharp.Sides.price w.length a ≤ SKSharp.Sides.price w.length k := by
    unfold SKSharp.Sides.price
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hak)
  have hPk1 : 1 ≤ SKSharp.Sides.price w.length k := by
    unfold SKSharp.Sides.price
    exact one_le_pow₀ (by norm_num)
  have hJ1 : 1 ≤ shortPolynomial u.j := by
    unfold shortPolynomial
    have : (0:ℝ) ≤ (u.j:ℝ) := Nat.cast_nonneg _
    exact one_le_pow₀ (by linarith)
  have bf := budget_fit (B := ∫ q, Moving.scoreRate x.D q ∂x.future) hA16 hr hr1
    (sq_nonneg _) hbA hMpos hMr hPa0 hPa hPk1 hJ1 hMB
  refine Moving.Majorant.enlarge
    (Moving.Majorant.mono (Moving.Majorant.add N1.cost N2.cost) ?_) ?_
  · filter_upwards [N1.bounded, N2.bounded] with z h1 h2
    unfold SKSharp.ShortRun.late
    simp only [mul_add]
    exact le_of_eq (integral_add (integrable_sq_mul h1.1 h1.2.2) (integrable_sq_mul h2.1 h2.2.2))
  · unfold SKSharp.ShortRun.rayPrice SKSharp.Moving.payment
    linarith [bf]

end

public theorem ShortShiftAfter : SKSharp.ShortShiftAfterStatement := by
  intro hRank Z _ s a
  have hRs := hRank s
  have hβ : ∀ᶠ k : ℕ in atTop, s.β ^ 2 ≤ (k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have ha : ∀ᶠ k : ℕ in atTop, a ≤ k := eventually_ge_atTop a
  filter_upwards [hRs, hβ, ha] with k hk hkβ hka
  filter_upwards [hk] with n hn
  intro x hxA u hV f w hw hP
  have hβx : x.D.β = s.β := x.time.2.1
  exact later_of u hV f w hw a k hka hxA (by rw [hβx]; exact hkβ) (hn x hxA f) hP.2

end SKSharp.Short.Proofs
