module
public import SX.Short.Statements.Budget
public import MovingResidual
public import PathUnrelated
public import EnergyMixedRead
public import ShortThermalTrace
public import EnergyThermalUpperHistoryData
public import EnergyThermalUpperChainAt
public import UWindowInnovation
public import UWindowBudgetEnvelope
public import LowerBudgetValid
public import LowerBudgetEnvelope
public import URankRetained

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

set_option maxHeartbeats 400000

private theorem t2 (D : Trial) (q : Level) : Measurable (Path.Y D q) :=
  (Path.Y_meas D).of_uncurry_left

private theorem t3 (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    Measurable (Path.xi D q) := (Moving.xi_meas hN hρ).of_uncurry_left

private theorem t4 (D : Trial) (q : Level) :
    Measurable (fun ω => Path.splitWeight D q ω) :=
  Measurable.of_uncurry_left (f := fun q ω => Path.oneLeaf D q 1 2 ω) (Path.oneLeaf_meas D 1 2)

private theorem jensen_read (D : Trial) (q : Level) (ω : Path.Point D) :
    Path.read D q (Path.X D q) ω ^ 2 ≤ Path.splitWeight D q ω := by
  have h := MomentBound.jensen (χ := Path.draw D q ω) (p := 2)
    (show (Path.draw D q ω).real univ ≤ 1 by rw [probReal_univ])
    (F := fun σ => Path.X D q (ω, σ)) Integrable.of_finite Integrable.of_finite
    (by norm_num)
  simp only [sq_abs] at h
  simpa [Path.splitWeight, Path.oneLeaf, Path.read, div_one, sq_abs] using h

private theorem score_sq_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    (∫ ω, Path.Y D q ω ^ 2 ∂Path.law D) ≤ 3 * replicaVariance D q := by
  have iY : Integrable (fun ω => Path.Y D q ω ^ 2) (Path.law D) :=
    Integrable.of_bound ((t2 D q).pow_const 2).aestronglyMeasurable 16 (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Path.Y_bound D q ω) 2).trans_eq (by norm_num))
  have iX : Integrable (fun ω => Path.xi D q ω ^ 2) (Path.law D) :=
    Integrable.of_bound ((t3 D hN hρ q).pow_const 2).aestronglyMeasurable 4
      (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Path.xi_bound D q ω) 2).trans_eq (by norm_num))
  have iS : Integrable (fun ω => Path.splitWeight D q ω) (Path.law D) :=
    Integrable.of_bound (t4 D q).aestronglyMeasurable 4 (.of_forall fun ω => by
      show ‖Path.oneLeaf D q 1 2 ω‖ ≤ 4
      rw [Real.norm_of_nonneg (Path.oneLeaf_nonneg D q 1 2 ω)]
      exact (Path.oneLeaf_bound D q 1 2 ω).trans_eq (by norm_num))
  have hpt : ∀ᵐ ω ∂Path.law D,
      Path.Y D q ω ^ 2 ≤ 2 * Path.splitWeight D q ω + 2 * Path.xi D q ω ^ 2 := by
    filter_upwards [Energy.read_X_eq_Y_sub_xi D hρ q] with ω hω
    have hJ := jensen_read D q ω
    have hY : Path.Y D q ω = Path.read D q (Path.X D q) ω + Path.xi D q ω := by
      rw [hω]; ring
    rw [hY]
    nlinarith [sq_nonneg (Path.read D q (Path.X D q) ω - Path.xi D q ω)]
  have iT : Integrable (fun ω => 2 * Path.splitWeight D q ω + 2 * Path.xi D q ω ^ 2)
      (Path.law D) := (iS.const_mul 2).add (iX.const_mul 2)
  have hint := integral_mono_ae iY iT hpt
  rw [integral_add (iS.const_mul 2) (iX.const_mul 2), integral_const_mul, integral_const_mul,
    Path.splitWeight_integral hN hρ q] at hint
  have hxi : (∫ ω, Path.xi D q ω ^ 2 ∂Path.law D) = SKUpper.longitudinal D q :=
    Thermal.longitudinal_eq_native D q
  have hT : physicalThermalSquare D q =
      meanCovarianceSquare D q + 2 * SKUpper.longitudinal D q :=
    (native.thermal.1 D hN hρ).2 q
  have hM := (Thermal.traceChain D hN hρ q).2.1
  have hV : 0 ≤ varianceIntegrand D q := integral_nonneg fun _ => sq_nonneg _
  have hR : replicaVariance D q = varianceIntegrand D q + physicalThermalSquare D q := rfl
  rw [hxi] at hint
  linarith

private theorem mean_bound {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {t : Z → Level} (ht : Measurable t) (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    (hdom : χ.map t ≤ freeMeasure D) {W : ℝ} (hW : 0 < W) :
    (∫ z, ∫ ω, |Path.Y D (t z) ω / W| ^ 2 ∂Path.law D ∂χ) ≤
      3 * shortFreeVariance D / W ^ 2 := by
  let G : Level → ℝ := fun q => 3 / W ^ 2 * replicaVariance D q
  have hGf : Integrable G (freeMeasure D) := (replicaVariance_integrable D hρ).const_mul _
  have hGm : Integrable G (χ.map t) := hGf.mono_measure hdom
  have hGc : Integrable (fun z => G (t z)) χ := hGm.comp_measurable ht
  have hG0 : ∀ q, 0 ≤ G q := fun q => mul_nonneg (by positivity) (replicaVariance_nonneg D q)
  have hpt : ∀ q, (∫ ω, |Path.Y D q ω / W| ^ 2 ∂Path.law D) ≤ G q := by
    intro q
    have he : (fun ω => |Path.Y D q ω / W| ^ 2) = fun ω => (1 / W ^ 2) * Path.Y D q ω ^ 2 := by
      funext ω
      rw [sq_abs, div_pow]
      ring
    rw [he, integral_const_mul]
    have h := score_sq_le D hN hρ q
    have hW2 : 0 < 1 / W ^ 2 := by positivity
    calc (1 / W ^ 2) * (∫ ω, Path.Y D q ω ^ 2 ∂Path.law D)
        ≤ (1 / W ^ 2) * (3 * replicaVariance D q) := mul_le_mul_of_nonneg_left h hW2.le
      _ = G q := by simp only [G]; ring
  calc (∫ z, ∫ ω, |Path.Y D (t z) ω / W| ^ 2 ∂Path.law D ∂χ)
      ≤ ∫ z, G (t z) ∂χ :=
        integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => by positivity) hGc
          (.of_forall fun z => hpt (t z))
    _ = ∫ q, G q ∂(χ.map t) := (integral_map ht.aemeasurable hGm.aestronglyMeasurable).symm
    _ ≤ ∫ q, G q ∂(freeMeasure D) := integral_mono_measure hdom (.of_forall hG0) hGf
    _ = 3 * shortFreeVariance D / W ^ 2 := by
      simp only [G]
      rw [integral_const_mul]
      ring

open UpperFlank BudgetScale

private theorem cdf_cont {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    Continuous (fun p : Level => cdf x.D p) := x.geometry.2.2.1.2.2.2.1

private theorem v_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.v :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le x.one) _).trans_le x.high

private theorem W_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) : 0 < x.W :=
  mul_pos (radius_pos x.D.positiveSize) (Real.rpow_pos_of_pos (zero_lt_one.trans_le x.one) _)

private theorem flank_pos {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    0 < flankFactor x.A x.v :=
  mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le x.one) _) (v_pos x)

private theorem eta_free {s : ShortScope} {n : ℕ} (x : ShortCase s n) :
    x.η₀ ≤ freeMeasure x.D :=
  x.geometry.2.2.2.2.2.1.trans Measure.restrict_le_self

private theorem cells_chi {s : ShortScope} {n : ℕ} (x : ShortCase s n) {Z : Type}
    [MeasurableSpace Z] {χ : Measure Z} {t : Z → Level} (ht : Measurable t)
    (hmap : χ.map t ≤ x.η₀) :
    ∀ᵐ z ∂χ, ∃ (τ : Measure Level) (a b : Level),
      τ ≤ fineMeasure x.O x.D x.v ∧ (∀ᵐ y ∂τ, y ∈ Icc a b) ∧
      (b:ℝ)-(a:ℝ) ≤ x.W ∧ BandCell x.D s.top x.A x.v a b ∧
      2*(x.W/flankFactor x.A x.v) < τ.real univ ∧
      t z ∈ trimmedCore τ (x.W/flankFactor x.A x.v) := by
  have : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
  have hb := baseBand_le x.O x.D s.top x.A x.i
  have : IsFiniteMeasure (baseBand x.O x.D s.top x.A x.i) :=
    isFiniteMeasure_of_le _ (hb.2.trans Measure.restrict_le_self)
  have h := Energy.short_history_admit (W_pos x) (div_pos (W_pos x) (flank_pos x)) (cdf_cont x)
    hb.1 (baseBand_ae x.O x.D s.top x.A x.i (cdf_cont x)) x.geometry.2.2.2.1
  exact ae_of_ae_map ht.aemeasurable (ae_mono hmap h)

private theorem band_chi {s : ShortScope} {n : ℕ} (x : ShortCase s n) {Z : Type}
    [MeasurableSpace Z] {χ : Measure Z} {t : Z → Level} (ht : Measurable t)
    (hmap : χ.map t ≤ x.η₀) :
    ∀ᵐ z ∂χ, t z ∈ closedBand x.D s.top x.A x.v :=
  ae_of_ae_map ht.aemeasurable (ae_mono hmap (x.geometry.2.2.2.2.2.2.1.mono fun _ h => h.1))

private theorem price_nonneg {η v : ℝ} (hη : 0 < η) (hv : 0 < v) (o : ℕ) :
    0 ≤ Energy.globalEnergyPrice η v o := by
  unfold Energy.globalEnergyPrice Energy.smallWindowEnergyPrice
  positivity

private theorem innovation_bound {s : ShortScope} {n : ℕ} (x : ShortCase s n) {Z : Type}
    [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ] {t : Z → Level}
    (ht : Measurable t) (hmap : χ.map t ≤ x.η₀) (o : ℕ)
    (hΔ : s.Cw*pressureWidth x.D ≤ UpperFlank.cutoff s.C x.A x.v ((o:ℝ)+2)) :
    MomentBound (Path.law x.D) (o+2) (Path.collect χ t (Path.innovation x.D))
      (fineDensity x.A x.v*(clockMass x.D.N x.D.β x.D.ρ)⁻¹*
        Energy.globalEnergyPrice (UpperFlank.cutoff s.C x.A x.v ((o:ℝ)+2)) x.v o) := by
  have hN : 2 ≤ x.D.N := x.time.1.symm ▸ x.size
  have hρ : 0 < x.D.ρ := x.penalty.1
  have hA := x.one
  have hv := v_pos x
  have hK : 0 ≤ fineDensity x.A x.v := by unfold fineDensity; positivity
  by_cases h0 : χ.map t = 0
  · have hχ : χ = 0 := by
      have h := congrArg (fun μ : Measure Level => μ univ) h0
      simp only [Measure.map_apply ht MeasurableSet.univ, preimage_univ,
        Measure.coe_zero, Pi.zero_apply] at h
      exact Measure.measure_univ_eq_zero.mp h
    subst hχ
    have hη := cutoff_pos (zero_lt_one.trans_le s.c) (zero_lt_one.trans_le hA) hv
      (show (0:ℝ) < (o:ℝ)+2 by positivity)
    have hM := Energy.clockMass_pos x.D hρ
    have hP := price_nonneg hη hv o
    have hc : Path.collect (0 : Measure Z) t (Path.innovation x.D) = fun _ => 0 := by
      funext ω; simp [Path.collect]
    rw [hc]
    have hE0 := mul_nonneg (mul_nonneg hK (inv_nonneg.mpr hM.le)) hP
    exact ⟨MemLp.zero, hE0, by simp; exact pow_nonneg hE0 _⟩
  have hS : ∀ᵐ p ∂(χ.map t), p ∈ closedBand x.D s.top x.A x.v :=
    ae_mono hmap (x.geometry.2.2.2.2.2.2.1.mono fun _ h => h.1)
  obtain ⟨a, b, hab, hBand, hSupp⟩ := Energy.short_closedBand_enclosure h0 (cdf_cont x) hS
  have hs : ∀ᵐ z ∂χ, t z ∈ Icc a b := ae_of_ae_map ht.aemeasurable hSupp
  have hL := length_dom_Ioc ht (hmap.trans x.geometry.2.2.2.2.1) hs
  exact band_collect_innovation hN hρ x.controls hBand hA hv x.band hab o hΔ ht hK hL

private theorem r_pow {n : ℕ} (hn : 0 < n) : radius n ^ (3/20:ℝ) = root n ^ 15 := by
  unfold root
  rw [← Real.rpow_natCast, ← Real.rpow_mul (radius_pos hn).le]
  norm_num

private theorem mass_le_one {Z : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
    {t : Z → Level} (ht : Measurable t) {D : Trial} (h : χ.map t ≤ freeMeasure D) :
    χ.real univ ≤ 1 := by
  have h1 : χ univ ≤ freeMeasure D univ := by
    have h' := Measure.le_iff'.1 h univ
    rwa [Measure.map_apply ht MeasurableSet.univ, Set.preimage_univ] at h'
  have hfu : freeMeasure D univ = ENNReal.ofReal (1 - D.s) := by
    rw [freeMeasure, QuantitativeFollowup.parisiFreeMeasure_univ]
  have h2 : χ univ ≤ ENNReal.ofReal 1 := by
    calc χ univ ≤ freeMeasure D univ := h1
      _ = ENNReal.ofReal (1 - D.s) := hfu
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith only [D.floorRange.1])
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one h2

private theorem marginal_chi {s : ShortScope} {n : ℕ} (x : ShortCase s n) {Z : Type}
    [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ] {t : Z → Level}
    (ht : Measurable t) (hmap : χ.map t ≤ x.η₀) :
    Delay.Marginal χ (fun z => (t z:ℝ)) (fineDensity x.A x.v) := by
  have hs : ∀ᵐ z ∂χ, t z ∈ Icc (⟨0, by norm_num⟩ : Level) ⟨1, by norm_num⟩ :=
    Filter.Eventually.of_forall fun z => ⟨(t z).2.1, (t z).2.2⟩
  have hL := length_dom_Ioc ht (hmap.trans x.geometry.2.2.2.2.1) hs
  have hK : 0 ≤ fineDensity x.A x.v := by
    have := v_pos x
    have := x.one
    unfold fineDensity; positivity
  exact ⟨(measurable_subtype_coe.comp ht).aemeasurable,
    mass_le_one ht (hmap.trans (eta_free x)), hK, hL⟩

set_option maxHeartbeats 1000000 in
public theorem ShortSquareData : SKSharp.ShortSquareDataStatement := by
  unfold SKSharp.ShortSquareDataStatement
  intro Z _ s a
  have hβ0 : 0 < s.β := zero_lt_one.trans s.beta
  let H := momentConstant s.top s.C
  have hH := momentConstant_pos s.top s.C
  let Z₀ := listEnvelope s.C 1
  let p₀ := listExponent s.B 0
  let C₀ := 17324*Z₀^10
  have hZ₀ : 1 ≤ Z₀ := listEnvelope_ge_one s.c le_rfl
  have hC₀Z : Z₀ ≤ C₀ := by
    have h1 : Z₀ ≤ Z₀^10 := by
      simpa only [pow_one] using pow_le_pow_right₀ hZ₀ (by decide : (1:ℕ) ≤ 10)
    have h2 : Z₀^10 ≤ C₀ := le_mul_of_one_le_left (by positivity) (by norm_num)
    exact h1.trans h2
  have hC₀ : 1 ≤ C₀ := hZ₀.trans hC₀Z
  let B₀ := max 1 (H*75^7)
  have hB₀ : 1 ≤ B₀ := le_max_left _ _
  let p := 10*p₀
  have hB4 : 1 ≤ 16*B₀^4 := by nlinarith [one_le_pow₀ (n := 4) hB₀]
  filter_upwards [eventually_ge_atTop (3*a)] with k hk
  filter_upwards [eventually_ge_atTop 2, trial_chain_windows_at s.beta s.interior s.c s.q s.B,
    list_order_eventually,
    budgetEnvelope_eventually (J := 2) (D := 1) (A := 12) (C := C₀) (B₀ := B₀) (c := s.β^2)
      (by norm_num) (by norm_num) hC₀ hB₀ (pow_pos hβ0 2) p 21,
    polylog_to_root (A := 125*C₀) (by linarith) (p+6),
    polylog_to_root (A := 10) (by norm_num) 4,
    polylog_to_root (A := 16*B₀^4) hB4 84,
    polylog_to_root (A := 2) (by norm_num) 0,
    polylog_to_root (A := C₀) hC₀ p,
    root_small_multiple (A := 73) (p := 3) (by norm_num)]
    with n hn hnChain hnOrder hnEnv e1 e2 e3 e4 e5 e6
  intro x _hkA hglob
  unfold ShortCase.SquareData
  intro χ _ t ht hmap
  have hn₀ : 0 < n := by omega
  have hN : x.O.N = n := x.time.1
  have hDN : x.D.N = n := hN
  have hβD : x.D.β = s.β := x.time.2.1
  have hρO : x.O.ρ = x.ρ := x.time.2.2.1
  have hr0 := radius_pos hn₀
  have hrn : x.r = radius n := by show radius x.O.N = radius n; rw [hN]
  have hA1 : 1 ≤ x.A := x.one
  have hAle : x.A ≤ ell n ^ s.B := x.poly
  have hv : x.A^(-(501/500:ℝ)) ≤ x.v := x.high
  have hv1 : x.v ≤ 1 := x.band
  have hv0 := v_pos x
  have hρD : 0 < x.D.ρ := x.penalty.1
  have hN2 : 2 ≤ x.D.N := hDN.symm ▸ hn

  have hnChain' := hnChain
  rw [← hN] at hnChain'
  have hAle' : x.O.ρ/hardStart x.O.N ≤ ell x.O.N ^ s.B := by
    have h := x.poly
    rw [hN] at h ⊢
    exact h
  have hC := hnChain' x.O.ρ (by rw [hN, hρO]; exact x.hρ) (by rw [hρO]; exact x.ht) x.O
    (by rw [hN, hρO]; exact x.time) x.ordinary x.μ x.penalty
    (s.Cw*pressureWidth x.D) x.controls (by rw [hN]; exact x.delta) hAle' x.v hv hv1
  obtain ⟨hWr', _hW1, hHead0, hCut, hChain⟩ := hC
  have hWr : radius n ≤ x.W := (congrArg radius hN).symm.trans_le hWr'
  rw [hN] at hHead0
  have hn₀' : 0 < x.O.N := by omega
  have hF0 := flank_pos x
  have hK0 : 0 < fineDensity x.A x.v := by unfold fineDensity; positivity
  have hLocal : ∀ᵐ z ∂χ, ∀ q : ℕ, 2 ≤ q →
      MomentBound (Path.law x.D) q (fun ω => Path.Y x.D (t z) ω / x.W) (H*(q:ℝ)^7) ∧
        Path.replicaMoment x.D (t z) x.W q ≤ (H*(q:ℝ)^7)^q := by
    filter_upwards [cells_chi x ht hmap] with z hz
    obtain ⟨ζ, a', b', hζ, hs, hLen, hBand', hTrim, hCore⟩ := hz
    have : IsFiniteMeasure (freeMeasure x.D) := freeMeasure_finite_reserve x.D
    have : IsFiniteMeasure ζ := isFiniteMeasure_of_le _ (hζ.trans (fineMeasure_free _ _ _))
    obtain ⟨d', hc, hClock, hPrice⟩ := hChain hζ hs hLen hBand' hTrim
    exact fun q hq => ChainCell.normalized_moments hn₀' hc hWr' hK0 hF0 hClock hPrice hCore q hq

  let m := order n
  let ℓ := ell n
  have hℓ : 1 ≤ ℓ := ell_ge_one hn₀
  have hℓ0 : 0 ≤ ℓ := zero_le_one.trans hℓ
  let B := B₀*ℓ^21
  obtain ⟨_, _, hScore, hHigh⟩ := orderEnvelope (j := 1) (d := 0) (J := 2) (D := 1) hn₀
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [Nat.cast_zero, zero_add, one_mul]; exact Real.one_le_rpow hℓ (by norm_num))
  have hCoarse (q : ℕ) (hq : (q:ℝ) ≤ 75*ℓ^3) : H*(q:ℝ)^7 ≤ B := by
    calc H*(q:ℝ)^7 ≤ H*(75*ℓ^3)^7 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 7) hH.le
      _ = (H*75^7)*ℓ^21 := by ring
      _ ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hℓ0 _)
  have hℓ3 : 0 ≤ ℓ^3 := pow_nonneg hℓ0 3
  have hScoreB := hCoarse _ (hScore.trans (by linarith only [hℓ3]))
  have hHighB := hCoarse _ (hHigh.trans (by linarith only [hℓ3]))
  have h2H : 2 ≤ (2*1+BudgetScale.cutoff n)*(m+1) := by
    calc 2 ≤ 2*1+BudgetScale.cutoff n := by omega
      _ ≤ (2*1+BudgetScale.cutoff n)*(m+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hScoreL : ∀ᵐ z ∂χ, MomentBound (Path.law x.D) (2*((1+1)*(2*m+2)))
      (fun ω => Path.Y x.D (t z) ω / x.W) B :=
    hLocal.mono fun z hz => (hz _ (by omega)).1.enlarge hScoreB
  have hPairL : ∀ᵐ z ∂χ, Path.replicaMoment x.D (t z) x.W (2*((1+1)*(2*m+2))) ≤
      B^(2*((1+1)*(2*m+2))) :=
    hLocal.mono fun z hz => (hz _ (by omega)).2.trans
      (pow_le_pow_left₀ (hz _ (by omega)).1.nonneg hScoreB _)
  have hHighL : ∀ᵐ z ∂χ, MomentBound (Path.law x.D) ((2*1+BudgetScale.cutoff n)*(m+1))
      (fun ω => Path.Y x.D (t z) ω / x.W) B :=
    hLocal.mono fun z hz => (hz _ h2H).1.enlarge hHighB

  have hmapF : χ.map t ≤ freeMeasure x.D := hmap.trans (eta_free x)
  have hMarg := marginal_chi x ht hmap
  have hDom : χ.map t ≤ ENNReal.ofReal 1 • freeMeasure x.D := by
    rw [ENNReal.ofReal_one, one_smul]; exact hmapF

  have hk2 : (1:ℝ) ≤ ((2*m:ℕ):ℝ)+2 := by
    linarith only [Nat.cast_nonneg (α := ℝ) (2*m)]
  have hΔc := (hCut _ hk2 (by rw [hN]; exact hnOrder)).2
  have hInn := innovation_bound x ht hmap (2*m) hΔc
  set E := fineDensity x.A x.v*(clockMass x.D.N x.D.β x.D.ρ)⁻¹*
    Energy.globalEnergyPrice (UpperFlank.cutoff s.C x.A x.v (((2*m:ℕ):ℝ)+2)) x.v (2*m) with hEdef
  obtain ⟨hZ, hZK, _, hZL, hZV, hZη⟩ := listEnvelope_bounds (S := 1) (U := 1) (p := 0) hn₀ s.c
    le_rfl hA1 hAle hv hv1 zero_le_one (by simp)
  have hη := cutoff_pos (zero_lt_one.trans_le s.c) (zero_lt_one.trans_le hA1) hv0
    (zero_lt_one.trans_le hk2)
  have hAD : x.D.ρ/hardStart n = x.A := by
    show x.D.ρ/hardStart n = x.D.ρ/hardStart x.D.N
    rw [hDN]
  have hM : s.β^2/(radius n)^3 ≤ clockMass x.D.N x.D.β x.D.ρ := by
    rw [physical_clockMass hn₀ hDN, hβD, hAD]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (sq_nonneg _) hA1)
      (pow_nonneg hr0.le _)
  have hM' : (clockMass x.D.N x.D.β x.D.ρ)⁻¹ ≤ (radius n)^3 := by
    have hu : 1/(radius n)^3 ≤ clockMass x.D.N x.D.β x.D.ρ :=
      (div_le_div_of_nonneg_right (one_le_pow₀ s.beta.le) (pow_nonneg hr0.le _)).trans hM
    exact (inv_anti₀ (one_div_pos.mpr (pow_pos hr0 _)) hu).trans_eq (by rw [one_div, inv_inv])
  have hGlobal := globalPrice_le hη hv0 hZ hZη hZV (2*m) hZK
  have hZL' : fineDensity x.A x.v ≤ Z₀*ℓ^p₀ := by simpa only [one_mul] using hZL
  have hBig : Z₀*ℓ^p₀ ≤ C₀*ℓ^p := mul_le_mul hC₀Z (pow_le_pow_right₀ hℓ (by omega))
    (pow_nonneg hℓ0 _) (zero_le_one.trans hC₀)
  have hEC : E ≤ C₀*ℓ^p*(radius n)^3 := by
    have hG0 := price_nonneg hη hv0 (2*m)
    calc E ≤ (Z₀*ℓ^p₀)*(radius n)^3*(17324*(Z₀*ℓ^p₀)^9) :=
          mul_le_mul (mul_le_mul hZL' hM'
            (inv_nonneg.mpr (Energy.clockMass_pos x.D hρD).le) (by positivity))
            hGlobal hG0 (by positivity)
      _ = C₀*ℓ^p*(radius n)^3 := by
          simp only [C₀, p]
          rw [Nat.mul_comm 10 p₀, pow_mul]
          ring

  have hEnv := hnEnv 1 0 (by norm_num)
    (by rw [Nat.cast_zero, zero_add, one_mul]; exact Real.one_le_rpow hℓ (by norm_num))
    x.W (fineDensity x.A x.v) x.v 1 E (3*shortFreeVariance x.D/x.W^2) hWr hK0.le hv0
    zero_le_one hInn.nonneg (hZL'.trans hBig) (hZV.trans hBig) (hZ.trans hBig) hEC
  dsimp only at hEnv
  obtain ⟨hB1, hvt, hc0, hp', -, -⟩ := hEnv
  have ht0 := root_pos hn₀
  have ht1 := root_le hn₀
  have hWt : root n ^ 100 ≤ x.W := by rw [root_pow]; exact hWr
  have hMc : s.β^2/(root n)^300 ≤ clockMass x.D.N x.D.β x.D.ρ := by
    rw [show (root n)^300 = (radius n)^3 by rw [← root_pow n]; ring]
    exact hM
  have hBandχ := band_chi x ht hmap
  have hHead : ∀ᵐ z ∂χ, (t z:ℝ) + root n ^ 50 ≤ 1 := by
    filter_upwards [hBandχ] with z hz
    have h1 : (t z:ℝ) + x.A^(-(13/25:ℝ)) ≤ s.top := hz.2
    have h2 := Real.rpow_nonneg (zero_le_one.trans hA1) (-(13/25:ℝ))
    rw [root_sqrt]
    linarith only [h1, h2, hHead0]
  have hCDF : ∀ᵐ z ∂χ, x.v ≤ cdf x.D (t z) := hBandχ.mono fun z hz => hz.1.1
  have hMean := mean_bound ht x.D hN2 hρD hmapF (W_pos x)
  have hV := balanced_valid (D := x.D) (χ := χ) (f := t) (t := root n) (W := x.W)
    (L := fineDensity x.A x.v) (B := B) (v := x.v) (K := 1) (E := E)
    (R := 3*shortFreeVariance x.D/x.W^2) (c := s.β^2) (m := m) (j := 1)
    (l := BudgetScale.cutoff n) hN2 hρD ht ht0 hB1 hWt hvt (pow_pos hβ0 2) hMc hc0 hp' hHead
    hCDF (by decide) hMarg zero_le_one hDom hInn hScoreL hPairL hHighL hMean

  have hK1 : (1:ℝ) ≤ (root n)⁻¹ := by
    have := e4; simp only [pow_zero, mul_one] at this; linarith only [this]
  have hJ : ((1:ℕ):ℝ) + 1 ≤ (root n)⁻¹ := by
    have := e4; simp only [pow_zero, mul_one] at this; norm_num; linarith only [this]
  have hE' : E ≤ root n ^ 299 := by
    refine hEC.trans ((mul_le_mul_of_nonneg_right e5 (pow_nonneg hr0.le 3)).trans_eq ?_)
    rw [← root_pow n, show (root n ^ 100) ^ 3 = root n * root n ^ 299 by ring, ← mul_assoc,
      inv_mul_cancel₀ ht0.ne', one_mul]
  have hX : (((2*m:ℕ):ℝ)+1)^3*fineDensity x.A x.v ≤ (root n)⁻¹ := by
    calc (((2*m:ℕ):ℝ)+1)^3*fineDensity x.A x.v ≤ (5*ℓ^2)^3*(C₀*ℓ^p) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) (order_cast_bound hn₀) _)
            (hZL'.trans hBig) hK0.le (by positivity)
      _ = (125*C₀)*ℓ^(p+6) := by rw [pow_add]; ring
      _ ≤ _ := e1
  have hM2 : 1 + ((m:ℝ) + 1)^2 ≤ (root n)⁻¹ := by
    have hOrd2 := (order_bounds hn₀).2
    have hℓ2 : (1:ℝ) ≤ ℓ^2 := one_le_pow₀ hℓ
    have h1 : (m:ℝ) + 1 ≤ 3*ℓ^2 := by linarith only [hOrd2, hℓ2]
    have h2 : ((m:ℝ) + 1)^2 ≤ (3*ℓ^2)^2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (1:ℝ) ≤ ℓ^4 := one_le_pow₀ hℓ
    have h5 : (3*ℓ^2)^2 = 9*ℓ^4 := by ring
    have h4 : 1 + ((m:ℝ) + 1)^2 ≤ 10*ℓ^4 := by linarith only [h2, h5, h3]
    exact h4.trans e2
  have hP : (2*B)^(2*1+2) ≤ (root n)⁻¹ := by
    have h : (2*B)^(2*1+2) = 16*B₀^4*ℓ^84 := by simp only [B]; ring
    rw [h]; exact e3
  have hLoss := loss_bound (R := 3*shortFreeVariance x.D/x.W^2) ht0 ht1 hWt hK0.le hB1 hvt
    zero_le_one hK1 hInn.nonneg hE' m 1 (BudgetScale.cutoff n) hJ hX hM2 hP (cutoff_decay hn₀)
  dsimp only at hLoss
  refine ⟨_, hV, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · show root n ^ 50 = Real.sqrt x.r
    rw [hrn, root_sqrt]
  · show x.W^2 * (3*shortFreeVariance x.D/x.W^2) ≤ (k:ℝ)*x.star^2
    have hW2 : x.W^2 ≠ 0 := (pow_pos (W_pos x) 2).ne'
    rw [mul_div_cancel₀ _ hW2]
    have hg := hglob.2
    have hka : (3*(a:ℝ)) ≤ k := by exact_mod_cast hk
    have hs2 : 0 ≤ x.star^2 := sq_nonneg _
    nlinarith only [hg, hka, hs2]
  · rw [hrn, r_pow hn₀]
    refine hLoss.trans ?_
    have h := mul_le_mul_of_nonneg_right e6 (pow_nonneg ht0.le 15)
    calc 73*root n^18 = 73*root n^3*root n^15 := by ring
      _ ≤ 1*root n^15 := h
      _ = root n^15 := one_mul _

end SKSharp.Short.Proofs
