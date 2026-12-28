module
public import SX.Long.Statements.SpineThermal
import UShortLinearPin
import UNearMaskReceipts
import SKUpper.Geometry.Cuts

namespace SKSharp.Long.Proofs

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open UpperFlank
open scoped ENNReal

noncomputable section

private instance finiteFree (D : Trial) : IsFiniteMeasure (freeMeasure D) :=
  parisiFreeMeasure_finite D.profile.val D.s

private instance probabilityPhysical (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem one_le_logSize (n : ℕ) : 1 ≤ logSize n := by
  unfold logSize
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith only [Real.log_nonneg (show (1 : ℝ) ≤ 2 + n by linarith)]

private theorem log_floor_le (D : Trial) {β : ℝ} (hβ : 1 < β) (hN : 2 ≤ D.N)
    (hfloor : D.s = scheduledFloor D.N β) :
    -Real.log D.s ≤ (1 + Real.log β) * logSize D.N := by
  have hn : (0 : ℝ) < D.N := by exact_mod_cast (show 0 < D.N by omega)
  have hβpos := zero_lt_one.trans hβ
  have hlog : -Real.log D.s = Real.log β + (4 / 25 : ℝ) * Real.log D.N := by
    rw [hfloor, scheduledFloor, scheduledTilt,
      Real.log_div (Real.rpow_pos_of_pos hn _).ne' hβpos.ne', Real.log_rpow hn]
    ring
  have hlogN : Real.log D.N ≤ logSize D.N := by
    unfold logSize
    linarith only [Real.log_le_log hn (show (D.N : ℝ) ≤ 2 + D.N by linarith)]
  have hlogβ := Real.log_nonneg hβ.le
  rw [hlog]
  calc
    _ ≤ Real.log β + (4 / 25 : ℝ) * logSize D.N := by gcongr
    _ ≤ Real.log β * logSize D.N + logSize D.N :=
      add_le_add (le_mul_of_one_le_right hlogβ (one_le_logSize D.N))
        (mul_le_of_le_one_left (zero_le_one.trans (one_le_logSize D.N)) (by norm_num))
    _ = _ := by ring

private theorem free_interior (d : Row) :
    ∀ᵐ q ∂freeMeasure d.D, q ∈ physicalInterior := by
  let : NullSingletonClass (freeMeasure d.D) :=
    ⟨actualFree_atomless d.geo.clock d.geo.mass⟩
  exact SKUpper.Geometry.physicalInterior_ae _

private theorem integrable_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ}
    (hb : ∀ x, |f x| ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

private theorem square_le_of_abs {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) h 2

private theorem integral_square_bounded {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {ν : Measure α} {P : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure P]
    {F : α × Ω → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ p, |F p| ≤ B) :
    Integrable (fun z => (∫ q, F (q,z) ∂ν) ^ 2) P := by
  have hm := (hF.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  refine integrable_bounded (hm.pow_const 2) (B := (B * ν.real univ) ^ 2) fun z => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  apply square_le_of_abs
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := fun q => F (q,z))
      (.of_forall fun q => by simpa only [Real.norm_eq_abs] using hB (q,z)))

private theorem score_density_integral_le (D : Trial) (hD : MomentTrial D)
    (hInterior : ∀ᵐ q ∂freeMeasure D, q ∈ physicalInterior)
    {S t : ℝ} (hInv : (∫ q : Level, (cdf D q)⁻¹ ∂freeMeasure D) ≤ S)
    {c : Level → ℝ} (hb : ∀ q, |c q| ≤ t) :
    (∫ q, c q ^ 2 * Thermal.scoreEnergy D q ∂freeMeasure D) ≤
      (4 * t ^ 2 / clockMass D.N D.β D.ρ) * S := by
  have hM := Energy.clockMass_pos D hD.2.2.1
  have hi := (Energy.freeCDF_inv_integral D).1
  let A := 4 * t ^ 2 / clockMass D.N D.β D.ρ
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ ∫ q : Level, A * (cdf D q)⁻¹ ∂freeMeasure D := by
      refine integral_mono_of_nonneg
        (.of_forall fun q => mul_nonneg (sq_nonneg _) (Thermal.scoreEnergy_nonneg D q))
        (hi.const_mul A) ?_
      filter_upwards [Measure.support_mem_ae (μ := freeMeasure D), hInterior] with q hq hqi
      have ha := Thermal.cdf_positive D q
      have hs := band_slope_bound D hD hq hqi
      calc
        c q ^ 2 * Thermal.scoreEnergy D q ≤ t ^ 2 * Thermal.scoreEnergy D q :=
          mul_le_mul_of_nonneg_right (square_le_of_abs (hb q)) (Thermal.scoreEnergy_nonneg D q)
        _ ≤ t ^ 2 * (4 / clockMass D.N D.β D.ρ * (cdf D q)⁻¹) := by
          rw [Thermal.scoreEnergy, div_eq_mul_inv (meanHessianSquare D q)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr ha.le)) (sq_nonneg t)
        _ = A * (cdf D q)⁻¹ := by unfold A; ring
    _ = A * (∫ q : Level, (cdf D q)⁻¹ ∂freeMeasure D) := integral_const_mul _ _
    _ ≤ A * S := mul_le_mul_of_nonneg_left hInv hA

private theorem planted_square_le (D : Trial) (hD : MomentTrial D)
    (hInterior : ∀ᵐ q ∂freeMeasure D, q ∈ physicalInterior)
    {S t : ℝ} (hInv : (∫ q : Level, (cdf D q)⁻¹ ∂freeMeasure D) ≤ S)
    {c : Level → ℝ} (hc : Measurable c) (ht : 0 ≤ t) (hb : ∀ q, |c q| ≤ t) :
    Integrable (fun z => weightedPlantedScore D c z ^ 2) (physicalLaw D) ∧
    (∫ z, weightedPlantedScore D c z ^ 2 ∂physicalLaw D) ≤
      16 * t ^ 2 * S / clockMass D.N D.β D.ρ := by
  let ν := freeMeasure D
  let P := physicalLaw D
  let G := weightedPlantedScore D c
  let F (p : Level × Sample D) := c p.1 * rawPlanted D p.1 p.2
  have hN := hD.1
  have hρ := hD.2.2.1
  have hF : Measurable F := (hc.comp measurable_fst).mul (rawPlanted_joint D)
  have hFb (p : Level × Sample D) : |F p| ≤ t * 4 := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (hb p.1) (rawPlanted_bound D p.1 p.2) (abs_nonneg _) ht
  have hFI : Integrable F (ν.prod P) := integrable_bounded hF hFb
  have hGm : Measurable G := (hF.stronglyMeasurable.integral_prod_left' (μ := ν)).measurable
  have hG0 : (∫ z, G z ∂P) = 0 := by
    change (∫ z, ∫ q, c q * rawPlanted D q z ∂ν ∂P) = 0
    rw [← integral_integral_swap (f := fun q z => c q * rawPlanted D q z) hFI]
    change (∫ q, ∫ z, c q * rawPlanted D q z ∂physicalLaw D ∂ν) = 0
    simp_rw [integral_const_mul, rawPlanted_mean D hN hρ, mul_zero]
    simp
  have hScore : Measurable (Thermal.freeScore D c) :=
    measurable_vectorMeasureWeightedOverlapScore D.profile.val D.s D.β (oldTime D)
      (oldTimeBound D) c hc
  have hV : variance G P ≤ 4 * (∫ q, c q ^ 2 * Thermal.scoreEnergy D q ∂ν) := by
    change variance (weightedPlantedScore D c) P ≤ _
    rw [Thermal.weightedPlantedScore_affine D hN hρ (integrable_bounded hc hb),
      variance_sub_const (hScore.const_mul 2).aestronglyMeasurable, variance_const_mul]
    simpa only [show (2 : ℝ)^2 = 4 by norm_num] using
      mul_le_mul_of_nonneg_left (Thermal.freeScore_variance D hN hρ hc ht hb)
        (by norm_num : (0 : ℝ) ≤ 4)
  refine ⟨integral_square_bounded (ν := ν) (P := P) hF hFb, ?_⟩
  change (∫ z, G z ^ 2 ∂P) ≤ _
  have hEq : variance G P = ∫ z, G z ^ 2 ∂P := by
    rw [variance_eq_integral hGm.aemeasurable, hG0]
    simp
  rw [← hEq]
  calc
    _ ≤ 4 * (∫ q, c q ^ 2 * Thermal.scoreEnergy D q ∂ν) := hV
    _ ≤ 4 * ((4 * t ^ 2 / clockMass D.N D.β D.ρ) * S) :=
      mul_le_mul_of_nonneg_left (score_density_integral_le D hD hInterior hInv hb) (by norm_num)
    _ = _ := by ring

private theorem weighted_cauchy_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {a u : α → ℝ} (ha : Measurable a) (hu : Measurable u) (hp : ∀ q, 0 < a q)
    (hi : Integrable (fun q => (a q)⁻¹) ν)
    (hW : Integrable (fun q => a q * u q ^ 2) ν) :
    (∫ q, u q ∂ν) ^ 2 ≤ (∫ q, (a q)⁻¹ ∂ν) * (∫ q, a q * u q ^ 2 ∂ν) := by
  let f q := (Real.sqrt (a q))⁻¹
  let g q := Real.sqrt (a q) * |u q|
  have hf (q) : f q ^ 2 = (a q)⁻¹ := by
    simp only [f, inv_pow, Real.sq_sqrt (hp q).le]
  have hg (q) : g q ^ 2 = a q * u q ^ 2 := by
    simp only [g, mul_pow, Real.sq_sqrt (hp q).le, sq_abs]
  have hfg (q) : f q * g q = |u q| := by
    simp only [f, g, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hp q)).ne', one_mul]
  have hfLp : MemLp f 2 ν := (memLp_two_iff_integrable_sq ha.sqrt.inv.aestronglyMeasurable).2
    (hi.congr (.of_forall fun q => (hf q).symm))
  have hgLp : MemLp g 2 ν := (memLp_two_iff_integrable_sq
    (ha.sqrt.mul hu.abs).aestronglyMeasurable).2 (hW.congr (.of_forall fun q => (hg q).symm))
  have h := Thermal.nonnegative_Cauchy hfLp hgLp
    (.of_forall fun q => inv_nonneg.mpr (Real.sqrt_nonneg (a q)))
    (.of_forall fun q => mul_nonneg (Real.sqrt_nonneg (a q)) (abs_nonneg (u q)))
  simp_rw [hf, hg, hfg] at h
  have hs := square_le_of_abs (abs_integral_le_integral_abs.trans h)
  rwa [mul_pow,
    Real.sq_sqrt (integral_nonneg fun q => inv_nonneg.mpr (hp q).le),
    Real.sq_sqrt (integral_nonneg fun q => mul_nonneg (hp q).le (sq_nonneg (u q)))] at hs

private theorem centeredScore_joint (D : Trial) :
    Measurable (fun p : Level × Sample D => centeredScore D p.1 p.2) :=
  (measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β
    (oldTime D) (oldTimeBound D)).sub
    ((measurable_uncurry_vectorSelfOverlap D.profile.val D.β
      (oldTime D) (oldTimeBound D)).div_const 2)

private theorem centeredScore_abs_le (D : Trial) (q : Level) (z : Sample D) :
    |centeredScore D q z| ≤ 2 := by
  rw [← Thermal.longitudinalResidual_eq_native D q z]
  exact Thermal.directionBound D q q z

private def residualPrefix (D : Trial) (c : Level → ℝ) (z : Sample D) :=
  ∫ q, c q * centeredScore D q z ∂freeMeasure D

private theorem residual_square_le (D : Trial) {A S t : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hInv : (∫ q : Level, (cdf D q)⁻¹ ∂freeMeasure D) ≤ S)
    (hLong : ∀ q ∈ freeSupport D, longitudinal D q ≤ A / (cdf D q) ^ 2)
    {c : Level → ℝ} (hc : Measurable c) (ht : 0 ≤ t) (hb : ∀ q, |c q| ≤ t) :
    Integrable (fun z => residualPrefix D c z ^ 2) (physicalLaw D) ∧
    (∫ z, residualPrefix D c z ^ 2 ∂physicalLaw D) ≤ A * t ^ 2 * S ^ 2 := by
  let ν := freeMeasure D
  let P := physicalLaw D
  let a (q : Level) := cdf D q
  let F (p : Level × Sample D) := c p.1 * centeredScore D p.1 p.2
  let W (p : Level × Sample D) := a p.1 * (F p) ^ 2
  have ha : Measurable a := (Paper.parisiCDF_measurable D.profile.val).comp measurable_subtype_coe
  have hp (q : Level) : 0 < a q := Thermal.cdf_positive D q
  have hI : Integrable (fun q => (a q)⁻¹) ν := (Energy.freeCDF_inv_integral D).1
  have hF : Measurable F := (hc.comp measurable_fst).mul (centeredScore_joint D)
  have hfB (p : Level × Sample D) : |F p| ≤ t * 2 := by
    unfold F
    rw [abs_mul]
    exact mul_le_mul (hb p.1) (centeredScore_abs_le D p.1 p.2) (abs_nonneg _) ht
  have hW : Measurable W := (ha.comp measurable_fst).mul (hF.pow_const 2)
  have hWb (p : Level × Sample D) : |W p| ≤ (t * 2)^2 := by
    have ha1 : a p.1 ≤ 1 := Paper.parisiCDF_le_one D.profile.val p.1
    unfold W
    rw [abs_of_nonneg (mul_nonneg (hp p.1).le (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) ha1).trans (square_le_of_abs (hfB p))
  have hWI : Integrable W (ν.prod P) := integrable_bounded hW hWb
  have hR : Integrable (fun z => residualPrefix D c z ^ 2) P :=
    integral_square_bounded (ν := ν) (P := P) hF hfB
  have hpoint (z : Sample D) : residualPrefix D c z ^ 2 ≤
      (∫ q, (a q)⁻¹ ∂ν) * (∫ q, W (q,z) ∂ν) := by
    have hz : Measurable (fun q : Level => (q,z)) := measurable_id.prodMk measurable_const
    exact weighted_cauchy_sq ha (hF.comp hz) hp hI
      (integrable_bounded (hW.comp hz) (fun q => hWb (q,z)))
  have hRow : ∀ᵐ q ∂ν, (∫ z, W (q,z) ∂P) ≤ (A * t ^ 2) * (a q)⁻¹ := by
    filter_upwards [Measure.support_mem_ae (μ := ν)] with q hq
    calc
      _ = a q * (c q ^ 2 * longitudinal D q) := by
        change (∫ z, a q * (c q * centeredScore D q z) ^ 2 ∂P) = _
        simp_rw [mul_pow, integral_const_mul]
        rfl
      _ ≤ a q * (t ^ 2 * (A / (a q)^2)) := by
        apply mul_le_mul_of_nonneg_left _ (hp q).le
        exact mul_le_mul (square_le_of_abs (hb q)) (hLong q hq)
          (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg t)
      _ = (A * t ^ 2) * (a q)⁻¹ := by field_simp [(hp q).ne']
  have hAvg : (∫ q, ∫ z, W (q,z) ∂P ∂ν) ≤ (A * t ^ 2) * S := by
    calc
      _ ≤ ∫ q, (A * t ^ 2) * (a q)⁻¹ ∂ν :=
        integral_mono_ae hWI.integral_prod_left (hI.const_mul _) hRow
      _ = (A * t ^ 2) * (∫ q, (a q)⁻¹ ∂ν) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hInv (mul_nonneg hA (sq_nonneg t))
  refine ⟨hR, ?_⟩
  calc
    _ ≤ ∫ z, (∫ q, (a q)⁻¹ ∂ν) * (∫ q, W (q,z) ∂ν) ∂P :=
      integral_mono hR (hWI.integral_prod_right.const_mul _) hpoint
    _ = (∫ q, (a q)⁻¹ ∂ν) * (∫ q, ∫ z, W (q,z) ∂P ∂ν) := by
      rw [integral_const_mul, ← integral_integral_swap (f := fun q z => W (q,z)) hWI]
    _ ≤ (∫ q, (a q)⁻¹ ∂ν) * ((A * t ^ 2) * S) :=
      mul_le_mul_of_nonneg_left hAvg (integral_nonneg fun q => inv_nonneg.mpr (hp q).le)
    _ ≤ S * ((A * t ^ 2) * S) :=
      mul_le_mul_of_nonneg_right hInv (mul_nonneg (mul_nonneg hA (sq_nonneg t)) hS)
    _ = _ := by ring

private theorem prefix_decomposition (D : Trial) {c : Level → ℝ}
    (hc : Measurable c) {t : ℝ} (ht : 0 ≤ t) (hb : ∀ q, |c q| ≤ t) :
    (fun z => ∫ q, c q * centeredSelf D q z ∂freeMeasure D) =
      fun z => weightedPlantedScore D c z - 2 * residualPrefix D c z := by
  funext z
  have hz : Measurable (fun q : Level => (q,z)) := measurable_id.prodMk measurable_const
  have hraw : Integrable (fun q => c q * rawPlanted D q z) (freeMeasure D) := by
    apply integrable_bounded (hc.mul ((rawPlanted_joint D).comp hz)) (B := t * 4)
    intro q
    change |c q * rawPlanted D q z| ≤ t * 4
    rw [abs_mul]
    exact mul_le_mul (hb q) (rawPlanted_bound D q z) (abs_nonneg _) ht
  have hres : Integrable (fun q => c q * centeredScore D q z) (freeMeasure D) := by
    apply integrable_bounded (hc.mul ((centeredScore_joint D).comp hz)) (B := t * 2)
    intro q
    change |c q * centeredScore D q z| ≤ t * 2
    rw [abs_mul]
    exact mul_le_mul (hb q) (centeredScore_abs_le D q z) (abs_nonneg _) ht
  change (∫ q, c q * centeredSelf D q z ∂freeMeasure D) =
    (∫ q, c q * rawPlanted D q z ∂freeMeasure D) -
      2 * (∫ q, c q * centeredScore D q z ∂freeMeasure D)
  rw [← integral_const_mul, ← integral_sub hraw (hres.const_mul 2)]
  refine integral_congr_ae (.of_forall fun q => ?_)
  change c q * centeredSelf D q z = c q * rawPlanted D q z - 2 * (c q * centeredScore D q z)
  have he : centeredSelf D q z = rawPlanted D q z - 2 * centeredScore D q z := by
    linarith only [rawPlanted_minus_prefix D q z]
  rw [he]
  ring

private theorem prefix_square_le (D : Trial) (hD : MomentTrial D)
    (hInterior : ∀ᵐ q ∂freeMeasure D, q ∈ physicalInterior)
    {A S t : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (hInv : (∫ q : Level, (cdf D q)⁻¹ ∂freeMeasure D) ≤ S)
    (hLong : ∀ q ∈ freeSupport D, longitudinal D q ≤ A / (cdf D q) ^ 2)
    {c : Level → ℝ} (hc : Measurable c) (ht : 0 ≤ t) (hb : ∀ q, |c q| ≤ t) :
    Integrable (fun z => (∫ q, c q * centeredSelf D q z ∂freeMeasure D) ^ 2) (physicalLaw D) ∧
    (∫ z, (∫ q, c q * centeredSelf D q z ∂freeMeasure D) ^ 2 ∂physicalLaw D) ≤
      32 * t ^ 2 * S / clockMass D.N D.β D.ρ + 8 * A * t ^ 2 * S ^ 2 := by
  let ν := freeMeasure D
  let P := physicalLaw D
  let G := weightedPlantedScore D c
  let J := residualPrefix D c
  obtain ⟨hGi, hGb⟩ := planted_square_le D hD hInterior hInv hc ht hb
  obtain ⟨hJi, hJb⟩ := residual_square_le D hA hS hInv hLong hc ht hb
  have hGm : Measurable G :=
    (((hc.comp measurable_fst).mul (rawPlanted_joint D)).stronglyMeasurable.integral_prod_left'
      (μ := ν)).measurable
  have hJm : Measurable J :=
    (((hc.comp measurable_fst).mul (centeredScore_joint D)).stronglyMeasurable.integral_prod_left'
      (μ := ν)).measurable
  let f (z : Sample D) := G z - 2 * J z
  let g (z : Sample D) := 2 * G z ^ 2 + 8 * J z ^ 2
  have hg : Integrable g P := (hGi.const_mul 2).add (hJi.const_mul 8)
  have hle (z : Sample D) : f z ^ 2 ≤ g z := by
    unfold f g
    nlinarith only [sq_nonneg (G z + 2 * J z)]
  have hf : Integrable (fun z => f z ^ 2) P :=
    hg.mono' ((hGm.sub (hJm.const_mul 2)).pow_const 2).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle z)
  have hbnd : (∫ z, f z ^ 2 ∂P) ≤ _ := calc
    _ ≤ ∫ z, g z ∂P := integral_mono hf hg hle
    _ = 2 * (∫ z, G z ^ 2 ∂P) + 8 * (∫ z, J z ^ 2 ∂P) := by
      unfold g
      rw [integral_add (hGi.const_mul 2) (hJi.const_mul 8), integral_const_mul, integral_const_mul]
    _ ≤ 2 * (16 * t ^ 2 * S / clockMass D.N D.β D.ρ) + 8 * (A * t ^ 2 * S ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hGb (by norm_num))
        (mul_le_mul_of_nonneg_left hJb (by norm_num))
    _ = 32 * t ^ 2 * S / clockMass D.N D.β D.ρ + 8 * A * t ^ 2 * S ^ 2 := by ring
  let F (z : Sample D) := ∫ q, c q * centeredSelf D q z ∂ν
  have heq : F = f := prefix_decomposition D hc ht hb
  change Integrable (fun z => F z ^ 2) P ∧ (∫ z, F z ^ 2 ∂P) ≤ _
  rw [heq]
  exact ⟨hf, hbnd⟩

private theorem absorb_prefix {L M B K t : ℝ} (hL : 1 ≤ L) (hM : 0 < M)
    (hB : 0 ≤ B) (hK : 0 ≤ K)
    (ht : Real.sqrt (32 * K + 8 * B * K ^ 2) * L ^ 2 ≤ t) :
    32 * t ^ 2 * (K * L) / M + 8 * (B * L ^ 2 / M) * t ^ 2 * (K * L) ^ 2 ≤ t ^ 4 / M := by
  let C := 32 * K + 8 * B * K ^ 2
  have hC : 0 ≤ C := by unfold C; positivity
  have hL4 : L ≤ L ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show (1 : ℕ) ≤ 4 by decide)
  have hBudget : C * L ^ 4 ≤ t ^ 2 := by
    have h := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg C) (sq_nonneg L)) ht 2
    calc
      _ = (Real.sqrt C * L ^ 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt hC]; ring
      _ ≤ _ := h
  calc
    _ = t ^ 2 * (32 * K * L + 8 * B * K ^ 2 * L ^ 4) / M := by ring
    _ ≤ t ^ 2 * (32 * K * L ^ 4 + 8 * B * K ^ 2 * L ^ 4) / M := by
      gcongr
    _ = t ^ 2 * (C * L ^ 4) / M := by unfold C; ring
    _ ≤ t ^ 2 * t ^ 2 / M := by gcongr
    _ = _ := by ring

public theorem SpineEnergy : SKSharp.Long.Spine.EnergyStatement := by
  intro _normalize β hβ _K R _hR
  have hβpos := zero_lt_one.trans hβ
  obtain ⟨T, hT, hRough⟩ := Energy.sqrtThermal_rough hβpos
  obtain ⟨B, hB, hSupport⟩ := SKSharp.native.thermal.2 β hβpos
  let K₀ := 1 + Real.log β
  let E := Real.sqrt (32 * K₀ + 8 * B * K₀ ^ 2)
  let C := 1 + T * K₀ + E
  have hK₀ : 0 ≤ K₀ := add_nonneg zero_le_one (Real.log_nonneg hβ.le)
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hT₀ : 0 ≤ T * K₀ := mul_nonneg hT.le hK₀
  have hC : 1 ≤ C := by unfold C; linarith only [hT₀, hE]
  have hTC : T * K₀ ≤ C := by unfold C; linarith only [hE]
  have hEC : E ≤ C := by unfold C; linarith only [hT₀]
  refine ⟨C, 2, hC, by norm_num, Eventually.of_forall ?_⟩
  intro n d hdβ _hdK _hdR hdN t ht _hData
  have hDβ : d.D.β = β := d.hDB.trans hdβ
  have hD : MomentTrial d.D := d.moment.1
  have hρ := hD.2.2.1
  have hM : 0 < d.M := Energy.clockMass_pos d.D hρ
  have hL : 1 ≤ d.L := one_le_logSize d.D.N
  have hL₀ : 0 ≤ d.L := zero_le_one.trans hL
  have hfloor : d.D.s = scheduledFloor d.D.N β := by simpa only [hdβ] using d.geo.floor_eq
  have hLog : -Real.log d.D.s ≤ K₀ * d.L := log_floor_le d.D hβ hD.1 hfloor
  have hInv := (Energy.freeCDF_inv_integral d.D).2.trans hLog
  have ht' : C * d.L ^ 2 ≤ t := by
    change C * logSize d.D.N ^ 2 ≤ t
    rw [hdN]
    simpa only [Real.rpow_two] using ht
  have ht₀ : 0 ≤ t := (mul_nonneg (zero_le_one.trans hC) (sq_nonneg d.L)).trans ht'
  have hτBudget : T * K₀ * d.L ^ 2 ≤ t :=
    (mul_le_mul_of_nonneg_right hTC (sq_nonneg d.L)).trans ht'
  have hPrefixBudget : E * d.L ^ 2 ≤ t :=
    (mul_le_mul_of_nonneg_right hEC (sq_nonneg d.L)).trans ht'
  refine ⟨?_, ?_, ?_⟩
  · exact Energy.integrable_sqrt (Energy.physicalThermalSquare_integrable d.D hD.1 hρ _)
      (.of_forall fun q => (Energy.physicalThermalSquare_mem d.D q).1)
  · calc
      _ ≤ T * d.L * (-Real.log d.D.s) / Real.sqrt d.M := hRough d.D hDβ hD _ le_rfl
      _ ≤ T * d.L * (K₀ * d.L) / Real.sqrt d.M :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLog (mul_nonneg hT.le hL₀))
          (Real.sqrt_nonneg _)
      _ = (T * K₀ * d.L ^ 2) / Real.sqrt d.M := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hτBudget (Real.sqrt_nonneg _)
  · intro c hc hcAE
    let w (q : Level) := max (-t) (min (c q) t)
    have hw : Measurable w := measurable_const.max (hc.min measurable_const)
    have hwb (q : Level) : |w q| ≤ t := abs_le.mpr
      ⟨le_max_left _ _, max_le ((neg_nonpos.mpr ht₀).trans ht₀) (min_le_right _ _)⟩
    have he : w =ᵐ[freeMeasure d.D] c := by
      filter_upwards [hcAE] with q hq
      exact (max_eq_right (by rw [min_eq_left (abs_le.mp hq).2]; exact (abs_le.mp hq).1)).trans
        (min_eq_left (abs_le.mp hq).2)
    have hLong (q : Level) (hq : q ∈ freeSupport d.D) :
        longitudinal d.D q ≤ (B * d.L ^ 2 / d.M) / (cdf d.D q) ^ 2 := calc
      _ ≤ longitudinal d.D q + physicalThermalSquare d.D q :=
        le_add_of_nonneg_right (Energy.physicalThermalSquare_mem d.D q).1
      _ ≤ B * d.L ^ 2 / (d.M * (cdf d.D q)^2) := (hSupport d.D hDβ hD).1 q hq
      _ = _ := by ring
    obtain ⟨hInt, hSq⟩ := prefix_square_le d.D hD (free_interior d)
      (div_nonneg (mul_nonneg hB.le (sq_nonneg d.L)) hM.le) (mul_nonneg hK₀ hL₀)
      hInv hLong hw ht₀ hwb
    have hEq : (fun z : Sample d.D => (∫ q, c q * centeredSelf d.D q z ∂freeMeasure d.D) ^ 2) =
        fun z : Sample d.D => (∫ q, w q * centeredSelf d.D q z ∂freeMeasure d.D) ^ 2 := by
      funext z
      congr 1
      exact integral_congr_ae (he.symm.mono fun q hq =>
        congrArg (fun x => x * centeredSelf d.D q z) hq)
    have hFinal := hSq.trans (absorb_prefix hL hM hB.le hK₀ hPrefixBudget)
    change Integrable (fun z => (∫ q, c q * centeredSelf d.D q z ∂freeMeasure d.D) ^ 2)
        (physicalLaw d.D) ∧
      (∫ z, (∫ q, c q * centeredSelf d.D q z ∂freeMeasure d.D) ^ 2 ∂physicalLaw d.D) ≤ t ^ 4 / d.M
    rw [hEq]
    exact ⟨hInt, hFinal⟩

end
end SKSharp.Long.Proofs
