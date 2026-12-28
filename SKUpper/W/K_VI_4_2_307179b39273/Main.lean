module
public import SKUpper.Statements.VI.PositiveMultiplierExcessParts
public import SKUpper.Native.Scalar

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open FRSB (parisiSpatialJet)
open Paper (canonicalBrownianMeasure)
open scoped Topology NNReal ENNReal

namespace SKUpper.KVI42

theorem abs_M_le (β : ℝ) (ρ : Paper.ParisiMeasure) (s : ℝ) (ω : Paper.BrownianSample) :
    |FRSB.M β ρ s ω| ≤ 1 := by
  have h := Paper.norm_parisiGradient_le_one β ρ (s, FRSB.optimalStateReal β ρ ω s)
  simpa [FRSB.M, FRSB.jetProcess, FRSB.parisiSpatialJet_one, Real.norm_eq_abs] using h

theorem integrable_bdd {f : Paper.BrownianSample → ℝ} (hf : Measurable f) (c : ℝ)
    (h : ∀ ω, |f ω| ≤ c) : Integrable f canonicalBrownianMeasure :=
  Integrable.of_bound hf.aestronglyMeasurable c (Eventually.of_forall fun ω => by
    simpa [Real.norm_eq_abs] using h ω)

theorem cov_M (β : ℝ) (hβ : β ≠ 0) (ρ : Paper.ParisiMeasure) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (hs : s ≤ 1) :
    ∫ ω, FRSB.M β ρ s ω * FRSB.M β ρ r ω ∂canonicalBrownianMeasure = FRSB.Gamma β ρ r := by
  have hM := FRSB.martingale_M β hβ ρ
  have hr1 : r.toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]; linarith
  have hs1 : s.toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]; exact hs
  let a : Icc (0:ℝ≥0) 1 := ⟨r.toNNReal, zero_le, hr1⟩
  let b : Icc (0:ℝ≥0) 1 := ⟨s.toNNReal, zero_le, hs1⟩
  have hab : a ≤ b := by
    change r.toNNReal ≤ s.toNNReal
    exact Real.toNNReal_le_toNNReal hrs
  have ha : ((a.1 : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr
  have hb : ((b.1 : ℝ≥0) : ℝ) = s := Real.coe_toNNReal s (hr.trans hrs)
  have hmr : Measurable (FRSB.M β ρ r) := FRSB.measurable_M β ρ r ⟨hr, hrs.trans hs⟩
  have hms : Measurable (FRSB.M β ρ s) := FRSB.measurable_M β ρ s ⟨hr.trans hrs, hs⟩
  have h0 := FRSB.integral_known_mul_martingaleIncrement_eq_zero hM hab
    (fun ω => FRSB.M β ρ ((a.1 : ℝ≥0) : ℝ) ω) (hM.stronglyMeasurable a)
    (by
      simp only [ha, hb]
      exact integrable_bdd (hmr.mul (hms.sub hmr)) 2 (fun ω => by
        rw [abs_mul]
        have h1 := abs_M_le β ρ r ω
        have h2 : |FRSB.M β ρ s ω - FRSB.M β ρ r ω| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [abs_M_le β ρ s ω])
        nlinarith [abs_nonneg (FRSB.M β ρ r ω), abs_nonneg (FRSB.M β ρ s ω - FRSB.M β ρ r ω)]))
  simp only [ha, hb] at h0
  have hi1 : Integrable (fun ω => FRSB.M β ρ s ω * FRSB.M β ρ r ω) canonicalBrownianMeasure :=
    integrable_bdd (hms.mul hmr) 1 (fun ω => by
      rw [abs_mul]
      nlinarith [abs_M_le β ρ r ω, abs_M_le β ρ s ω, abs_nonneg (FRSB.M β ρ r ω),
        abs_nonneg (FRSB.M β ρ s ω)])
  have hi2 : Integrable (fun ω => FRSB.M β ρ r ω ^ 2) canonicalBrownianMeasure :=
    integrable_bdd (hmr.pow_const 2) 1 (fun ω => by
      rw [abs_pow]
      nlinarith [abs_M_le β ρ r ω, abs_nonneg (FRSB.M β ρ r ω)])
  have he : (fun ω => FRSB.M β ρ r ω * (FRSB.M β ρ s ω - FRSB.M β ρ r ω)) =
      fun ω => FRSB.M β ρ s ω * FRSB.M β ρ r ω - FRSB.M β ρ r ω ^ 2 := by
    funext ω; ring
  rw [he, integral_sub hi1 hi2] at h0
  unfold FRSB.Gamma
  linarith

def cl (r : ℝ) : ℝ := max 0 (min r 1)

theorem cl_mem (r : ℝ) : cl r ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem cl_of_mem {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : cl r = r := by
  unfold cl; rw [min_eq_left hr.2, max_eq_right hr.1]

theorem continuous_cl : Continuous cl :=
  continuous_const.max (continuous_id.min continuous_const)

theorem ii_bdd {f : ℝ → ℝ} (hf : Measurable f) (c : ℝ) (hb : ∀ x, |f x| ≤ c) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (intervalIntegrable_const (c := c)).mono_fun' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

theorem abs_integral_le_bdd {f : ℝ → ℝ} (c : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ c) : |∫ r in 0..s, f r| ≤ c := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := c)
    (f := f) (fun x hx => by
      rw [Real.norm_eq_abs]
      rw [uIoc_of_le hs.1] at hx
      exact hb x ⟨hx.1.le, hx.2.trans hs.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hs.1] at h
  have hc : 0 ≤ c := (abs_nonneg _).trans (hb 0 ⟨le_rfl, zero_le_one⟩)
  nlinarith [hs.2]

theorem hasDerivWithinAt_primitive_right {f : ℝ → ℝ} (hf : Measurable f) (c : ℝ)
    (hb : ∀ x, |f x| ≤ c) {x : ℝ} (hrc : ContinuousWithinAt f (Ici x) x) (a : ℝ) :
    HasDerivWithinAt (fun u => ∫ r in a..u, f r) (f x) (Ici x) x :=
  intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi x) (ii_bdd hf c hb a x)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter (hrc.mono Ioi_subset_Ici_self)

theorem continuous_primitive_bdd {f : ℝ → ℝ} (hf : Measurable f) (c : ℝ)
    (hb : ∀ x, |f x| ≤ c) (a : ℝ) : Continuous (fun u => ∫ r in a..u, f r) :=
  intervalIntegral.continuous_primitive (fun a b => ii_bdd hf c hb a b) a

theorem swap_int (f : ℝ → Paper.BrownianSample → ℝ) (hf : Measurable (Function.uncurry f))
    (c : ℝ) (hb : ∀ r ω, |f r ω| ≤ c) {s : ℝ} (hs : 0 ≤ s) :
    ∫ ω, (∫ r in 0..s, f r ω) ∂canonicalBrownianMeasure = ∫ r in 0..s, (∫ ω, f r ω ∂canonicalBrownianMeasure) := by
  simp only [intervalIntegral.integral_of_le hs]
  have : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) s)) :=
    ⟨by simp [Measure.restrict_apply MeasurableSet.univ]⟩
  apply integral_integral_swap
  apply Integrable.of_bound (C := c)
  · exact (hf.comp measurable_swap).aestronglyMeasurable
  · exact Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact hb p.2 p.1

theorem measurable_int (f : ℝ → Paper.BrownianSample → ℝ)
    (hf : Measurable (Function.uncurry f)) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω => ∫ r in 0..s, f r ω) := by
  simp only [intervalIntegral.integral_of_le hs]
  exact (hf.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Ioc (0:ℝ) s))).measurable

theorem joint_meas (f : ℝ → Paper.BrownianSample → ℝ) (hc : ∀ ω, Continuous fun r => f r ω)
    (hm : ∀ r, Measurable (f r)) : Measurable (Function.uncurry f) :=
  measurable_uncurry_of_continuous_of_measurable hc hm

def Mc (β : ℝ) (ρ : Paper.ParisiMeasure) (r : ℝ) (ω : Paper.BrownianSample) : ℝ :=
  FRSB.M β ρ (cl r) ω

theorem abs_Mc_le (β : ℝ) (ρ : Paper.ParisiMeasure) (r : ℝ) (ω : Paper.BrownianSample) :
    |Mc β ρ r ω| ≤ 1 := abs_M_le β ρ _ ω

theorem continuous_M_time (β : ℝ) (ρ : Paper.ParisiMeasure) (ω : Paper.BrownianSample) :
    Continuous (fun r => FRSB.M β ρ r ω) :=
  (FRSB.continuous_parisiSpatialJet_succ β ρ 0).comp
    (continuous_id.prodMk (FRSB.continuous_optimalStateReal β ρ ω))

theorem continuous_Mc (β : ℝ) (ρ : Paper.ParisiMeasure) (ω : Paper.BrownianSample) :
    Continuous (fun r => Mc β ρ r ω) :=
  (continuous_M_time β ρ ω).comp continuous_cl

theorem measurable_Mc (β : ℝ) (ρ : Paper.ParisiMeasure) (r : ℝ) :
    Measurable (Mc β ρ r) := FRSB.measurable_M β ρ (cl r) (cl_mem r)

theorem measurable_Mc_joint (β : ℝ) (ρ : Paper.ParisiMeasure) :
    Measurable (Function.uncurry (Mc β ρ)) :=
  joint_meas _ (continuous_Mc β ρ) (measurable_Mc β ρ)

def Dl (μ ν : Paper.ParisiMeasure) (r : ℝ) : ℝ := Paper.parisiCDF μ r - Paper.parisiCDF ν r

theorem abs_Dl_le (μ ν : Paper.ParisiMeasure) (r : ℝ) : |Dl μ ν r| ≤ 1 := by
  simpa [Dl, Real.norm_eq_abs] using Paper.norm_parisiCDF_sub_le_one μ ν r

theorem measurable_Dl (μ ν : Paper.ParisiMeasure) : Measurable (Dl μ ν) :=
  (Paper.parisiCDF_measurable μ).sub (Paper.parisiCDF_measurable ν)

theorem Dl_rc (μ ν : Paper.ParisiMeasure) (x : ℝ) : ContinuousWithinAt (Dl μ ν) (Ici x) x :=
  (FRSB.parisiCDF_right_continuous μ x).sub (FRSB.parisiCDF_right_continuous ν x)

theorem Dl_mul_meas (μ ν : Paper.ParisiMeasure) {h : ℝ → ℝ} (hh : Continuous h) :
    Measurable (fun r => Dl μ ν r * h r) := (measurable_Dl μ ν).mul hh.measurable

theorem Dl_mul_bdd (μ ν : Paper.ParisiMeasure) {h : ℝ → ℝ} {c : ℝ} (hb : ∀ x, |h x| ≤ c) (x : ℝ) :
    |Dl μ ν x * h x| ≤ c := by
  rw [abs_mul]
  have := abs_Dl_le μ ν x
  have hc : 0 ≤ c := (abs_nonneg _).trans (hb x)
  nlinarith [abs_nonneg (Dl μ ν x), abs_nonneg (h x), hb x]

theorem Dl_mul_deriv (μ ν : Paper.ParisiMeasure) {h : ℝ → ℝ} (hh : Continuous h) {c : ℝ}
    (hb : ∀ x, |h x| ≤ c) (a x : ℝ) :
    HasDerivWithinAt (fun u => ∫ r in a..u, Dl μ ν r * h r) (Dl μ ν x * h x) (Ici x) x :=
  hasDerivWithinAt_primitive_right (Dl_mul_meas μ ν hh) c (Dl_mul_bdd μ ν hb)
    ((Dl_rc μ ν x).mul hh.continuousWithinAt) a

theorem P_deriv (μ ν : Paper.ParisiMeasure) (x : ℝ) :
    HasDerivWithinAt (scalarCDFPrimitive μ ν) (-Dl μ ν x) (Ici x) x :=
  FRSB.parisiCDF_tail_hasDerivWithinAt μ ν x

theorem continuous_P (μ ν : Paper.ParisiMeasure) : Continuous (scalarCDFPrimitive μ ν) := by
  have h : scalarCDFPrimitive μ ν = fun x => -∫ r in (1:ℝ)..x, Dl μ ν r := by
    funext x
    unfold scalarCDFPrimitive Dl
    rw [intervalIntegral.integral_symm]
  rw [h]
  exact (continuous_primitive_bdd (measurable_Dl μ ν) 1 (abs_Dl_le μ ν) 1).neg

theorem abs_P_le (μ ν : Paper.ParisiMeasure) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |scalarCDFPrimitive μ ν x| ≤ 1 := by
  unfold scalarCDFPrimitive
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := 1) (C := 1)
    (f := Dl μ ν) (fun y _ => by rw [Real.norm_eq_abs]; exact abs_Dl_le μ ν y)
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2] : (0:ℝ) ≤ 1 - x)] at h
  change |∫ r in x..1, Dl μ ν r| ≤ 1
  linarith [hx.1]

def F (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) (ω : Paper.BrownianSample) (s : ℝ) : ℝ :=
  ∫ r in 0..s, Dl μ ν r * Mc β ρ r ω

theorem continuous_F (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) (ω : Paper.BrownianSample) :
    Continuous (F β ρ μ ν ω) :=
  continuous_primitive_bdd (Dl_mul_meas μ ν (continuous_Mc β ρ ω)) 1
    (Dl_mul_bdd μ ν (abs_Mc_le β ρ · ω)) 0

theorem abs_F_le (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) (ω : Paper.BrownianSample) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : |F β ρ μ ν ω s| ≤ 1 :=
  abs_integral_le_bdd 1 hs (fun x _ => Dl_mul_bdd μ ν (abs_Mc_le β ρ · ω) x)

theorem measurable_F (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) {s : ℝ} (hs : 0 ≤ s) :
    Measurable (fun ω => F β ρ μ ν ω s) :=
  measurable_int (fun r ω => Dl μ ν r * Mc β ρ r ω)
    (((measurable_Dl μ ν).comp measurable_fst).mul (measurable_Mc_joint β ρ)) hs

def Fc (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) (r : ℝ) (ω : Paper.BrownianSample) : ℝ :=
  F β ρ μ ν ω (cl r)

theorem abs_Fc_le (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) (r : ℝ) (ω : Paper.BrownianSample) :
    |Fc β ρ μ ν r ω| ≤ 1 := abs_F_le β ρ μ ν ω (cl_mem r)

theorem continuous_Fc (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) (ω : Paper.BrownianSample) :
    Continuous (fun r => Fc β ρ μ ν r ω) := (continuous_F β ρ μ ν ω).comp continuous_cl

theorem measurable_Fc_joint (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) :
    Measurable (Function.uncurry (Fc β ρ μ ν)) :=
  joint_meas _ (continuous_Fc β ρ μ ν) (fun r => measurable_F β ρ μ ν (cl_mem r).1)

theorem F_sq (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) (ω : Paper.BrownianSample) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    F β ρ μ ν ω s ^ 2 = 2 * ∫ r in 0..s, Dl μ ν r * (Mc β ρ r ω * Fc β ρ μ ν r ω) := by
  have hcont := continuous_F β ρ μ ν ω
  have hMF : Continuous (fun r => Mc β ρ r ω * Fc β ρ μ ν r ω) :=
    (continuous_Mc β ρ ω).mul (continuous_Fc β ρ μ ν ω)
  have hMFb : ∀ x, |Mc β ρ x ω * Fc β ρ μ ν x ω| ≤ 1 := fun x => by
    rw [abs_mul]
    nlinarith [abs_Mc_le β ρ x ω, abs_Fc_le β ρ μ ν x ω, abs_nonneg (Mc β ρ x ω),
      abs_nonneg (Fc β ρ μ ν x ω)]
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
    (f := fun u => F β ρ μ ν ω u ^ 2)
    (f' := fun r => 2 * (Dl μ ν r * (Mc β ρ r ω * Fc β ρ μ ν r ω)))
    (hcont.pow 2).continuousOn
    (fun x hx => by
      have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hs.2⟩
      have hd := (Dl_mul_deriv μ ν (continuous_Mc β ρ ω) (abs_Mc_le β ρ · ω) 0 x).pow 2
      have hd' := hd.mono (Ioi_subset_Ici_self (a := x))
      convert hd' using 1
      · funext u; simp [F]
      · rw [Fc, cl_of_mem hxI, F]
        norm_num
        ring)
    ((ii_bdd (Dl_mul_meas μ ν hMF) 1 (Dl_mul_bdd μ ν hMFb) 0 s).const_mul 2)
  rw [intervalIntegral.integral_const_mul] at h
  rw [h]
  simp [F]

def Gc (β : ℝ) (ρ : Paper.ParisiMeasure) (r : ℝ) : ℝ := FRSB.Gamma β ρ (cl r)

theorem Gamma_bounds (β : ℝ) (ρ : Paper.ParisiMeasure) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    0 ≤ FRSB.Gamma β ρ r ∧ FRSB.Gamma β ρ r ≤ 1 := by
  unfold FRSB.Gamma
  refine ⟨integral_nonneg fun ω => sq_nonneg _, ?_⟩
  have hm := FRSB.measurable_M β ρ r hr
  have h := integral_mono (integrable_bdd (hm.pow_const 2) 1 (fun ω => by
      rw [abs_pow]; nlinarith [abs_M_le β ρ r ω, abs_nonneg (FRSB.M β ρ r ω)]))
    (integrable_const (1:ℝ)) (fun ω => show FRSB.M β ρ r ω ^ 2 ≤ 1 by
      rw [← sq_abs]; nlinarith [abs_M_le β ρ r ω, abs_nonneg (FRSB.M β ρ r ω)])
  simpa using h

theorem abs_Gc_le (β : ℝ) (ρ : Paper.ParisiMeasure) (r : ℝ) : |Gc β ρ r| ≤ 1 := by
  have h := Gamma_bounds β ρ (cl_mem r)
  rw [abs_le]; unfold Gc; constructor <;> linarith [h.1, h.2]

theorem continuous_Gc (β : ℝ) (hβ : β ≠ 0) (ρ : Paper.ParisiMeasure) : Continuous (Gc β ρ) :=
  (FRSB.continuousOn_Gamma β hβ ρ).comp_continuous continuous_cl cl_mem

theorem cov_Mc (β : ℝ) (hβ : β ≠ 0) (ρ : Paper.ParisiMeasure) {r s : ℝ} (hr : 0 ≤ r)
    (hrs : r ≤ s) (hs : s ≤ 1) :
    ∫ ω, Mc β ρ s ω * Mc β ρ r ω ∂canonicalBrownianMeasure = Gc β ρ r := by
  unfold Mc Gc
  rw [cl_of_mem ⟨hr, hrs.trans hs⟩, cl_of_mem ⟨hr.trans hrs, hs⟩]
  exact cov_M β hβ ρ hr hrs hs

def G (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) (s : ℝ) : ℝ := ∫ u in 0..s, Dl μ ν u * Gc β ρ u

theorem continuous_G (β : ℝ) (hβ : β ≠ 0) (ρ μ ν : Paper.ParisiMeasure) :
    Continuous (G β ρ μ ν) :=
  continuous_primitive_bdd (Dl_mul_meas μ ν (continuous_Gc β hβ ρ)) 1
    (Dl_mul_bdd μ ν (abs_Gc_le β ρ)) 0

theorem abs_G_le (β : ℝ) (ρ μ ν : Paper.ParisiMeasure) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |G β ρ μ ν s| ≤ 1 :=
  abs_integral_le_bdd 1 hs (fun x _ => Dl_mul_bdd μ ν (abs_Gc_le β ρ) x)

theorem E_MF (β : ℝ) (hβ : β ≠ 0) (ρ μ ν : Paper.ParisiMeasure) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    ∫ ω, Mc β ρ s ω * F β ρ μ ν ω s ∂canonicalBrownianMeasure = G β ρ μ ν s := by
  have h1 : (fun ω => Mc β ρ s ω * F β ρ μ ν ω s) =
      fun ω => ∫ r in 0..s, Dl μ ν r * (Mc β ρ s ω * Mc β ρ r ω) := by
    funext ω
    unfold F
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext r; ring
  rw [h1, swap_int (fun r ω => Dl μ ν r * (Mc β ρ s ω * Mc β ρ r ω))
    (((measurable_Dl μ ν).comp measurable_fst).mul
      (((measurable_Mc β ρ s).comp measurable_snd).mul (measurable_Mc_joint β ρ))) 1
    (fun r ω => by
      rw [abs_mul, abs_mul]
      nlinarith [abs_Dl_le μ ν r, abs_Mc_le β ρ s ω, abs_Mc_le β ρ r ω, abs_nonneg (Dl μ ν r),
        abs_nonneg (Mc β ρ s ω), abs_nonneg (Mc β ρ r ω),
        mul_nonneg (abs_nonneg (Mc β ρ s ω)) (abs_nonneg (Mc β ρ r ω))]) hs.1]
  unfold G
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  simp only
  rw [integral_const_mul, cov_Mc β hβ ρ hr.1 hr.2 hs.2]

theorem E_FF (β : ℝ) (hβ : β ≠ 0) (ρ μ ν : Paper.ParisiMeasure) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    ∫ ω, F β ρ μ ν ω s ^ 2 ∂canonicalBrownianMeasure = 2 * ∫ r in 0..s, Dl μ ν r * G β ρ μ ν r := by
  have h1 : (fun ω => F β ρ μ ν ω s ^ 2) =
      fun ω => 2 * ∫ r in 0..s, Dl μ ν r * (Mc β ρ r ω * Fc β ρ μ ν r ω) := by
    funext ω; exact F_sq β ρ μ ν ω hs
  rw [h1, integral_const_mul, swap_int (fun r ω => Dl μ ν r * (Mc β ρ r ω * Fc β ρ μ ν r ω))
    (((measurable_Dl μ ν).comp measurable_fst).mul
      ((measurable_Mc_joint β ρ).mul (measurable_Fc_joint β ρ μ ν))) 1
    (fun r ω => by
      rw [abs_mul, abs_mul]
      nlinarith [abs_Dl_le μ ν r, abs_Mc_le β ρ r ω, abs_Fc_le β ρ μ ν r ω,
        abs_nonneg (Dl μ ν r), abs_nonneg (Mc β ρ r ω), abs_nonneg (Fc β ρ μ ν r ω),
        mul_nonneg (abs_nonneg (Mc β ρ r ω)) (abs_nonneg (Fc β ρ μ ν r ω))]) hs.1]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
  simp only
  rw [integral_const_mul]
  congr 1
  unfold Fc
  rw [cl_of_mem hrI]
  exact E_MF β hβ ρ μ ν hrI

theorem E_Y (β : ℝ) (hβ : β ≠ 0) (ρ μ ν : Paper.ParisiMeasure) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    ∫ ω, (scalarCDFPrimitive μ ν s * Mc β ρ s ω + F β ρ μ ν ω s) ^ 2 ∂canonicalBrownianMeasure =
      scalarCDFPrimitive μ ν s ^ 2 * Gc β ρ s + 2 * scalarCDFPrimitive μ ν s * G β ρ μ ν s +
        2 * ∫ r in 0..s, Dl μ ν r * G β ρ μ ν r := by
  set p := scalarCDFPrimitive μ ν s
  have hm := measurable_Mc β ρ s
  have hf := measurable_F β ρ μ ν hs.1
  have i1 : Integrable (fun ω => p ^ 2 * Mc β ρ s ω ^ 2) canonicalBrownianMeasure :=
    (integrable_bdd (hm.pow_const 2) 1 (fun ω => by
      rw [abs_pow]; nlinarith [abs_Mc_le β ρ s ω, abs_nonneg (Mc β ρ s ω)])).const_mul _
  have i2 : Integrable (fun ω => 2 * p * (Mc β ρ s ω * F β ρ μ ν ω s)) canonicalBrownianMeasure :=
    (integrable_bdd (hm.mul hf) 1 (fun ω => by
      show |Mc β ρ s ω * F β ρ μ ν ω s| ≤ 1
      rw [abs_mul]; nlinarith [abs_Mc_le β ρ s ω, abs_nonneg (Mc β ρ s ω),
        abs_F_le β ρ μ ν ω hs, abs_nonneg (F β ρ μ ν ω s)])).const_mul _
  have i3 : Integrable (fun ω => F β ρ μ ν ω s ^ 2) canonicalBrownianMeasure :=
    integrable_bdd (hf.pow_const 2) 1 (fun ω => by
      rw [abs_pow]; nlinarith [abs_F_le β ρ μ ν ω hs, abs_nonneg (F β ρ μ ν ω s)])
  have he : (fun ω => (p * Mc β ρ s ω + F β ρ μ ν ω s) ^ 2) = fun ω =>
      (p ^ 2 * Mc β ρ s ω ^ 2 + 2 * p * (Mc β ρ s ω * F β ρ μ ν ω s)) +
        F β ρ μ ν ω s ^ 2 := by
    funext ω; ring
  have i12 : Integrable (fun ω => p ^ 2 * Mc β ρ s ω ^ 2 +
      2 * p * (Mc β ρ s ω * F β ρ μ ν ω s)) canonicalBrownianMeasure := i1.add i2
  rw [he, integral_add i12 i3, integral_add i1 i2, integral_const_mul,
    integral_const_mul, E_MF β hβ ρ μ ν hs, E_FF β hβ ρ μ ν hs]
  have hg : ∫ ω, Mc β ρ s ω ^ 2 ∂canonicalBrownianMeasure = Gc β ρ s := by
    unfold Mc Gc FRSB.Gamma; rfl
  rw [hg]

theorem Gc_deriv (β : ℝ) (hβ : β ≠ 0) (ρ : Paper.ParisiMeasure) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (Gc β ρ) (FRSB.GammaPrime β ρ x) (Ici x) x := by
  have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have hmem : Icc (0:ℝ) 1 ∈ 𝓝[Ici x] x := Icc_mem_nhdsGE_of_mem hx
  have h := (FRSB.hasDerivWithinAt_Gamma_GammaPrime β hβ ρ hxI).mono_of_mem_nhdsWithin hmem
  apply h.congr_of_eventuallyEq
  · filter_upwards [hmem] with y hy
    unfold Gc; rw [cl_of_mem hy]
  · unfold Gc; rw [cl_of_mem hxI]

theorem E_Y_le (β : ℝ) (hβ : β ≠ 0) (ρ μ ν : Paper.ParisiMeasure) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    ∫ ω, (scalarCDFPrimitive μ ν s * Mc β ρ s ω + F β ρ μ ν ω s) ^ 2 ∂canonicalBrownianMeasure ≤
      β ^ 2 * ∫ r in 0..s, scalarCDFPrimitive μ ν r ^ 2 := by
  rw [E_Y β hβ ρ μ ν hs]
  set P := scalarCDFPrimitive μ ν
  have hP := continuous_P μ ν
  have hG := continuous_G β hβ ρ μ ν
  have hGc := continuous_Gc β hβ ρ
  have hGb : ∀ x, |G β ρ μ ν (cl x)| ≤ 1 := fun x => abs_G_le β ρ μ ν (cl_mem x)

  have hint_eq : ∀ y ∈ Icc (0:ℝ) 1, (∫ r in 0..y, Dl μ ν r * G β ρ μ ν r) =
      ∫ r in 0..y, Dl μ ν r * G β ρ μ ν (cl r) := by
    intro y hy
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hy.1] at hr
    simp only [cl_of_mem (⟨hr.1, hr.2.trans hy.2⟩ : r ∈ Icc (0:ℝ) 1)]
  let Φ : ℝ → ℝ := fun y => P y ^ 2 * Gc β ρ y + 2 * P y * G β ρ μ ν y +
    2 * ∫ r in 0..y, Dl μ ν r * G β ρ μ ν (cl r)
  let B : ℝ → ℝ := fun y => β ^ 2 * ∫ r in 0..y, P r ^ 2
  have hGcl : Continuous (fun x => G β ρ μ ν (cl x)) := hG.comp continuous_cl
  have hIcont : Continuous (fun y => ∫ r in 0..y, Dl μ ν r * G β ρ μ ν (cl r)) :=
    continuous_primitive_bdd (Dl_mul_meas μ ν hGcl) 1 (Dl_mul_bdd μ ν hGb) 0
  have hΦc : ContinuousOn Φ (Icc 0 1) :=
    ((((hP.pow 2).mul hGc).add ((continuous_const.mul hP).mul hG)).add
      (continuous_const.mul hIcont)).continuousOn
  have hB' : ∀ x, HasDerivWithinAt B (β ^ 2 * P x ^ 2) (Ici x) x := fun x =>
    (((hP.pow 2).integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (β ^ 2)).hasDerivWithinAt
  have hBc : ContinuousOn B (Icc 0 1) := (continuous_const.mul
    (intervalIntegral.continuous_primitive
      (fun a b => (hP.pow 2).intervalIntegrable a b) 0)).continuousOn
  have hΦ' : ∀ x ∈ Ico (0:ℝ) 1,
      HasDerivWithinAt Φ (P x ^ 2 * FRSB.GammaPrime β ρ x) (Ici x) x := by
    intro x hx
    have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.le⟩
    have dP := P_deriv μ ν x
    have dGc := Gc_deriv β hβ ρ hx
    have dG : HasDerivWithinAt (G β ρ μ ν) (Dl μ ν x * Gc β ρ x) (Ici x) x :=
      Dl_mul_deriv μ ν hGc (abs_Gc_le β ρ) 0 x
    have dI := Dl_mul_deriv μ ν hGcl hGb 0 x
    have h := (((dP.pow 2).mul dGc).add ((dP.const_mul 2).mul dG)).add (dI.const_mul 2)
    exact h.congr_deriv (by rw [cl_of_mem hxI]; simp only [Pi.pow_apply, P]; push_cast; ring)
  have hΦ0 : Φ 0 ≤ B 0 := by
    have h0 : Gc β ρ 0 = 0 := by
      unfold Gc; rw [cl_of_mem ⟨le_rfl, zero_le_one⟩]; exact FRSB.Gamma_initial_zero β hβ ρ
    simp [Φ, B, h0, G]
  have hfin := image_le_of_deriv_right_le_deriv_boundary hΦc hΦ' hΦ0 hBc
    (fun x _ => hB' x) (fun x hx => by
      have hxI : x ∈ Icc (0:ℝ) 1 := ⟨hx.1, hx.2.le⟩
      rw [mul_comm (β ^ 2)]
      exact mul_le_mul_of_nonneg_left (FRSB.GammaPrime_le_beta_sq β hβ ρ hxI) (sq_nonneg _)) hs
  simp only [Φ, B] at hfin
  rw [hint_eq s hs]
  exact hfin

theorem jet_bound (β : ℝ) (hβ : 0 < β) (hjets : ScalarJetsNativeStatement) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (ρ : Paper.ParisiMeasure) (s x : ℝ),
      |parisiSpatialJet β ρ 1 s x| ≤ K ∧ |parisiSpatialJet β ρ 2 s x| ≤ K ∧
        |parisiSpatialJet β ρ 3 s x| ≤ K := by
  have hd : β ^ 2 ∈ Icc (β ^ 2 / 2) (β ^ 2) := ⟨by nlinarith [sq_nonneg β], le_rfl⟩
  have bound (j : ℕ) (hj : 1 ≤ j) :
      ∃ A : ℝ, 0 < A ∧ ∀ (ρ : Paper.ParisiMeasure) (s x : ℝ),
        |parisiSpatialJet β ρ j s x| ≤ A := by
    obtain ⟨A, hA, hbound⟩ := hjets.2 β hβ j hj
    refine ⟨A, hA, fun ρ s x => ?_⟩
    let u := projIcc (0 : ℝ) 1 zero_le_one s
    have he : parisiSpatialJet β ρ j s x = parisiSpatialJet β ρ j u.1 x := by
      simp only [parisiSpatialJet, ite_eq_right (by omega : j ≠ 0), Paper.parisiSlabExtend,
        projIcc_val]
      rfl
    rw [he, FRSB.parisiSpatialJet_eq_iteratedDeriv β ρ j u.1 x u.2, ← Real.norm_eq_abs]
    simpa only [Real.sqrt_sq hβ.le] using hbound (β ^ 2) hd ρ u.1 x u.2
  obtain ⟨A₁, hA₁, hb₁⟩ := bound 1 le_rfl
  obtain ⟨A₂, hA₂, hb₂⟩ := bound 2 (by norm_num)
  obtain ⟨A₃, hA₃, hb₃⟩ := bound 3 (by norm_num)
  refine ⟨1 + A₁ + A₂ + A₃, by linarith, fun ρ s x => ⟨?_, ?_, ?_⟩⟩
  · exact (hb₁ ρ s x).trans (by linarith)
  · exact (hb₂ ρ s x).trans (by linarith)
  · exact (hb₃ ρ s x).trans (by linarith)

theorem jet_hasDerivAt (β : ℝ) (ρ : Paper.ParisiMeasure) (j : ℕ) (s x : ℝ) (hj : 1 ≤ j) :
    HasDerivAt (fun y => parisiSpatialJet β ρ j s y) (parisiSpatialJet β ρ (j + 1) s x) x := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact FRSB.hasDerivAt_parisiSpatialJet_succ β ρ k s x

theorem iter1 (β : ℝ) (ρ : Paper.ParisiMeasure) (s x : ℝ) :
    iteratedDeriv 1 (fun y => parisiSpatialJet β ρ 1 s y ^ 2) x = 2 * parisiSpatialJet β ρ 1 s x * parisiSpatialJet β ρ 2 s x := by
  rw [iteratedDeriv_one]
  have h := (jet_hasDerivAt β ρ 1 s x le_rfl).pow 2
  rw [show (fun y => parisiSpatialJet β ρ 1 s y ^ 2) = (fun y => parisiSpatialJet β ρ 1 s y) ^ 2 from rfl, h.deriv]
  push_cast
  ring

theorem mvt_univ {f f' : ℝ → ℝ} {c : ℝ} (hd : ∀ y, HasDerivAt f (f' y) y)
    (hb : ∀ y, |f' y| ≤ c) (y y' : ℝ) : |f y - f y'| ≤ c * |y - y'| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) (fun z _ => by rw [Real.norm_eq_abs]; exact hb z)
    (mem_univ y') (mem_univ y)
  simpa [Real.norm_eq_abs] using h

theorem taylor1 {f f' : ℝ → ℝ} {c : ℝ} (hd : ∀ y, HasDerivAt f (f' y) y)
    (hl : ∀ y y', |f' y - f' y'| ≤ c * |y - y'|) (x y : ℝ) :
    |f y - f x - f' x * (y - x)| ≤ c * |y - x| ^ 2 := by
  have hc : 0 ≤ c := by
    have := hl 1 0
    norm_num at this
    linarith [abs_nonneg (f' 1 - f' 0)]
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z => f z - f' x * z) (f' := fun z => f' z - f' x)
    (C := c * |y - x|)
    (fun z _ => (((hd z).sub ((hasDerivAt_id z).const_mul (f' x))).congr_deriv
      (by simp)).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      exact (hl z x).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hc))
    (left_mem_uIcc) (right_mem_uIcc)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have he : f y - f x - f' x * (y - x) = f y - f' x * y - (f x - f' x * x) := by ring
  rw [he]
  calc _ ≤ c * |y - x| * |y - x| := h
    _ = c * |y - x| ^ 2 := by ring

theorem lip_of_deriv {f f' : ℝ → ℝ} {L : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |f' t| ≤ L) {t t' : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ht' : t' ∈ Icc (0:ℝ) 1) : |f t - f t'| ≤ L * |t - t'| := by
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun z hz => by rw [Real.norm_eq_abs]; exact hb z hz) ht' ht
  simpa [Real.norm_eq_abs] using h

structure Setting where
  β : ℝ
  hβ : 0 < β
  stateEquation : type_of% @FRSB.optimalState_integral_equation
  K : ℝ
  hK : 1 ≤ K
  hjet : ∀ (ρ : Paper.ParisiMeasure) (s x : ℝ),
    |parisiSpatialJet β ρ 1 s x| ≤ K ∧ |parisiSpatialJet β ρ 2 s x| ≤ K ∧ |parisiSpatialJet β ρ 3 s x| ≤ K
  L : ℝ
  hL : 0 ≤ L
  mix : ℝ → Paper.ParisiMeasure
  μ : Paper.ParisiMeasure
  ν : Paper.ParisiMeasure
  hcdf : ∀ t ∈ Icc (0:ℝ) 1, ∀ r, Paper.parisiCDF (mix t) r =
    Paper.parisiCDF ν r + t * Dl μ ν r
  hlip1 : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, ∀ x,
    |parisiSpatialJet β (mix t) 1 r x - parisiSpatialJet β (mix t') 1 r x| ≤ L * |t - t'|
  hlip2 : ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, ∀ x,
    |parisiSpatialJet β (mix t) 2 r x - parisiSpatialJet β (mix t') 2 r x| ≤ L * |t - t'|
  θ : ℝ
  hθ : θ ∈ Icc (0:ℝ) 1
  V : ℝ → ℝ → ℝ
  hV : ∀ r ∈ Icc (0:ℝ) 1, ∀ x,
    HasDerivWithinAt (fun t => parisiSpatialJet β (mix t) 1 r x) (V r x) (Icc 0 1) θ
  hVb : ∀ r ∈ Icc (0:ℝ) 1, ∀ x, |V r x| ≤ L
  E4 : ℝ
  hVP : ∀ r ∈ Icc (0:ℝ) 1, ∀ x, |V r x - β ^ 2 * scalarCDFPrimitive μ ν r *
    (parisiSpatialJet β (mix θ) 1 r x * parisiSpatialJet β (mix θ) 2 r x)| ≤ E4

namespace Setting

variable (S : Setting)

def X (t : ℝ) (ω : Paper.BrownianSample) (s : ℝ) : ℝ := FRSB.optimalStateReal S.β (S.mix t) ω s

def al (t r : ℝ) : ℝ := Paper.parisiCDF (S.mix t) r

def f (t : ℝ) (ω : Paper.BrownianSample) (r : ℝ) : ℝ :=
  S.β ^ 2 * S.al t r * parisiSpatialJet S.β (S.mix t) 1 r (S.X t ω r)

theorem continuous_X (t : ℝ) (ω : Paper.BrownianSample) : Continuous (S.X t ω) :=
  FRSB.continuous_optimalStateReal _ _ ω

theorem continuous_jetX (j : ℕ) (t : ℝ) (ω : Paper.BrownianSample) {ρ : Paper.ParisiMeasure} :
    Continuous (fun r => parisiSpatialJet S.β ρ (j + 1) r (S.X t ω r)) :=
  (FRSB.continuous_parisiSpatialJet_succ S.β ρ j).comp
    (continuous_id.prodMk (S.continuous_X t ω))

theorem measurable_al (t : ℝ) : Measurable (S.al t) := Paper.parisiCDF_measurable _

theorem abs_al_le (t r : ℝ) : |S.al t r| ≤ 1 := by
  rw [abs_le]; unfold al
  constructor <;> linarith [Paper.parisiCDF_nonneg (S.mix t) r, Paper.parisiCDF_le_one (S.mix t) r]

theorem al_nonneg (t r : ℝ) : 0 ≤ S.al t r := Paper.parisiCDF_nonneg _ _

theorem measurable_f (t : ℝ) (ω : Paper.BrownianSample) : Measurable (S.f t ω) :=
  (measurable_const.mul (S.measurable_al t)).mul (S.continuous_jetX 0 t ω).measurable

theorem abs_f_le (t : ℝ) (ω : Paper.BrownianSample) (r : ℝ) : |S.f t ω r| ≤ S.β ^ 2 * S.K := by
  unfold f
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg S.β)]
  have h1 := S.abs_al_le t r
  have h2 := (S.hjet (S.mix t) r (S.X t ω r)).1
  have := sq_nonneg S.β
  have := abs_nonneg (S.al t r)
  have := abs_nonneg (parisiSpatialJet S.β (S.mix t) 1 r (S.X t ω r))
  calc S.β ^ 2 * |S.al t r| * |parisiSpatialJet S.β (S.mix t) 1 r (S.X t ω r)|
      ≤ S.β ^ 2 * 1 * S.K := by gcongr
    _ = _ := by ring

theorem ii_f (t : ℝ) (ω : Paper.BrownianSample) (a b : ℝ) :
    IntervalIntegrable (S.f t ω) volume a b :=
  ii_bdd (S.measurable_f t ω) _ (S.abs_f_le t ω) a b

theorem X_eq (t : ℝ) (ω : Paper.BrownianSample) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    S.X t ω s = S.β * Paper.canonicalBrownian s.toNNReal ω + ∫ r in 0..s, S.f t ω r := by
  unfold X f al
  rw [S.stateEquation S.β (S.mix t) ω hs]
  rfl

theorem X_sub (t t' : ℝ) (ω : Paper.BrownianSample) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    S.X t ω s - S.X t' ω s = ∫ r in 0..s, (S.f t ω r - S.f t' ω r) := by
  rw [S.X_eq t ω hs, S.X_eq t' ω hs, intervalIntegral.integral_sub (S.ii_f t ω 0 s)
    (S.ii_f t' ω 0 s)]
  ring

theorem jet1_lipx (ρ : Paper.ParisiMeasure) (r y y' : ℝ) :
    |parisiSpatialJet S.β ρ 1 r y - parisiSpatialJet S.β ρ 1 r y'| ≤ S.K * |y - y'| :=
  mvt_univ (fun z => jet_hasDerivAt S.β ρ 1 r z le_rfl) (fun z => (S.hjet ρ r z).2.1) y y'

theorem jet2_lipx (ρ : Paper.ParisiMeasure) (r y y' : ℝ) :
    |parisiSpatialJet S.β ρ 2 r y - parisiSpatialJet S.β ρ 2 r y'| ≤ S.K * |y - y'| :=
  mvt_univ (fun z => jet_hasDerivAt S.β ρ 2 r z (by norm_num)) (fun z => (S.hjet ρ r z).2.2) y y'

theorem al_sub {t t' : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ht' : t' ∈ Icc (0:ℝ) 1) (r : ℝ) :
    S.al t r = S.al t' r + (t - t') * Dl S.μ S.ν r := by
  unfold al; rw [S.hcdf t ht, S.hcdf t' ht']; ring

theorem abs_f_sub_le {t t' : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ht' : t' ∈ Icc (0:ℝ) 1)
    (ω : Paper.BrownianSample) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    |S.f t ω r - S.f t' ω r| ≤
      S.β ^ 2 * ((S.K + S.L) * |t - t'| + S.K * |S.X t ω r - S.X t' ω r|) := by
  unfold f
  rw [S.al_sub ht ht' r]
  set y := S.X t ω r
  set y' := S.X t' ω r
  have e : S.β ^ 2 * (S.al t' r + (t - t') * Dl S.μ S.ν r) * parisiSpatialJet S.β (S.mix t) 1 r y -
      S.β ^ 2 * S.al t' r * parisiSpatialJet S.β (S.mix t') 1 r y' =
      S.β ^ 2 * ((t - t') * Dl S.μ S.ν r * parisiSpatialJet S.β (S.mix t) 1 r y +
        S.al t' r * (parisiSpatialJet S.β (S.mix t) 1 r y - parisiSpatialJet S.β (S.mix t') 1 r y) +
        S.al t' r * (parisiSpatialJet S.β (S.mix t') 1 r y - parisiSpatialJet S.β (S.mix t') 1 r y')) := by ring
  rw [e, abs_mul, abs_of_nonneg (sq_nonneg S.β)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg S.β)
  have h1 : |(t - t') * Dl S.μ S.ν r * parisiSpatialJet S.β (S.mix t) 1 r y| ≤ S.K * |t - t'| := by
    rw [abs_mul, abs_mul]
    have := abs_Dl_le S.μ S.ν r
    have := (S.hjet (S.mix t) r y).1
    have := abs_nonneg (t - t')
    have := abs_nonneg (Dl S.μ S.ν r)
    have := abs_nonneg (parisiSpatialJet S.β (S.mix t) 1 r y)
    calc |t - t'| * |Dl S.μ S.ν r| * |parisiSpatialJet S.β (S.mix t) 1 r y| ≤ |t - t'| * 1 * S.K := by
          gcongr
      _ = _ := by ring
  have hal := S.abs_al_le t' r
  have h2 : |S.al t' r * (parisiSpatialJet S.β (S.mix t) 1 r y - parisiSpatialJet S.β (S.mix t') 1 r y)| ≤
      S.L * |t - t'| := by
    rw [abs_mul]
    have := S.hlip1 t ht t' ht' r hr y
    calc _ ≤ 1 * (S.L * |t - t'|) := by gcongr
      _ = _ := by ring
  have h3 : |S.al t' r * (parisiSpatialJet S.β (S.mix t') 1 r y - parisiSpatialJet S.β (S.mix t') 1 r y')| ≤
      S.K * |y - y'| := by
    rw [abs_mul]
    have := S.jet1_lipx (S.mix t') r y y'
    calc _ ≤ 1 * (S.K * |y - y'|) := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := abs_add_three _ _ _
    _ ≤ S.K * |t - t'| + S.L * |t - t'| + S.K * |y - y'| := by gcongr
    _ = _ := by ring

def LX : ℝ := S.β ^ 2 * (S.K + S.L) * Real.exp (S.β ^ 2 * S.K)

theorem LX_nonneg : 0 ≤ S.LX := by
  unfold LX
  have := S.hL; have := S.hK
  positivity

theorem int_abs_le {f g : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hf : IntervalIntegrable f volume 0 s)
    (hg : IntervalIntegrable g volume 0 s) (h : ∀ x ∈ Icc 0 s, |f x| ≤ g x) :
    |∫ r in 0..s, f r| ≤ ∫ r in 0..s, g r :=
  (intervalIntegral.abs_integral_le_integral_abs hs).trans
    (intervalIntegral.integral_mono_on hs hf.abs hg h)

theorem X_lip {t t' : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ht' : t' ∈ Icc (0:ℝ) 1)
    (ω : Paper.BrownianSample) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |S.X t ω s - S.X t' ω s| ≤ S.LX * |t - t'| := by
  set e : ℝ → ℝ := fun s => |S.X t ω s - S.X t' ω s|
  have he : Continuous e := ((S.continuous_X t ω).sub (S.continuous_X t' ω)).abs
  have hK0 : 0 ≤ S.β ^ 2 * S.K := by have := S.hK; positivity
  have hD : 0 ≤ S.β ^ 2 * (S.K + S.L) * |t - t'| := by
    have := S.hK; have := S.hL; positivity
  have hg := FRSB.integral_gronwall_exp_bound e he (S.β ^ 2 * (S.K + S.L) * |t - t'|)
    (S.β ^ 2 * S.K) hD hK0 (fun _ _ => abs_nonneg _) (fun u hu => by
      show |S.X t ω u - S.X t' ω u| ≤ _
      rw [S.X_sub t t' ω hu]
      have hii : IntervalIntegrable (fun r => S.β ^ 2 * ((S.K + S.L) * |t - t'| + S.K * e r))
          volume 0 u :=
        (continuous_const.mul (continuous_const.add (continuous_const.mul he))).intervalIntegrable
          _ _
      refine (int_abs_le hu.1 ((S.ii_f t ω 0 u).sub (S.ii_f t' ω 0 u)) hii
        (fun r hr => S.abs_f_sub_le ht ht' ω ⟨hr.1, hr.2.trans hu.2⟩)).trans ?_
      have hi2 : IntervalIntegrable (fun r => S.K * e r) volume 0 u :=
        (he.intervalIntegrable 0 u).const_mul S.K
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        intervalIntegrable_const hi2,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [sub_zero, smul_eq_mul]
      have hc : 0 ≤ (S.K + S.L) * |t - t'| := by
        have := S.hK; have := S.hL; positivity
      have h1 : S.β ^ 2 * (u * ((S.K + S.L) * |t - t'|)) ≤ S.β ^ 2 * ((S.K + S.L) * |t - t'|) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hc hu.2) (sq_nonneg _)
      linarith) s hs
  calc _ ≤ _ := hg
    _ = S.LX * |t - t'| := by unfold LX; ring

abbrev Fθ : Filter ℝ := 𝓝[Icc (0:ℝ) 1 \ {S.θ}] S.θ

instance neBot_Fθ : (S.Fθ).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  by_cases h1 : S.θ < 1
  · have hsub : Ioo S.θ 1 ⊆ Icc (0:ℝ) 1 \ {S.θ} := fun x hx =>
      ⟨⟨S.hθ.1.trans hx.1.le, hx.2.le⟩, fun h => (ne_of_gt hx.1) h⟩
    apply closure_mono hsub
    rw [closure_Ioo h1.ne]
    exact ⟨le_rfl, h1.le⟩
  · have h1' : S.θ = 1 := le_antisymm S.hθ.2 (not_lt.mp h1)
    have hsub : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 \ {S.θ} := fun x hx =>
      ⟨⟨hx.1.le, hx.2.le⟩, fun h => by rw [h1'] at h; exact (ne_of_lt hx.2) h⟩
    apply closure_mono hsub
    rw [closure_Ioo zero_ne_one, h1']
    exact ⟨zero_le_one, le_rfl⟩

theorem mem_Fθ : Icc (0:ℝ) 1 \ {S.θ} ∈ S.Fθ := self_mem_nhdsWithin

def φ (ω : Paper.BrownianSample) (t r : ℝ) : ℝ :=
  (t - S.θ)⁻¹ * (parisiSpatialJet S.β (S.mix t) 1 (cl r) (S.X S.θ ω (cl r)) -
    parisiSpatialJet S.β (S.mix S.θ) 1 (cl r) (S.X S.θ ω (cl r)))

def Vc (ω : Paper.BrownianSample) (r : ℝ) : ℝ := S.V (cl r) (S.X S.θ ω (cl r))

theorem continuous_φ (ω : Paper.BrownianSample) (t : ℝ) : Continuous (S.φ ω t) := by
  unfold φ
  have hc : ∀ ρ : Paper.ParisiMeasure, Continuous (fun r => parisiSpatialJet S.β ρ 1 (cl r) (S.X S.θ ω (cl r))) :=
    fun ρ => (FRSB.continuous_parisiSpatialJet_succ S.β ρ 0).comp
      (continuous_cl.prodMk ((S.continuous_X S.θ ω).comp continuous_cl))
  exact continuous_const.mul ((hc _).sub (hc _))

theorem tendsto_φ (ω : Paper.BrownianSample) (r : ℝ) :
    Tendsto (fun t => S.φ ω t r) S.Fθ (𝓝 (S.Vc ω r)) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (S.hV (cl r) (cl_mem r) (S.X S.θ ω (cl r)))
  refine h.congr (fun t => ?_)
  simp only [slope_def_field, φ]
  rw [div_eq_inv_mul]

theorem measurable_Vc (ω : Paper.BrownianSample) : Measurable (S.Vc ω) :=
  measurable_of_tendsto_metrizable' S.Fθ (fun t => (S.continuous_φ ω t).measurable)
    (tendsto_pi_nhds.mpr fun r => S.tendsto_φ ω r)

theorem abs_Vc_le (ω : Paper.BrownianSample) (r : ℝ) : |S.Vc ω r| ≤ S.L :=
  S.hVb (cl r) (cl_mem r) _

theorem abs_φ_le (ω : Paper.BrownianSample) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1 \ {S.θ}) (r : ℝ) :
    |S.φ ω t r| ≤ S.L := by
  unfold φ
  have hne : t - S.θ ≠ 0 := sub_ne_zero.mpr ht.2
  rw [abs_mul, abs_inv]
  have h := S.hlip1 t ht.1 S.θ S.hθ (cl r) (cl_mem r) (S.X S.θ ω (cl r))
  rw [inv_mul_le_iff₀ (abs_pos.mpr hne)]
  linarith [mul_comm S.L |t - S.θ|]

def E1 (ω : Paper.BrownianSample) (t r : ℝ) : ℝ := S.φ ω t r - S.Vc ω r

theorem measurable_E1 (ω : Paper.BrownianSample) (t : ℝ) : Measurable (S.E1 ω t) :=
  (S.continuous_φ ω t).measurable.sub (S.measurable_Vc ω)

theorem tendsto_int_E1 (ω : Paper.BrownianSample) :
    Tendsto (fun t => ∫ r in (0:ℝ)..1, |S.E1 ω t r|) S.Fθ (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (a := 0) (b := 1) (μ := volume) (l := S.Fθ) (f := fun _ => (0:ℝ))
    (F := fun t r => |S.E1 ω t r|) (fun _ => 2 * S.L)
    (Eventually.of_forall fun t => ((S.measurable_E1 ω t).abs).aestronglyMeasurable)
    (by
      filter_upwards [S.mem_Fθ] with t ht
      exact Eventually.of_forall fun r _ => by
        rw [Real.norm_eq_abs, abs_abs]
        unfold E1
        have := S.abs_φ_le ω ht r
        have := S.abs_Vc_le ω r
        have := abs_sub (S.φ ω t r) (S.Vc ω r)
        linarith)
    intervalIntegrable_const
    (Eventually.of_forall fun r _ => by
      have h := ((S.tendsto_φ ω r).sub_const (S.Vc ω r)).abs
      simpa [E1] using h)
  simpa using h

def m (ω : Paper.BrownianSample) (r : ℝ) : ℝ := parisiSpatialJet S.β (S.mix S.θ) 1 r (S.X S.θ ω r)
def w (ω : Paper.BrownianSample) (r : ℝ) : ℝ := parisiSpatialJet S.β (S.mix S.θ) 2 r (S.X S.θ ω r)
def D (ω : Paper.BrownianSample) (t s : ℝ) : ℝ := (t - S.θ)⁻¹ * (S.X t ω s - S.X S.θ ω s)
def q (ω : Paper.BrownianSample) (t r : ℝ) : ℝ := (t - S.θ)⁻¹ * (S.f t ω r - S.f S.θ ω r)
def Lin (ω : Paper.BrownianSample) (t r : ℝ) : ℝ :=
  Dl S.μ S.ν r * S.m ω r + S.al S.θ r * (S.Vc ω r + S.w ω r * S.D ω t r)
def ρ (ω : Paper.BrownianSample) (t r : ℝ) : ℝ := S.q ω t r - S.β ^ 2 * S.Lin ω t r

def c1 : ℝ := S.L + S.K * S.LX + S.L * S.LX + S.K * S.LX ^ 2

theorem continuous_m (ω : Paper.BrownianSample) : Continuous (S.m ω) := S.continuous_jetX 0 _ ω
theorem continuous_w (ω : Paper.BrownianSample) : Continuous (S.w ω) := S.continuous_jetX 1 _ ω
theorem continuous_D (ω : Paper.BrownianSample) (t : ℝ) : Continuous (S.D ω t) :=
  continuous_const.mul ((S.continuous_X t ω).sub (S.continuous_X _ ω))

theorem abs_m_le (ω : Paper.BrownianSample) (r : ℝ) : |S.m ω r| ≤ S.K := (S.hjet _ _ _).1
theorem abs_w_le (ω : Paper.BrownianSample) (r : ℝ) : |S.w ω r| ≤ S.K := (S.hjet _ _ _).2.1

theorem D_eq (ω : Paper.BrownianSample) (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    S.D ω t s = ∫ r in 0..s, S.q ω t r := by
  unfold D q
  rw [S.X_sub t S.θ ω hs, intervalIntegral.integral_const_mul]

theorem ii_q (ω : Paper.BrownianSample) (t a b : ℝ) : IntervalIntegrable (S.q ω t) volume a b :=
  ((S.ii_f t ω a b).sub (S.ii_f S.θ ω a b)).const_mul _

theorem abs_D_le (ω : Paper.BrownianSample) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1 \ {S.θ}) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : |S.D ω t s| ≤ S.LX := by
  unfold D
  have hne : t - S.θ ≠ 0 := sub_ne_zero.mpr ht.2
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hne)]
  have := S.X_lip ht.1 S.hθ ω hs
  linarith [mul_comm S.LX |t - S.θ|]

theorem ii_Lin (ω : Paper.BrownianSample) (t a b : ℝ) :
    IntervalIntegrable (S.Lin ω t) volume a b := by
  have h1 : IntervalIntegrable (fun r => Dl S.μ S.ν r * S.m ω r) volume a b :=
    ii_bdd ((measurable_Dl _ _).mul (S.continuous_m ω).measurable) S.K
      (fun r => Dl_mul_bdd S.μ S.ν (S.abs_m_le ω) r) a b
  have h2 : IntervalIntegrable (fun r => S.al S.θ r * S.Vc ω r) volume a b :=
    ii_bdd ((S.measurable_al _).mul (S.measurable_Vc ω)) S.L (fun r => by
      show |S.al S.θ r * S.Vc ω r| ≤ S.L
      rw [abs_mul]
      have := S.abs_al_le S.θ r; have := S.abs_Vc_le ω r
      nlinarith [abs_nonneg (S.Vc ω r), abs_nonneg (S.al S.θ r)]) a b
  have h3 : IntervalIntegrable (fun r => S.al S.θ r * (S.w ω r * S.D ω t r)) volume a b :=
    (ii_bdd (S.measurable_al _) 1 (S.abs_al_le _) a b).mul_continuousOn
      ((S.continuous_w ω).mul (S.continuous_D ω t)).continuousOn
  convert h1.add (h2.add h3) using 1
  funext r; simp only [Lin]; ring

theorem abs_ρ_le (ω : Paper.BrownianSample) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1 \ {S.θ}) {r : ℝ}
    (hr : r ∈ Icc (0:ℝ) 1) :
    |S.ρ ω t r| ≤ S.β ^ 2 * (S.c1 * |t - S.θ| + |S.E1 ω t r|) := by
  have hne : t - S.θ ≠ 0 := sub_ne_zero.mpr ht.2
  have hpos : 0 < |t - S.θ| := abs_pos.mpr hne
  set h := t - S.θ with hh_def
  set y := S.X t ω r
  set y0 := S.X S.θ ω r
  set gt : ℝ → ℝ := fun z => parisiSpatialJet S.β (S.mix t) 1 r z
  set g0 : ℝ → ℝ := fun z => parisiSpatialJet S.β (S.mix S.θ) 1 r z
  have hXl : |y - y0| ≤ S.LX * |h| := S.X_lip ht.1 S.hθ ω hr
  have hcl : cl r = r := cl_of_mem hr
  have hE1 : S.E1 ω t r = h⁻¹ * (gt y0 - g0 y0) - S.V r y0 := by
    simp only [E1, φ, Vc, hcl]; rfl
  have hid : S.ρ ω t r = S.β ^ 2 * (Dl S.μ S.ν r * (gt y - g0 y0) +
      S.al S.θ r * (h⁻¹ * (gt y - g0 y - (gt y0 - g0 y0))) + S.al S.θ r * S.E1 ω t r +
      S.al S.θ r * (h⁻¹ * (g0 y - g0 y0 - S.w ω r * (y - y0)))) := by
    have hinv : h⁻¹ * h = 1 := inv_mul_cancel₀ hne
    rw [hE1]
    simp only [ρ, q, Lin, f, D, m, w, Vc, hcl]
    rw [S.al_sub ht.1 S.hθ r]
    linear_combination (S.β ^ 2 * Dl S.μ S.ν r * gt y) * hinv
  rw [hid, abs_mul, abs_of_nonneg (sq_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hal0 := S.al_nonneg S.θ r
  have hal1 : S.al S.θ r ≤ 1 := by have := S.abs_al_le S.θ r; rw [abs_le] at this; exact this.2

  have B1 : |Dl S.μ S.ν r * (gt y - g0 y0)| ≤ S.L * |h| + S.K * (S.LX * |h|) := by
    rw [abs_mul]
    have h1 := S.hlip1 t ht.1 S.θ S.hθ r hr y
    have h2 := S.jet1_lipx (S.mix S.θ) r y y0
    have h3 : |gt y - g0 y0| ≤ S.L * |h| + S.K * |y - y0| :=
      (abs_sub_le _ (g0 y) _).trans (add_le_add h1 h2)
    have := abs_Dl_le S.μ S.ν r
    have hK := S.hK
    calc _ ≤ 1 * (S.L * |h| + S.K * |y - y0|) := by gcongr
      _ ≤ _ := by rw [one_mul]; gcongr

  have B2 : |h⁻¹ * (gt y - g0 y - (gt y0 - g0 y0))| ≤ S.L * (S.LX * |h|) := by
    have hm := mvt_univ (f := fun z => gt z - g0 z)
      (f' := fun z => parisiSpatialJet S.β (S.mix t) 2 r z - parisiSpatialJet S.β (S.mix S.θ) 2 r z)
      (c := S.L * |h|)
      (fun z => (jet_hasDerivAt S.β (S.mix t) 1 r z le_rfl).sub
        (jet_hasDerivAt S.β (S.mix S.θ) 1 r z le_rfl))
      (fun z => S.hlip2 t ht.1 S.θ S.hθ r hr z) y y0
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ hpos]
    have hL := S.hL
    calc _ ≤ S.L * |h| * |y - y0| := hm
      _ ≤ S.L * |h| * (S.LX * |h|) := by gcongr
      _ = _ := by ring

  have B3 : |h⁻¹ * (g0 y - g0 y0 - S.w ω r * (y - y0))| ≤ S.K * S.LX ^ 2 * |h| := by
    have ht1 := taylor1 (f := g0) (f' := fun z => parisiSpatialJet S.β (S.mix S.θ) 2 r z) (c := S.K)
      (fun z => jet_hasDerivAt S.β (S.mix S.θ) 1 r z le_rfl)
      (fun z z' => S.jet2_lipx (S.mix S.θ) r z z') y0 y
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ hpos]
    have hK := S.hK
    have hsq : |y - y0| ^ 2 ≤ (S.LX * |h|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hXl 2
    calc _ ≤ S.K * |y - y0| ^ 2 := ht1
      _ ≤ S.K * (S.LX * |h|) ^ 2 := by gcongr
      _ = _ := by ring
  have T2 : |S.al S.θ r * (h⁻¹ * (gt y - g0 y - (gt y0 - g0 y0)))| ≤ S.L * (S.LX * |h|) := by
    rw [abs_mul, abs_of_nonneg hal0]
    calc _ ≤ 1 * S.L * (S.LX * |h|) := by
          rw [mul_assoc]; exact mul_le_mul hal1 B2 (abs_nonneg _) zero_le_one
      _ = _ := by ring
  have T3 : |S.al S.θ r * S.E1 ω t r| ≤ |S.E1 ω t r| := by
    rw [abs_mul, abs_of_nonneg hal0]
    calc _ ≤ 1 * |S.E1 ω t r| := mul_le_mul_of_nonneg_right hal1 (abs_nonneg _)
      _ = _ := one_mul _
  have T4 : |S.al S.θ r * (h⁻¹ * (g0 y - g0 y0 - S.w ω r * (y - y0)))| ≤
      S.K * S.LX ^ 2 * |h| := by
    rw [abs_mul, abs_of_nonneg hal0]
    calc _ ≤ 1 * (S.K * S.LX ^ 2 * |h|) := mul_le_mul hal1 B3 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  calc _ ≤ |Dl S.μ S.ν r * (gt y - g0 y0)| +
        |S.al S.θ r * (h⁻¹ * (gt y - g0 y - (gt y0 - g0 y0)))| + |S.al S.θ r * S.E1 ω t r| +
        |S.al S.θ r * (h⁻¹ * (g0 y - g0 y0 - S.w ω r * (y - y0)))| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_three _ _ _
    _ ≤ (S.L * |h| + S.K * (S.LX * |h|)) + S.L * (S.LX * |h|) + |S.E1 ω t r| +
        S.K * S.LX ^ 2 * |h| := by gcongr
    _ = _ := by unfold c1; ring

theorem ii_ρ (ω : Paper.BrownianSample) (t a b : ℝ) : IntervalIntegrable (S.ρ ω t) volume a b :=
  (S.ii_q ω t a b).sub ((S.ii_Lin ω t a b).const_mul _)

def σ (ω : Paper.BrownianSample) (t : ℝ) : ℝ := ∫ r in (0:ℝ)..1, |S.ρ ω t r|

theorem σ_nonneg (ω : Paper.BrownianSample) (t : ℝ) : 0 ≤ S.σ ω t :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)

theorem ii_E1 (ω : Paper.BrownianSample) (t a b : ℝ) :
    IntervalIntegrable (fun r => |S.E1 ω t r|) volume a b :=
  (((S.continuous_φ ω t).intervalIntegrable a b).sub
    (ii_bdd (S.measurable_Vc ω) _ (S.abs_Vc_le ω) a b)).abs

theorem tendsto_σ (ω : Paper.BrownianSample) : Tendsto (S.σ ω) S.Fθ (𝓝 0) := by
  have hup : Tendsto (fun t => S.β ^ 2 * (S.c1 * |t - S.θ| + ∫ r in (0:ℝ)..1, |S.E1 ω t r|))
      S.Fθ (𝓝 0) := by
    have h1 : Tendsto (fun t => |t - S.θ|) S.Fθ (𝓝 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous (fun t : ℝ => |t - S.θ|) := (continuous_id.sub continuous_const).abs
      simpa using this.tendsto S.θ
    simpa using (tendsto_const_nhds.mul ((tendsto_const_nhds.mul h1).add (S.tendsto_int_E1 ω)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · exact Eventually.of_forall fun t => S.σ_nonneg ω t
  · filter_upwards [S.mem_Fθ] with t ht
    unfold σ
    have hc : IntervalIntegrable (fun r => S.β ^ 2 * (S.c1 * |t - S.θ| + |S.E1 ω t r|))
        volume 0 1 := (intervalIntegrable_const.add (S.ii_E1 ω t 0 1)).const_mul _
    refine (intervalIntegral.integral_mono_on zero_le_one (S.ii_ρ ω t 0 1).abs hc
      (fun r hr => S.abs_ρ_le ω ht hr)).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const
      (S.ii_E1 ω t 0 1)]
    simp

theorem D_sub (ω : Paper.BrownianSample) (t t' : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    S.D ω t s - S.D ω t' s = ∫ r in 0..s, (S.β ^ 2 * (S.al S.θ r * (S.w ω r *
      (S.D ω t r - S.D ω t' r))) + (S.ρ ω t r - S.ρ ω t' r)) := by
  rw [S.D_eq ω t hs, S.D_eq ω t' hs, ← intervalIntegral.integral_sub (S.ii_q ω t 0 s)
    (S.ii_q ω t' 0 s)]
  congr 1; funext r
  simp only [ρ, Lin]; ring

theorem int_le_σ (ω : Paper.BrownianSample) (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ∫ r in 0..s, |S.ρ ω t r| ≤ S.σ ω t :=
  intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Eventually.of_forall fun _ => abs_nonneg _) (S.ii_ρ ω t 0 1).abs

def Eg : ℝ := Real.exp (S.β ^ 2 * S.K)

theorem Eg_pos : 0 < S.Eg := Real.exp_pos _

theorem cauchy_bound (ω : Paper.BrownianSample) (t t' : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) :
    |S.D ω t s - S.D ω t' s| ≤ (S.σ ω t + S.σ ω t') * S.Eg := by
  set e : ℝ → ℝ := fun s => |S.D ω t s - S.D ω t' s|
  have he : Continuous e := ((S.continuous_D ω t).sub (S.continuous_D ω t')).abs
  have hK0 : 0 ≤ S.β ^ 2 * S.K := by have := S.hK; positivity
  have hD : 0 ≤ S.σ ω t + S.σ ω t' := add_nonneg (S.σ_nonneg ω t) (S.σ_nonneg ω t')
  have hg := FRSB.integral_gronwall_exp_bound e he _ _ hD hK0 (fun _ _ => abs_nonneg _)
    (fun u hu => by
      show |S.D ω t u - S.D ω t' u| ≤ _
      rw [S.D_sub ω t t' hu]
      have hi1 : IntervalIntegrable (fun r => S.β ^ 2 * (S.al S.θ r * (S.w ω r *
          (S.D ω t r - S.D ω t' r)))) volume 0 u :=
        ((ii_bdd (S.measurable_al _) 1 (S.abs_al_le _) 0 u).mul_continuousOn
          ((S.continuous_w ω).mul ((S.continuous_D ω t).sub
            (S.continuous_D ω t'))).continuousOn).const_mul _
      have hi2 := (S.ii_ρ ω t 0 u).sub (S.ii_ρ ω t' 0 u)
      have hi3 : IntervalIntegrable (fun r => S.β ^ 2 * S.K * e r + (|S.ρ ω t r| +
          |S.ρ ω t' r|)) volume 0 u :=
        ((he.intervalIntegrable 0 u).const_mul _).add ((S.ii_ρ ω t 0 u).abs.add
          (S.ii_ρ ω t' 0 u).abs)
      refine (int_abs_le hu.1 (hi1.add hi2) hi3 (fun r hr => ?_)).trans ?_
      · have hal := S.abs_al_le S.θ r
        have hw := S.abs_w_le ω r
        have h1 : |S.β ^ 2 * (S.al S.θ r * (S.w ω r * (S.D ω t r - S.D ω t' r)))| ≤
            S.β ^ 2 * S.K * e r := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have := abs_nonneg (S.al S.θ r); have := abs_nonneg (S.w ω r)
          have := abs_nonneg (S.D ω t r - S.D ω t' r)
          have := sq_nonneg S.β
          calc S.β ^ 2 * (|S.al S.θ r| * (|S.w ω r| * |S.D ω t r - S.D ω t' r|)) ≤
              S.β ^ 2 * (1 * (S.K * |S.D ω t r - S.D ω t' r|)) := by gcongr
            _ = _ := by ring
        calc _ ≤ _ := abs_add_le _ _
          _ ≤ _ := add_le_add h1 (abs_sub _ _)
      · rw [intervalIntegral.integral_add ((he.intervalIntegrable 0 u).const_mul _)
          ((S.ii_ρ ω t 0 u).abs.add (S.ii_ρ ω t' 0 u).abs),
          intervalIntegral.integral_add (S.ii_ρ ω t 0 u).abs (S.ii_ρ ω t' 0 u).abs,
          intervalIntegral.integral_const_mul]
        have := S.int_le_σ ω t hu
        have := S.int_le_σ ω t' hu
        linarith) s hs
  exact hg

theorem exists_lim {l : Filter ℝ} [l.NeBot] (u σ' : ℝ → ℝ) (hσ : Tendsto σ' l (𝓝 0))
    (hb : ∀ᶠ p in l ×ˢ l, |u p.1 - u p.2| ≤ σ' p.1 + σ' p.2) : ∃ x, Tendsto u l (𝓝 x) := by
  apply cauchy_map_iff_exists_tendsto.mp
  rw [cauchy_map_iff]
  refine ⟨inferInstance, ?_⟩
  rw [Metric.uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
  have h0 : Tendsto (fun p : ℝ × ℝ => σ' p.1 + σ' p.2) (l ×ˢ l) (𝓝 0) := by
    simpa using (hσ.comp tendsto_fst).add (hσ.comp tendsto_snd)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
  · exact Eventually.of_forall fun p => dist_nonneg
  · filter_upwards [hb] with p hp
    simpa [Function.comp, Real.dist_eq] using hp

def U (ω : Paper.BrownianSample) (s : ℝ) : ℝ := limUnder S.Fθ (fun t => S.D ω t (cl s))

theorem tendsto_D (ω : Paper.BrownianSample) (s : ℝ) :
    Tendsto (fun t => S.D ω t (cl s)) S.Fθ (𝓝 (S.U ω s)) := by
  apply tendsto_nhds_limUnder
  apply exists_lim _ (fun t => S.σ ω t * S.Eg)
  · simpa using (S.tendsto_σ ω).mul_const S.Eg
  · refine Eventually.of_forall fun p => ?_
    have := S.cauchy_bound ω p.1 p.2 (cl_mem s)
    linarith

theorem D_U_bound (ω : Paper.BrownianSample) (t : ℝ) {s : ℝ}
    (hs : s ∈ Icc (0:ℝ) 1) : |S.D ω t s - S.U ω s| ≤ S.σ ω t * S.Eg := by
  have h1 : Tendsto (fun t' => |S.D ω t s - S.D ω t' s|) S.Fθ (𝓝 |S.D ω t s - S.U ω s|) := by
    have := S.tendsto_D ω s
    rw [cl_of_mem hs] at this
    exact (tendsto_const_nhds.sub this).abs
  have h2 : Tendsto (fun t' => (S.σ ω t + S.σ ω t') * S.Eg) S.Fθ (𝓝 (S.σ ω t * S.Eg)) := by
    simpa using (tendsto_const_nhds.add (S.tendsto_σ ω)).mul_const S.Eg
  apply le_of_tendsto_of_tendsto h1 h2
  exact Eventually.of_forall fun t' => S.cauchy_bound ω t t' hs

theorem abs_U_le (ω : Paper.BrownianSample) (s : ℝ) : |S.U ω s| ≤ S.LX := by
  apply le_of_tendsto ((S.tendsto_D ω s).abs)
  filter_upwards [S.mem_Fθ] with t ht
  exact S.abs_D_le ω ht (cl_mem s)

theorem measurable_U (ω : Paper.BrownianSample) : Measurable (S.U ω) :=
  measurable_of_tendsto_metrizable' S.Fθ
    (fun t => ((S.continuous_D ω t).comp continuous_cl).measurable)
    (tendsto_pi_nhds.mpr fun s => S.tendsto_D ω s)

theorem hasDeriv_U (ω : Paper.BrownianSample) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt (fun t => S.X t ω s) (S.U ω s) (Icc 0 1) S.θ := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have := S.tendsto_D ω s
  rw [cl_of_mem hs] at this
  refine this.congr (fun t => ?_)
  simp only [D, slope_def_field]
  rw [div_eq_inv_mul]

def LinU (ω : Paper.BrownianSample) (r : ℝ) : ℝ :=
  Dl S.μ S.ν r * S.m ω r + S.al S.θ r * (S.Vc ω r + S.w ω r * S.U ω r)

theorem measurable_LinU (ω : Paper.BrownianSample) : Measurable (S.LinU ω) :=
  ((measurable_Dl _ _).mul (S.continuous_m ω).measurable).add
    ((S.measurable_al _).mul ((S.measurable_Vc ω).add
      ((S.continuous_w ω).measurable.mul (S.measurable_U ω))))

theorem abs_LinU_le (ω : Paper.BrownianSample) (r : ℝ) :
    |S.LinU ω r| ≤ S.K + (S.L + S.K * S.LX) := by
  unfold LinU
  have h1 := Dl_mul_bdd S.μ S.ν (S.abs_m_le ω) r
  have hal := S.abs_al_le S.θ r
  have h2 : |S.Vc ω r + S.w ω r * S.U ω r| ≤ S.L + S.K * S.LX := by
    refine (abs_add_le _ _).trans (add_le_add (S.abs_Vc_le ω r) ?_)
    rw [abs_mul]
    exact mul_le_mul (S.abs_w_le ω r) (S.abs_U_le ω r) (abs_nonneg _)
      (by have := S.hK; linarith)
  have h3 : |S.al S.θ r * (S.Vc ω r + S.w ω r * S.U ω r)| ≤ S.L + S.K * S.LX := by
    rw [abs_mul]
    calc _ ≤ 1 * (S.L + S.K * S.LX) :=
          mul_le_mul hal h2 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  exact (abs_add_le _ _).trans (add_le_add h1 h3)

theorem ii_LinU (ω : Paper.BrownianSample) (a b : ℝ) :
    IntervalIntegrable (S.LinU ω) volume a b :=
  ii_bdd (S.measurable_LinU ω) _ (S.abs_LinU_le ω) a b

theorem U_eq (ω : Paper.BrownianSample) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    S.U ω s = ∫ r in 0..s, S.β ^ 2 * S.LinU ω r := by
  set R := ∫ r in 0..s, S.β ^ 2 * S.LinU ω r
  have hc : 0 ≤ 1 + S.Eg + S.β ^ 2 * S.K * S.Eg := by
    have := S.Eg_pos; have := S.hK; positivity
  have hlim : Tendsto (fun t => (1 + S.Eg + S.β ^ 2 * S.K * S.Eg) * S.σ ω t) S.Fθ (𝓝 0) := by
    simpa using (S.tendsto_σ ω).const_mul (1 + S.Eg + S.β ^ 2 * S.K * S.Eg)
  have key : |S.U ω s - R| ≤ 0 := by
    apply ge_of_tendsto hlim
    refine Eventually.of_forall fun t => ?_

    have hDt : S.D ω t s = ∫ r in 0..s, (S.β ^ 2 * S.Lin ω t r + S.ρ ω t r) := by
      rw [S.D_eq ω t hs]
      congr 1; funext r; simp only [ρ]; ring
    have hsplit : S.D ω t s - R = ∫ r in 0..s, (S.β ^ 2 * (S.al S.θ r * (S.w ω r *
        (S.D ω t r - S.U ω r))) + S.ρ ω t r) := by
      rw [hDt, ← intervalIntegral.integral_sub (((S.ii_Lin ω t 0 s).const_mul _).add
        (S.ii_ρ ω t 0 s)) ((S.ii_LinU ω 0 s).const_mul _)]
      congr 1; funext r; simp only [Lin, LinU]; ring
    have hi1 : IntervalIntegrable (fun r => S.β ^ 2 * (S.al S.θ r * (S.w ω r *
        (S.D ω t r - S.U ω r)))) volume 0 s := by
      have : IntervalIntegrable (fun r => S.al S.θ r * (S.w ω r * S.D ω t r) -
          S.al S.θ r * (S.w ω r * S.U ω r)) volume 0 s := by
        apply IntervalIntegrable.sub
        · exact (ii_bdd (S.measurable_al _) 1 (S.abs_al_le _) 0 s).mul_continuousOn
            ((S.continuous_w ω).mul (S.continuous_D ω t)).continuousOn
        · exact ii_bdd ((S.measurable_al _).mul ((S.continuous_w ω).measurable.mul
            (S.measurable_U ω))) (S.K * S.LX) (fun r => by
              show |S.al S.θ r * (S.w ω r * S.U ω r)| ≤ S.K * S.LX
              rw [abs_mul, abs_mul]
              have := S.abs_al_le S.θ r; have := S.abs_w_le ω r; have := S.abs_U_le ω r
              have := abs_nonneg (S.al S.θ r); have := abs_nonneg (S.w ω r)
              have := abs_nonneg (S.U ω r)
              have : 0 ≤ S.K := by linarith [S.hK]
              calc _ ≤ 1 * (S.K * S.LX) := by gcongr
                _ = _ := one_mul _) 0 s
      convert this.const_mul (S.β ^ 2) using 1
      funext r; ring
    have hb : |S.D ω t s - R| ≤ S.β ^ 2 * S.K * (S.σ ω t * S.Eg) + S.σ ω t := by
      rw [hsplit]
      have hi3 : IntervalIntegrable (fun r => S.β ^ 2 * S.K * (S.σ ω t * S.Eg) +
          |S.ρ ω t r|) volume 0 s := intervalIntegrable_const.add (S.ii_ρ ω t 0 s).abs
      refine (int_abs_le hs.1 (hi1.add (S.ii_ρ ω t 0 s)) hi3 (fun r hr => ?_)).trans ?_
      · have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans hs.2⟩
        have hdu := S.D_U_bound ω t hrI
        have h1 : |S.β ^ 2 * (S.al S.θ r * (S.w ω r * (S.D ω t r - S.U ω r)))| ≤
            S.β ^ 2 * S.K * (S.σ ω t * S.Eg) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
          have := S.abs_al_le S.θ r; have := S.abs_w_le ω r
          have := abs_nonneg (S.al S.θ r); have := abs_nonneg (S.w ω r)
          have := abs_nonneg (S.D ω t r - S.U ω r)
          have := sq_nonneg S.β
          have : 0 ≤ S.K := by linarith [S.hK]
          calc S.β ^ 2 * (|S.al S.θ r| * (|S.w ω r| * |S.D ω t r - S.U ω r|)) ≤
              S.β ^ 2 * (1 * (S.K * (S.σ ω t * S.Eg))) := by gcongr
            _ = _ := by ring
        exact (abs_add_le _ _).trans (add_le_add h1 le_rfl)
      · rw [intervalIntegral.integral_add intervalIntegrable_const (S.ii_ρ ω t 0 s).abs,
          intervalIntegral.integral_const]
        have := S.int_le_σ ω t hs
        have hσ0 := S.σ_nonneg ω t
        have hc0 : 0 ≤ S.β ^ 2 * S.K * (S.σ ω t * S.Eg) := by
          have := S.Eg_pos; have := S.hK; positivity
        simp only [sub_zero, smul_eq_mul]
        nlinarith [hs.2, hs.1]
    have hdu := S.D_U_bound ω t hs
    calc |S.U ω s - R| ≤ |S.D ω t s - S.U ω s| + |S.D ω t s - R| := by
          rw [abs_sub_comm (S.D ω t s)]
          exact abs_sub_le _ _ _
      _ ≤ S.σ ω t * S.Eg + (S.β ^ 2 * S.K * (S.σ ω t * S.Eg) + S.σ ω t) := add_le_add hdu hb
      _ = _ := by ring
  have := abs_nonneg (S.U ω s - R)
  have h0 : S.U ω s - R = 0 := abs_eq_zero.mp (le_antisymm key this)
  linarith

theorem cs_sq {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ r in (0:ℝ)..1, |g r|) ^ 2 ≤ ∫ r in (0:ℝ)..1, g r ^ 2 := by
  set a := ∫ r in (0:ℝ)..1, |g r|
  have h0 : 0 ≤ ∫ r in (0:ℝ)..1, (|g r| - a) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have he : (fun r => (|g r| - a) ^ 2) = fun r => (g r ^ 2 - 2 * a * |g r|) + a ^ 2 := by
    funext r; rw [sub_sq, sq_abs]; ring
  have hi1 : IntervalIntegrable (fun r => g r ^ 2) volume 0 1 := (hg.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun r => 2 * a * |g r|) volume 0 1 :=
    (hg.abs.intervalIntegrable _ _).const_mul _
  rw [he, intervalIntegral.integral_add (hi1.sub hi2) intervalIntegrable_const,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at h0
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h0
  nlinarith

def P (r : ℝ) : ℝ := scalarCDFPrimitive S.μ S.ν r

def T (ω : Paper.BrownianSample) (s : ℝ) : ℝ := S.U ω s + S.β ^ 2 * S.P (cl s) * S.m ω s

def Qc (ω : Paper.BrownianSample) (r : ℝ) : ℝ :=
  S.P (cl r) * Mc S.β (S.mix S.θ) r ω + Fc S.β (S.mix S.θ) S.μ S.ν r ω

def E4' (ω : Paper.BrownianSample) (r : ℝ) : ℝ :=
  S.Vc ω r - S.β ^ 2 * S.P (cl r) * (S.m ω r * S.w ω r)

def W (ω : Paper.BrownianSample) (s : ℝ) : ℝ :=
  ∫ r in 0..s, S.β ^ 2 * (S.al S.θ r * (S.w ω r * S.T ω r))

theorem abs_Pcl_le (r : ℝ) : |S.P (cl r)| ≤ 1 := abs_P_le S.μ S.ν (cl_mem r)

theorem continuous_Pcl : Continuous (fun r => S.P (cl r)) :=
  (continuous_P S.μ S.ν).comp continuous_cl

theorem m_eq_Mc (ω : Paper.BrownianSample) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    S.m ω r = Mc S.β (S.mix S.θ) r ω := by
  unfold Mc; rw [cl_of_mem hr]; rfl

theorem measurable_T (ω : Paper.BrownianSample) : Measurable (S.T ω) :=
  (S.measurable_U ω).add ((continuous_const.mul S.continuous_Pcl).mul
    (S.continuous_m ω)).measurable

theorem abs_T_le (ω : Paper.BrownianSample) (s : ℝ) : |S.T ω s| ≤ S.LX + S.β ^ 2 * S.K := by
  unfold T
  refine (abs_add_le _ _).trans (add_le_add (S.abs_U_le ω s) ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have := S.abs_Pcl_le s; have := S.abs_m_le ω s
  have := abs_nonneg (S.P (cl s)); have := abs_nonneg (S.m ω s); have := sq_nonneg S.β
  calc S.β ^ 2 * |S.P (cl s)| * |S.m ω s| ≤ S.β ^ 2 * 1 * S.K := by gcongr
    _ = _ := by ring

theorem measurable_E4' (ω : Paper.BrownianSample) : Measurable (S.E4' ω) :=
  (S.measurable_Vc ω).sub ((continuous_const.mul S.continuous_Pcl).mul
    ((S.continuous_m ω).mul (S.continuous_w ω))).measurable

theorem abs_E4'_le (ω : Paper.BrownianSample) (r : ℝ) :
    |S.E4' ω r| ≤ S.L + S.β ^ 2 * S.K ^ 2 := by
  unfold E4'
  refine (abs_sub _ _).trans (add_le_add (S.abs_Vc_le ω r) ?_)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have := S.abs_Pcl_le r; have := S.abs_m_le ω r; have := S.abs_w_le ω r
  have := abs_nonneg (S.P (cl r)); have := abs_nonneg (S.m ω r); have := abs_nonneg (S.w ω r)
  have := sq_nonneg S.β; have : 0 ≤ S.K := by linarith [S.hK]
  calc S.β ^ 2 * |S.P (cl r)| * (|S.m ω r| * |S.w ω r|) ≤ S.β ^ 2 * 1 * (S.K * S.K) := by
        gcongr
    _ = _ := by ring

theorem abs_E4'_le_E4 (ω : Paper.BrownianSample) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    |S.E4' ω r| ≤ S.E4 := by
  have h := S.hVP r hr (S.X S.θ ω r)
  unfold E4' Vc P
  rw [cl_of_mem hr]
  exact h

theorem ii_alwT (ω : Paper.BrownianSample) (a b : ℝ) :
    IntervalIntegrable (fun r => S.β ^ 2 * (S.al S.θ r * (S.w ω r * S.T ω r))) volume a b := by
  apply ii_bdd (((S.measurable_al _).mul ((S.continuous_w ω).measurable.mul
    (S.measurable_T ω))).const_mul _) (S.β ^ 2 * (S.K * (S.LX + S.β ^ 2 * S.K)))
  intro r
  show |S.β ^ 2 * (S.al S.θ r * (S.w ω r * S.T ω r))| ≤ _
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have := S.abs_al_le S.θ r; have := S.abs_w_le ω r; have := S.abs_T_le ω r
  have := abs_nonneg (S.al S.θ r); have := abs_nonneg (S.w ω r); have := abs_nonneg (S.T ω r)
  have := sq_nonneg S.β; have : 0 ≤ S.K := by linarith [S.hK]
  calc S.β ^ 2 * (|S.al S.θ r| * (|S.w ω r| * |S.T ω r|)) ≤
      S.β ^ 2 * (1 * (S.K * (S.LX + S.β ^ 2 * S.K))) := by gcongr
    _ = _ := by ring

theorem ii_alE4 (ω : Paper.BrownianSample) (a b : ℝ) :
    IntervalIntegrable (fun r => S.β ^ 2 * (S.al S.θ r * S.E4' ω r)) volume a b := by
  apply ii_bdd (((S.measurable_al _).mul (S.measurable_E4' ω)).const_mul _)
    (S.β ^ 2 * (S.L + S.β ^ 2 * S.K ^ 2))
  intro r
  show |S.β ^ 2 * (S.al S.θ r * S.E4' ω r)| ≤ _
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have := S.abs_al_le S.θ r; have := S.abs_E4'_le ω r
  have := abs_nonneg (S.al S.θ r); have := abs_nonneg (S.E4' ω r); have := sq_nonneg S.β
  calc S.β ^ 2 * (|S.al S.θ r| * |S.E4' ω r|) ≤
      S.β ^ 2 * (1 * (S.L + S.β ^ 2 * S.K ^ 2)) := by gcongr
    _ = _ := by ring

theorem continuous_W (ω : Paper.BrownianSample) : Continuous (S.W ω) :=
  intervalIntegral.continuous_primitive (fun a b => S.ii_alwT ω a b) 0

theorem Qc_eq (ω : Paper.BrownianSample) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    S.Qc ω s = S.P s * S.m ω s + ∫ r in 0..s, Dl S.μ S.ν r * S.m ω r := by
  unfold Qc Fc
  rw [cl_of_mem hs, S.m_eq_Mc ω hs]
  congr 1
  unfold F
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs.1] at hr
  simp only [S.m_eq_Mc ω (⟨hr.1, hr.2.trans hs.2⟩ : r ∈ Icc (0:ℝ) 1)]

theorem T_eq (ω : Paper.BrownianSample) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    S.T ω s = S.β ^ 2 * S.Qc ω s +
      (∫ r in 0..s, S.β ^ 2 * (S.al S.θ r * S.E4' ω r)) + S.W ω s := by
  have hU := S.U_eq ω hs
  have hDm : IntervalIntegrable (fun r => S.β ^ 2 * (Dl S.μ S.ν r * S.m ω r)) volume 0 s :=
    (ii_bdd ((measurable_Dl _ _).mul (S.continuous_m ω).measurable) S.K
      (fun r => Dl_mul_bdd S.μ S.ν (S.abs_m_le ω) r) 0 s).const_mul _
  have hsplit : (∫ r in 0..s, S.β ^ 2 * S.LinU ω r) =
      S.β ^ 2 * (∫ r in 0..s, Dl S.μ S.ν r * S.m ω r) +
        (∫ r in 0..s, S.β ^ 2 * (S.al S.θ r * S.E4' ω r)) + S.W ω s := by
    unfold W
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hDm
      (S.ii_alE4 ω 0 s), ← intervalIntegral.integral_add (hDm.add (S.ii_alE4 ω 0 s))
      (S.ii_alwT ω 0 s)]
    congr 1; funext r
    simp only [LinU, E4', T]
    ring
  unfold T
  rw [cl_of_mem hs, S.Qc_eq ω hs, hU, hsplit]
  ring

theorem abs_T_le_W (ω : Paper.BrownianSample) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |S.T ω s| ≤ S.β ^ 2 * |S.Qc ω s| + S.β ^ 2 * S.E4 + |S.W ω s| := by
  rw [S.T_eq ω hs]
  have hA : |∫ r in 0..s, S.β ^ 2 * (S.al S.θ r * S.E4' ω r)| ≤ S.β ^ 2 * S.E4 := by
    apply abs_integral_le_bdd _ hs
    intro x hx
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have := S.abs_al_le S.θ x; have := S.abs_E4'_le_E4 ω hx
    have := abs_nonneg (S.al S.θ x); have := abs_nonneg (S.E4' ω x); have := sq_nonneg S.β
    calc S.β ^ 2 * (|S.al S.θ x| * |S.E4' ω x|) ≤ S.β ^ 2 * (1 * S.E4) := by gcongr
      _ = _ := by ring
  have h1 : |S.β ^ 2 * S.Qc ω s| = S.β ^ 2 * |S.Qc ω s| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc _ ≤ |S.β ^ 2 * S.Qc ω s| + |∫ r in 0..s, S.β ^ 2 * (S.al S.θ r * S.E4' ω r)| +
        |S.W ω s| := abs_add_three _ _ _
    _ ≤ S.β ^ 2 * |S.Qc ω s| + S.β ^ 2 * S.E4 + |S.W ω s| := by rw [h1]; gcongr

theorem continuous_Qc (ω : Paper.BrownianSample) : Continuous (S.Qc ω) :=
  (S.continuous_Pcl.mul (continuous_Mc _ _ ω)).add (continuous_Fc _ _ _ _ ω)

theorem E4_nonneg : 0 ≤ S.E4 := (abs_nonneg _).trans (S.hVP 0 ⟨le_rfl, zero_le_one⟩ 0)

theorem T_sq_le (ω : Paper.BrownianSample) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    S.T ω s ^ 2 ≤ 3 * (S.β ^ 4 * S.Qc ω s ^ 2 +
      (S.β ^ 4 * S.K * S.Eg) ^ 2 * (∫ r in (0:ℝ)..1, S.Qc ω r ^ 2) +
      ((S.β ^ 2 + S.β ^ 4 * S.K * S.Eg) * S.E4) ^ 2) := by
  set Z := ∫ r in (0:ℝ)..1, |S.Qc ω r|
  have hZ0 : 0 ≤ Z := intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
  have hE40 := S.E4_nonneg
  have hK0 : 0 ≤ S.K := by linarith [S.hK]
  have hb2 : 0 ≤ S.β ^ 2 := sq_nonneg _
  have hDn : 0 ≤ S.β ^ 2 * S.K * (S.β ^ 2 * Z + S.β ^ 2 * S.E4) := by positivity
  have hW := FRSB.integral_gronwall_exp_bound (fun u => |S.W ω u|) (S.continuous_W ω).abs
    (S.β ^ 2 * S.K * (S.β ^ 2 * Z + S.β ^ 2 * S.E4)) (S.β ^ 2 * S.K) hDn (by positivity)
    (fun _ _ => abs_nonneg _) (fun u hu => by
      show |S.W ω u| ≤ _
      have hWu : S.W ω u = ∫ r in 0..u, S.β ^ 2 * (S.al S.θ r * (S.w ω r * S.T ω r)) := rfl
      rw [hWu]
      have hi : IntervalIntegrable (fun r => S.β ^ 2 * S.K * (S.β ^ 2 * |S.Qc ω r| +
          S.β ^ 2 * S.E4 + |S.W ω r|)) volume 0 u :=
        (((((S.continuous_Qc ω).abs.const_mul _).add continuous_const).add
          (S.continuous_W ω).abs).intervalIntegrable _ _).const_mul _
      refine (int_abs_le hu.1 (S.ii_alwT ω 0 u) hi (fun r hr => ?_)).trans ?_
      · have hrI : r ∈ Icc (0:ℝ) 1 := ⟨hr.1, hr.2.trans hu.2⟩
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hb2]
        have := S.abs_al_le S.θ r; have := S.abs_w_le ω r
        have := S.abs_T_le_W ω hrI
        have := abs_nonneg (S.al S.θ r); have := abs_nonneg (S.w ω r)
        have := abs_nonneg (S.T ω r)
        calc S.β ^ 2 * (|S.al S.θ r| * (|S.w ω r| * |S.T ω r|)) ≤
            S.β ^ 2 * (1 * (S.K * (S.β ^ 2 * |S.Qc ω r| + S.β ^ 2 * S.E4 + |S.W ω r|))) := by
              gcongr
          _ = _ := by ring
      · have hQi : IntervalIntegrable (fun r => |S.Qc ω r|) volume 0 u :=
          (S.continuous_Qc ω).abs.intervalIntegrable _ _
        have hWi : IntervalIntegrable (fun r => |S.W ω r|) volume 0 u :=
          (S.continuous_W ω).abs.intervalIntegrable _ _
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
          ((hQi.const_mul _).add intervalIntegrable_const) hWi,
          intervalIntegral.integral_add (hQi.const_mul _) intervalIntegrable_const,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        simp only [sub_zero, smul_eq_mul]
        have hQu : ∫ r in 0..u, |S.Qc ω r| ≤ Z :=
          intervalIntegral.integral_mono_interval le_rfl hu.1 hu.2
            (Eventually.of_forall fun _ => abs_nonneg _)
            ((S.continuous_Qc ω).abs.intervalIntegrable _ _)
        have h1 : u * (S.β ^ 2 * S.E4) ≤ S.β ^ 2 * S.E4 :=
          mul_le_of_le_one_left (by positivity) hu.2
        have h2 : S.β ^ 2 * (∫ r in 0..u, |S.Qc ω r|) ≤ S.β ^ 2 * Z :=
          mul_le_mul_of_nonneg_left hQu hb2
        have hc : 0 ≤ S.β ^ 2 * S.K := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add h2 h1) hc]) s hs
  have hT := S.abs_T_le_W ω hs
  have hZ2 : Z ^ 2 ≤ ∫ r in (0:ℝ)..1, S.Qc ω r ^ 2 := cs_sq (S.continuous_Qc ω)
  have hEg := S.Eg_pos

  set a := S.β ^ 2 * |S.Qc ω s|
  set b := S.β ^ 4 * S.K * S.Eg * Z
  set c := (S.β ^ 2 + S.β ^ 4 * S.K * S.Eg) * S.E4
  have hWs : |S.W ω s| ≤ S.β ^ 2 * S.K * (S.β ^ 2 * Z + S.β ^ 2 * S.E4) * S.Eg := hW
  have habc : |S.T ω s| ≤ a + b + c := by
    have : S.β ^ 2 * S.K * (S.β ^ 2 * Z + S.β ^ 2 * S.E4) * S.Eg =
        S.β ^ 4 * S.K * S.Eg * Z + S.β ^ 4 * S.K * S.Eg * S.E4 := by ring
    simp only [a, b, c]
    nlinarith
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hc : 0 ≤ c := by positivity
  have hsq : S.T ω s ^ 2 ≤ (a + b + c) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habc 2
  have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  have ha2 : a ^ 2 = S.β ^ 4 * S.Qc ω s ^ 2 := by
    simp only [a]; rw [mul_pow, sq_abs]; ring
  have hb2' : b ^ 2 ≤ (S.β ^ 4 * S.K * S.Eg) ^ 2 * ∫ r in (0:ℝ)..1, S.Qc ω r ^ 2 := by
    have : b ^ 2 = (S.β ^ 4 * S.K * S.Eg) ^ 2 * Z ^ 2 := by simp only [b]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
  calc S.T ω s ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := hsq.trans h3
    _ ≤ _ := by rw [ha2]; gcongr

theorem measurable_X_time (t : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    Measurable (fun ω => S.X t ω s) :=
  FRSB.measurable_optimalStateReal_time S.β S.hβ.ne' (S.mix t) hs

theorem measurable_U_omega {q : ℝ} : Measurable (fun ω => S.U ω q) :=
  measurable_of_tendsto_metrizable' S.Fθ
    (fun t => measurable_const.mul ((S.measurable_X_time t (cl_mem q)).sub
      (S.measurable_X_time S.θ (cl_mem q))))
    (tendsto_pi_nhds.mpr fun ω => S.tendsto_D ω q)

theorem abs_Qc_le (ω : Paper.BrownianSample) (r : ℝ) : |S.Qc ω r| ≤ 2 := by
  unfold Qc
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have := S.abs_Pcl_le r
  have := abs_Mc_le S.β (S.mix S.θ) r ω
  have := abs_Fc_le S.β (S.mix S.θ) S.μ S.ν r ω
  have := abs_nonneg (S.P (cl r))
  nlinarith [abs_nonneg (Mc S.β (S.mix S.θ) r ω)]

theorem measurable_Qc_joint : Measurable (Function.uncurry (fun r ω => S.Qc ω r)) :=
  ((S.continuous_Pcl.measurable.comp measurable_fst).mul (measurable_Mc_joint _ _)).add
    (measurable_Fc_joint _ _ _ _)

theorem measurable_Qc (r : ℝ) : Measurable (fun ω => S.Qc ω r) :=
  S.measurable_Qc_joint.comp (measurable_const.prodMk measurable_id)

theorem abs_Qc_sq_le (ω : Paper.BrownianSample) (r : ℝ) : |S.Qc ω r ^ 2| ≤ 4 := by
  rw [abs_pow]
  have := S.abs_Qc_le ω r
  nlinarith [abs_nonneg (S.Qc ω r)]

theorem E_Qc_le {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∫ ω, S.Qc ω r ^ 2 ∂canonicalBrownianMeasure ≤ S.β ^ 2 * ∫ u in (0:ℝ)..1, S.P u ^ 2 := by
  have h := E_Y_le S.β S.hβ.ne' (S.mix S.θ) S.μ S.ν hr
  have he : (fun ω => S.Qc ω r ^ 2) = fun ω => (scalarCDFPrimitive S.μ S.ν r *
      Mc S.β (S.mix S.θ) r ω + F S.β (S.mix S.θ) S.μ S.ν ω r) ^ 2 := by
    funext ω; unfold Qc Fc P; rw [cl_of_mem hr]
  rw [he]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
    (Eventually.of_forall fun _ => sq_nonneg _)
    ((continuous_P S.μ S.ν).pow 2 |>.intervalIntegrable _ _)

theorem final_L2 {q : ℝ} (hq : q ∈ Icc (0:ℝ) 1) :
    MemLp (fun ω => S.U ω q + S.β ^ 2 * scalarCDFPrimitive S.μ S.ν q *
      FRSB.M S.β (S.mix S.θ) q ω) 2 canonicalBrownianMeasure ∧
    ∫ ω, (S.U ω q + S.β ^ 2 * scalarCDFPrimitive S.μ S.ν q *
      FRSB.M S.β (S.mix S.θ) q ω) ^ 2 ∂canonicalBrownianMeasure ≤
      3 * (S.β ^ 4 * (S.β ^ 2 * ∫ u in (0:ℝ)..1, S.P u ^ 2) +
        (S.β ^ 4 * S.K * S.Eg) ^ 2 * (S.β ^ 2 * ∫ u in (0:ℝ)..1, S.P u ^ 2) +
        ((S.β ^ 2 + S.β ^ 4 * S.K * S.Eg) * S.E4) ^ 2) := by
  have hpt : ∀ ω, S.U ω q + S.β ^ 2 * scalarCDFPrimitive S.μ S.ν q *
      FRSB.M S.β (S.mix S.θ) q ω = S.T ω q := by
    intro ω; unfold T P; rw [cl_of_mem hq]; rfl
  simp only [hpt]
  have hTm : Measurable (fun ω => S.T ω q) := by
    unfold T
    exact S.measurable_U_omega.add (measurable_const.mul
      (FRSB.measurable_M S.β (S.mix S.θ) q hq))
  have hTb := fun ω => S.abs_T_le ω q
  refine ⟨MemLp.of_bound hTm.aestronglyMeasurable (S.LX + S.β ^ 2 * S.K)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hTb ω), ?_⟩
  set N2 := ∫ u in (0:ℝ)..1, S.P u ^ 2
  set c := (S.β ^ 4 * S.K * S.Eg) ^ 2
  set d := ((S.β ^ 2 + S.β ^ 4 * S.K * S.Eg) * S.E4) ^ 2
  have iQ : Integrable (fun ω => S.Qc ω q ^ 2) canonicalBrownianMeasure :=
    integrable_bdd ((S.measurable_Qc q).pow_const 2) 4 (fun ω => S.abs_Qc_sq_le ω q)
  have hIm : Measurable (fun ω => ∫ r in (0:ℝ)..1, S.Qc ω r ^ 2) :=
    measurable_int (fun r ω => S.Qc ω r ^ 2) (S.measurable_Qc_joint.pow_const 2) zero_le_one
  have iI : Integrable (fun ω => ∫ r in (0:ℝ)..1, S.Qc ω r ^ 2) canonicalBrownianMeasure :=
    integrable_bdd hIm 4 (fun ω => abs_integral_le_bdd 4 ⟨zero_le_one, le_rfl⟩
      (fun x _ => S.abs_Qc_sq_le ω x))
  have iR : Integrable (fun ω => 3 * (S.β ^ 4 * S.Qc ω q ^ 2 +
      c * (∫ r in (0:ℝ)..1, S.Qc ω r ^ 2) + d)) canonicalBrownianMeasure :=
    (((iQ.const_mul _).add (iI.const_mul _)).add (integrable_const _)).const_mul _
  have iT : Integrable (fun ω => S.T ω q ^ 2) canonicalBrownianMeasure :=
    integrable_bdd (hTm.pow_const 2) ((S.LX + S.β ^ 2 * S.K) ^ 2) (fun ω => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hTb ω) 2)
  have hEq : ∫ ω, 3 * (S.β ^ 4 * S.Qc ω q ^ 2 + c * (∫ r in (0:ℝ)..1, S.Qc ω r ^ 2) + d)
      ∂canonicalBrownianMeasure = 3 * (S.β ^ 4 * (∫ ω, S.Qc ω q ^ 2 ∂canonicalBrownianMeasure) +
        c * (∫ ω, (∫ r in (0:ℝ)..1, S.Qc ω r ^ 2) ∂canonicalBrownianMeasure) + d) := by
    have i12 : Integrable (fun ω => S.β ^ 4 * S.Qc ω q ^ 2 +
        c * ∫ r in (0:ℝ)..1, S.Qc ω r ^ 2) canonicalBrownianMeasure := (iQ.const_mul _).add (iI.const_mul _)
    rw [integral_const_mul, integral_add i12
      (integrable_const _), integral_add (iQ.const_mul _) (iI.const_mul _),
      integral_const_mul, integral_const_mul, integral_const]
    simp
  refine (integral_mono iT iR (fun ω => S.T_sq_le ω hq)).trans ?_
  rw [hEq]
  · have h1 := S.E_Qc_le hq
    have h2 : ∫ ω, (∫ r in (0:ℝ)..1, S.Qc ω r ^ 2) ∂canonicalBrownianMeasure ≤ S.β ^ 2 * N2 := by
      rw [swap_int (fun r ω => S.Qc ω r ^ 2) (S.measurable_Qc_joint.pow_const 2) 4
        (fun r ω => S.abs_Qc_sq_le ω r) zero_le_one]
      have hle := intervalIntegral.integral_mono_on (μ := volume)
        (f := fun r => ∫ ω, S.Qc ω r ^ 2 ∂canonicalBrownianMeasure)
        (g := fun _ => S.β ^ 2 * N2) zero_le_one ?_ intervalIntegrable_const
        (fun r hr => S.E_Qc_le hr)
      · simpa using hle
      · apply ii_bdd _ 4
        · intro r
          rw [abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)]
          have := integral_mono (S.measurable_Qc r |>.pow_const 2 |> fun h =>
            integrable_bdd h 4 (fun ω => S.abs_Qc_sq_le ω r)) (integrable_const (4:ℝ))
            (fun ω => (le_abs_self _).trans (S.abs_Qc_sq_le ω r))
          simpa using this
        · exact (S.measurable_Qc_joint.pow_const 2).stronglyMeasurable.integral_prod_right'
            |>.measurable
    have hc : 0 ≤ c := sq_nonneg _
    have hb4 : 0 ≤ S.β ^ 4 := by positivity
    gcongr

end Setting

theorem iter2 (β : ℝ) (ρ : Paper.ParisiMeasure) (s x : ℝ) :
    iteratedDeriv 2 (fun y => parisiSpatialJet β ρ 1 s y ^ 2) x =
      2 * parisiSpatialJet β ρ 2 s x * parisiSpatialJet β ρ 2 s x + 2 * parisiSpatialJet β ρ 1 s x * parisiSpatialJet β ρ 3 s x := by
  rw [iteratedDeriv_succ]
  have h1 : iteratedDeriv 1 (fun y => parisiSpatialJet β ρ 1 s y ^ 2) =
      fun y => 2 * parisiSpatialJet β ρ 1 s y * parisiSpatialJet β ρ 2 s y := funext fun y => iter1 β ρ s y
  rw [h1]
  have h := ((jet_hasDerivAt β ρ 1 s x le_rfl).const_mul 2).mul
    (jet_hasDerivAt β ρ 2 s x (by norm_num))
  exact h.deriv

theorem iter_bound (β : ℝ) (ρ : Paper.ParisiMeasure) (s x K : ℝ)
    (hj : |parisiSpatialJet β ρ 1 s x| ≤ K ∧ |parisiSpatialJet β ρ 2 s x| ≤ K ∧ |parisiSpatialJet β ρ 3 s x| ≤ K) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2) :
    |iteratedDeriv j (fun y => parisiSpatialJet β ρ 1 s y ^ 2) x| ≤ 4 * K ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := hj
  have a1 := abs_nonneg (parisiSpatialJet β ρ 1 s x)
  have a2 := abs_nonneg (parisiSpatialJet β ρ 2 s x)
  have a3 := abs_nonneg (parisiSpatialJet β ρ 3 s x)
  have hK : 0 ≤ K := a1.trans h1
  interval_cases j
  · rw [iter1, abs_mul, abs_mul, abs_two]
    have : |parisiSpatialJet β ρ 1 s x| * |parisiSpatialJet β ρ 2 s x| ≤ K * K := mul_le_mul h1 h2 a2 hK
    nlinarith
  · rw [iter2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
    have e1 : |parisiSpatialJet β ρ 2 s x| * |parisiSpatialJet β ρ 2 s x| ≤ K * K := mul_le_mul h2 h2 a2 hK
    have e2 : |parisiSpatialJet β ρ 1 s x| * |parisiSpatialJet β ρ 3 s x| ≤ K * K := mul_le_mul h1 h3 a3 hK
    nlinarith

theorem int_abs_P_le_one (μ ν : Paper.ParisiMeasure) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∫ t in r..1, |scalarCDFPrimitive μ ν t| ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) hr.2
    ((continuous_P μ ν).abs.intervalIntegrable r 1) (intervalIntegrable_const (c := (1:ℝ)))
    (fun t ht => abs_P_le μ ν ⟨hr.1.trans ht.1, ht.2⟩)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  linarith [hr.1]

theorem int_abs_P_le_L2 (μ ν : Paper.ParisiMeasure) {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) :
    ∫ t in r..1, |scalarCDFPrimitive μ ν t| ≤ scalarCDFPrimitiveL2 μ ν := by
  have hc := continuous_P μ ν
  have h1 : ∫ t in r..1, |scalarCDFPrimitive μ ν t| ≤ ∫ t in (0:ℝ)..1, |scalarCDFPrimitive μ ν t| :=
    intervalIntegral.integral_mono_interval hr.1 hr.2 le_rfl
      (Eventually.of_forall fun _ => abs_nonneg _) (hc.abs.intervalIntegrable _ _)
  have h2 := Setting.cs_sq hc
  have h0 : 0 ≤ ∫ t in (0:ℝ)..1, |scalarCDFPrimitive μ ν t| :=
    intervalIntegral.integral_nonneg zero_le_one (fun _ _ => abs_nonneg _)
  refine h1.trans ?_
  unfold scalarCDFPrimitiveL2
  exact Real.le_sqrt_of_sq_le h2

end SKUpper.KVI42

open SKUpper.KVI42 in
public theorem SKUpper.positiveMultiplierExcessCompensatedFlowStability_of_deps :
    SKUpper.PositiveMultiplierExcessGridMixtureDerivativeStatement →
    SKUpper.ScalarStateNativeStatement → SKUpper.ScalarJetsNativeStatement →
    SKUpper.PositiveMultiplierExcessCompensatedFlowStabilityStatement := by
  intro H hstate hjets β hβ1
  have hβ : 0 < β := by linarith
  obtain ⟨C0, hC0, hH⟩ := H β hβ1
  obtain ⟨K, hK, hjet⟩ := jet_bound β hβ hjets
  set Eg := Real.exp (β ^ 2 * K)
  refine ⟨3 * (β ^ 4 * β ^ 2 + (β ^ 4 * K * Eg) ^ 2 * β ^ 2 +
    ((β ^ 2 + β ^ 4 * K * Eg) * C0) ^ 2), by positivity, ?_⟩
  intro μ ν n mix hmix θ hθ q hq
  obtain ⟨mix', v, hmix', hv⟩ := hH μ ν n
  set μn := Paper.parisiGridMeasure μ n
  set νn := Paper.parisiGridMeasure ν n
  have heq : ∀ t ∈ Icc (0:ℝ) 1, mix' t = mix t := fun t ht =>
    FRSB.eq_of_parisiCDF_ae_eq (mix' t) (mix t) (Eventually.of_forall fun r => by
      rw [hmix'.2.2 t ht r, hmix.2.2 t ht r])
  set L := 2 * β ^ 2 * K ^ 2 + C0
  have hL : 0 ≤ L := by positivity

  have hder : ∀ θ' ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, ∀ x (j : ℕ), j ≤ 2 →
      HasDerivWithinAt (fun t => parisiSpatialJet β (mix t) j r x) (v θ' j r x) (Icc 0 1) θ' ∧
      |v θ' j r x - β ^ 2 / 2 * scalarCDFPrimitive μn νn r *
        iteratedDeriv j (fun y => (parisiSpatialJet β (mix θ') 1 r y) ^ 2) x| ≤
        C0 * ∫ t in r..1, |scalarCDFPrimitive μn νn t| := by
    intro θ' hθ' r hr x j hj
    have h := hv θ' hθ' r hr x j hj
    dsimp only at h
    rw [heq θ' hθ'] at h
    refine ⟨h.1.congr (fun t ht => by simp only [heq t ht]) (by simp only [heq θ' hθ']), h.2⟩
  have hvb : ∀ θ' ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc (0:ℝ) 1, ∀ x (j : ℕ), 1 ≤ j → j ≤ 2 →
      |v θ' j r x| ≤ L := by
    intro θ' hθ' r hr x j hj1 hj2
    have h := (hder θ' hθ' r hr x j hj2).2
    have hP := abs_P_le μn νn hr
    have hI := iter_bound β (mix θ') r x K (hjet _ r x) j hj1 hj2
    have hint := int_abs_P_le_one μn νn hr
    have hb : |β ^ 2 / 2 * scalarCDFPrimitive μn νn r *
        iteratedDeriv j (fun y => (parisiSpatialJet β (mix θ') 1 r y) ^ 2) x| ≤ 2 * β ^ 2 * K ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ β ^ 2 / 2)]
      have := abs_nonneg (scalarCDFPrimitive μn νn r)
      have := abs_nonneg (iteratedDeriv j (fun y => (parisiSpatialJet β (mix θ') 1 r y) ^ 2) x)
      calc β ^ 2 / 2 * |scalarCDFPrimitive μn νn r| *
          |iteratedDeriv j (fun y => (parisiSpatialJet β (mix θ') 1 r y) ^ 2) x| ≤
          β ^ 2 / 2 * 1 * (4 * K ^ 2) := by gcongr
        _ = _ := by ring
    have hc : C0 * ∫ t in r..1, |scalarCDFPrimitive μn νn t| ≤ C0 :=
      (mul_le_mul_of_nonneg_left hint hC0.le).trans (le_of_eq (mul_one _))
    have := abs_sub_abs_le_abs_sub (v θ' j r x) (β ^ 2 / 2 * scalarCDFPrimitive μn νn r *
        iteratedDeriv j (fun y => (parisiSpatialJet β (mix θ') 1 r y) ^ 2) x)
    linarith
  have hlip : ∀ j : ℕ, 1 ≤ j → j ≤ 2 → ∀ t ∈ Icc (0:ℝ) 1, ∀ t' ∈ Icc (0:ℝ) 1,
      ∀ r ∈ Icc (0:ℝ) 1, ∀ x, |parisiSpatialJet β (mix t) j r x - parisiSpatialJet β (mix t') j r x| ≤ L * |t - t'| :=
    fun j hj1 hj2 t ht t' ht' r hr x =>
      lip_of_deriv (f := fun t => parisiSpatialJet β (mix t) j r x) (f' := fun t => v t j r x)
        (fun s hs => (hder s hs r hr x j hj2).1) (fun s hs => hvb s hs r hr x j hj1 hj2) ht ht'
  set N := scalarCDFPrimitiveL2 μn νn
  let S : Setting :=
    { β := β, hβ := hβ, stateEquation := hstate.1, K := K, hK := hK, hjet := hjet,
      L := L, hL := hL, mix := mix,
      μ := μn, ν := νn,
      hcdf := fun t ht r => by rw [hmix.2.2 t ht r]; rfl,
      hlip1 := hlip 1 le_rfl (by norm_num),
      hlip2 := hlip 2 (by norm_num) le_rfl,
      θ := θ, hθ := hθ, V := fun r x => v θ 1 r x,
      hV := fun r hr x => (hder θ hθ r hr x 1 (by norm_num)).1,
      hVb := fun r hr x => hvb θ hθ r hr x 1 le_rfl (by norm_num),
      E4 := C0 * N,
      hVP := fun r hr x => by
        have h := (hder θ hθ r hr x 1 (by norm_num)).2
        rw [iter1] at h
        have he : β ^ 2 / 2 * scalarCDFPrimitive μn νn r *
            (2 * parisiSpatialJet β (mix θ) 1 r x * parisiSpatialJet β (mix θ) 2 r x) =
            β ^ 2 * scalarCDFPrimitive μn νn r * (parisiSpatialJet β (mix θ) 1 r x * parisiSpatialJet β (mix θ) 2 r x) := by
          ring
        rw [he] at h
        exact h.trans (mul_le_mul_of_nonneg_left (int_abs_P_le_L2 μn νn hr) hC0.le) }
  refine ⟨fun ω => S.U ω q, fun ω => S.hasDeriv_U ω hq, ?_⟩
  obtain ⟨h1, h2⟩ := S.final_L2 hq
  refine ⟨h1, h2.trans (le_of_eq ?_)⟩
  have hN2 : (∫ u in (0:ℝ)..1, S.P u ^ 2) = N ^ 2 := by
    have h0 : 0 ≤ ∫ u in (0:ℝ)..1, scalarCDFPrimitive μn νn u ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
    show (∫ u in (0:ℝ)..1, scalarCDFPrimitive μn νn u ^ 2) =
      (Real.sqrt (∫ u in (0:ℝ)..1, scalarCDFPrimitive μn νn u ^ 2)) ^ 2
    rw [Real.sq_sqrt h0]
  rw [hN2]
  simp only [S, Setting.Eg]
  ring

example : type_of% @SKUpper.positiveMultiplierExcessCompensatedFlowStability_of_deps =
    (SKUpper.PositiveMultiplierExcessGridMixtureDerivativeStatement →
      SKUpper.ScalarStateNativeStatement → SKUpper.ScalarJetsNativeStatement →
      SKUpper.PositiveMultiplierExcessCompensatedFlowStabilityStatement) := rfl
