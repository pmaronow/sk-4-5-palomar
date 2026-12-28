module
public import ShortThermalKernels

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

def CutoffMassBound (ν : Measure Level) (v C : ℝ) : Prop :=
  ∀ t ∈ Icc v (1 : ℝ), ν.real {q | (q : ℝ) ≤ t} ≤ C*t

def cutoffBand (v : ℝ) : Set Level := {q | v ≤ (q : ℝ)}

theorem cutoffBand_measurable (v : ℝ) : MeasurableSet (cutoffBand v) :=
  measurableSet_le measurable_const measurable_subtype_coe

theorem cutoffMass_total {ν : Measure Level} {v C : ℝ} (hν : CutoffMassBound ν v C)
    (hv : v ≤ 1) : ν.real univ ≤ C := by
  have h := hν 1 ⟨hv, le_rfl⟩
  have he : {q : Level | (q : ℝ) ≤ 1} = univ := Set.eq_univ_of_forall fun q => q.property.2
  rwa [he, mul_one] at h

theorem cutoffMass_of_larger {ν : Measure Level} {v C : ℝ} (hν : CutoffMassBound ν v C)
    {w : ℝ} (hw : v ≤ w) : CutoffMassBound ν w C :=
  fun t ht => hν t ⟨hw.trans ht.1, ht.2⟩

private theorem cutoffRpowMemLp {ν : Measure Level} [IsFiniteMeasure ν]
    {v b : ℝ} (hv : 0 < v) (hb : b ≤ 0) (r : ℝ≥0∞) :
    MemLp (fun q : Level => (max (q : ℝ) v) ^ b) r ν := by
  have hc : Continuous (fun q : Level => (max (q : ℝ) v) ^ b) :=
    (continuous_subtype_val.max continuous_const).rpow_const
      (fun q => Or.inl ((hv.trans_le (le_max_right (q : ℝ) v)).ne'))
  refine MemLp.of_bound hc.measurable.aestronglyMeasurable (v^b) (.of_forall fun q => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv.le.trans (le_max_right _ _)) _)]
  exact Real.rpow_le_rpow_of_nonpos hv (le_max_right _ _) hb

private theorem cutoffInvSqrtMemLp {ν : Measure Level} [IsFiniteMeasure ν]
    {v : ℝ} (hv : 0 < v) (r : ℝ≥0∞) :
    MemLp (fun q : Level => (√(max (q : ℝ) v))⁻¹) r ν := by
  have h := cutoffRpowMemLp (ν := ν) hv (by norm_num : (-1/2 : ℝ) ≤ 0) r
  have he (q : Level) : (max (q : ℝ) v)^(-1/2 : ℝ) = (√(max (q : ℝ) v))⁻¹ := by
    rw [show (-1/2 : ℝ) = -(1/2) by ring,
      Real.rpow_neg (hv.le.trans (le_max_right _ _)), ← Real.sqrt_eq_rpow]
  simpa only [he] using h

private theorem cutoffInvThreeHalvesMemLp {ν : Measure Level} [IsFiniteMeasure ν]
    {v : ℝ} (hv : 0 < v) (r : ℝ≥0∞) :
    MemLp (fun q : Level => (max (q : ℝ) v * √(max (q : ℝ) v))⁻¹) r ν := by
  have h := cutoffRpowMemLp (ν := ν) hv (by norm_num : (-3/2 : ℝ) ≤ 0) r
  have he (q : Level) : (max (q : ℝ) v)^(-3/2 : ℝ) =
      (max (q : ℝ) v * √(max (q : ℝ) v))⁻¹ := by
    have hp := hv.trans_le (le_max_right (q : ℝ) v)
    rw [show (-3/2 : ℝ) = -(1+1/2) by ring, Real.rpow_neg hp.le, Real.rpow_add hp,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  simpa only [he] using h

theorem cutoffInvMemLp {ν : Measure Level} [IsFiniteMeasure ν]
    {v : ℝ} (hv : 0 < v) (r : ℝ≥0∞) :
    MemLp (fun q : Level => (max (q : ℝ) v)⁻¹) r ν := by
  simpa only [Real.rpow_neg_one] using
    cutoffRpowMemLp (ν := ν) hv (by norm_num : (-1 : ℝ) ≤ 0) r

theorem cutoffInvSquareMemLp {ν : Measure Level} [IsFiniteMeasure ν]
    {v : ℝ} (hv : 0 < v) (r : ℝ≥0∞) :
    MemLp (fun q : Level => ((max (q : ℝ) v) ^ 2)⁻¹) r ν := by
  have h := cutoffRpowMemLp (ν := ν) hv (by norm_num : (-2 : ℝ) ≤ 0) r
  have he (q : Level) : (max (q : ℝ) v)^(-2 : ℝ) = ((max (q : ℝ) v) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (hv.le.trans (le_max_right _ _)),
      show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  simpa only [he] using h

theorem before_invSqrt {ν : Measure Level} [IsFiniteMeasure ν] {v C : ℝ} {q : Level}
    (hv : 0 < v) (hvq : v ≤ (q : ℝ)) (hC : 0 ≤ C) (hν : CutoffMassBound ν v C) :
    (∫ p in Iio q, (√(max (p : ℝ) v))⁻¹ ∂ν) ≤ 2*C*√(q : ℝ) := by
  refine (setIntegral_mono_set (t := Iic q)
    (((cutoffInvSqrtMemLp (ν := ν) hv 1).integrable le_rfl).integrableOn)
    (.of_forall fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) (.of_forall fun _ h => ?_)).trans ?_
  · exact le_of_lt h
  · exact cutoff_invSqrt_integral measurable_subtype_coe hv hvq hC
      (fun t ht => hν t ⟨ht.1, ht.2.trans q.property.2⟩)

theorem before_invThreeHalves {ν : Measure Level} [IsFiniteMeasure ν] {v C : ℝ} {q : Level}
    (hv : 0 < v) (hvq : v ≤ (q : ℝ)) (hC : 0 ≤ C) (hν : CutoffMassBound ν v C) :
    (∫ p in Iio q, (max (p : ℝ) v * √(max (p : ℝ) v))⁻¹ ∂ν) ≤ 3*C/√v := by
  refine (setIntegral_mono_set (t := Iic q)
    (((cutoffInvThreeHalvesMemLp (ν := ν) hv 1).integrable le_rfl).integrableOn)
    (.of_forall fun _ => inv_nonneg.mpr (mul_nonneg (hv.le.trans (le_max_right _ _))
      (Real.sqrt_nonneg _))) (.of_forall fun _ h => ?_)).trans ?_
  · exact le_of_lt h
  · exact cutoff_invThreeHalves_integral measurable_subtype_coe hv hvq hC
      (fun t ht => hν t ⟨ht.1, ht.2.trans q.property.2⟩)

theorem after_invSqrt {ν : Measure Level} [IsFiniteMeasure ν] {v C : ℝ} {q : Level}
    (hv : 0 < v) (hvq : v ≤ (q : ℝ)) (hC : 0 ≤ C) (hν : CutoffMassBound ν v C) :
    (∫ u in Ioi q, (√(u : ℝ))⁻¹ ∂ν) ≤ 2*C := by
  calc
    _ = ∫ u in Ioi q, (√(max (u : ℝ) v))⁻¹ ∂ν := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      simp only [max_eq_left (hvq.trans hu.le)]
    _ ≤ ∫ u, (√(max (u : ℝ) v))⁻¹ ∂ν :=
      setIntegral_le_integral ((cutoffInvSqrtMemLp hv 1).integrable le_rfl)
        (.of_forall fun _ => inv_nonneg.mpr (Real.sqrt_nonneg _))
    _ ≤ _ := by
      have h := cutoff_invSqrt_integral (ν := ν) (x := fun u : Level => (u : ℝ))
        measurable_subtype_coe hv (hvq.trans q.property.2) hC hν
      have he : {u : Level | (u : ℝ) ≤ 1} = univ := Set.eq_univ_of_forall fun u => u.property.2
      simpa only [he, setIntegral_univ, Real.sqrt_one, mul_one] using h

theorem cutoffBand_invSquare {ν : Measure Level} [IsFiniteMeasure ν] {v C : ℝ}
    (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C) (hν : CutoffMassBound ν v C) :
    (∫ q in cutoffBand v, ((q : ℝ)^2)⁻¹ ∂ν) ≤ 2*C/v := by
  calc
    _ = ∫ q in cutoffBand v, ((max (q : ℝ) v)^2)⁻¹ ∂ν := by
      apply setIntegral_congr_fun (cutoffBand_measurable _)
      intro q hq
      simp only [max_eq_left (show v ≤ (q : ℝ) from hq)]
    _ ≤ ∫ q, ((max (q : ℝ) v)^2)⁻¹ ∂ν :=
      setIntegral_le_integral ((cutoffInvSquareMemLp hv 1).integrable le_rfl)
        (.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _))
    _ ≤ _ := by
      have h := cutoff_invSquare_integral (ν := ν) (x := fun q : Level => (q : ℝ))
        measurable_subtype_coe hv hv1 hC hν
      have he : {q : Level | (q : ℝ) ≤ 1} = univ := Set.eq_univ_of_forall fun q => q.property.2
      simpa only [he, setIntegral_univ] using h

theorem cutoffBand_inv {ν : Measure Level} [IsFiniteMeasure ν] {v C : ℝ}
    (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C) (hν : CutoffMassBound ν v C) :
    (∫ q in cutoffBand v, ((q : ℝ))⁻¹ ∂ν) ≤ C * (1+Real.log (1/v)) := by
  calc
    _ = ∫ q in cutoffBand v, (max (q : ℝ) v)⁻¹ ∂ν := by
      apply setIntegral_congr_fun (cutoffBand_measurable _)
      intro q hq
      simp only [max_eq_left (show v ≤ (q : ℝ) from hq)]
    _ ≤ ∫ q, (max (q : ℝ) v)⁻¹ ∂ν :=
      setIntegral_le_integral ((cutoffInvMemLp hv 1).integrable le_rfl)
        (.of_forall fun q => inv_nonneg.mpr (hv.le.trans (le_max_right (q : ℝ) v)))
    _ ≤ _ := by
      have h := cutoff_inv_integral (ν := ν) (x := fun q : Level => (q : ℝ))
        measurable_subtype_coe hv hv1 hC hν
      have he : {q : Level | (q : ℝ) ≤ 1} = univ := Set.eq_univ_of_forall fun q => q.property.2
      simpa only [he, setIntegral_univ] using h

theorem after_invSquare {ν : Measure Level} [IsFiniteMeasure ν] {v C : ℝ} {q : Level}
    (hv : 0 < v) (hvq : v ≤ (q : ℝ)) (hC : 0 ≤ C) (hν : CutoffMassBound ν v C) :
    (∫ u in Ioi q, ((u : ℝ)^2)⁻¹ ∂ν) ≤ 2*C/(q : ℝ) := by
  refine (setIntegral_mono_set (t := cutoffBand (q : ℝ)) ?_
    (.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _)) (.of_forall fun _ h => h.le)).trans
    (cutoffBand_invSquare (hv.trans_le hvq) q.property.2 hC (cutoffMass_of_larger hν hvq))
  refine ((cutoffInvSquareMemLp (ν := ν) (hv.trans_le hvq) 1).integrable le_rfl).integrableOn.congr_fun
    (fun u hu => ?_) (cutoffBand_measurable _)
  simp only [max_eq_left (show (q : ℝ) ≤ (u : ℝ) from hu)]

theorem nonnegative_Cauchy {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν)
    (hf0 : 0 ≤ᵐ[ν] f) (hg0 : 0 ≤ᵐ[ν] g) :
    (∫ ω, f ω * g ω ∂ν) ≤
      √(∫ ω, f ω ^ 2 ∂ν) * √(∫ ω, g ω ^ 2 ∂ν) := by
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
    integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hf0 hg0
      (by simpa only [ENNReal.ofReal_ofNat] using hf) (by simpa only [ENNReal.ofReal_ofNat] using hg)

theorem inv_weighted_integral {ν : Measure Level} [IsFiniteMeasure ν] {v C : ℝ}
    (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C) (hν : CutoffMassBound ν v C)
    {f : Level → ℝ} (hf : MemLp f 2 ν) (hf0 : ∀ q, 0 ≤ f q) :
    (∫ q in cutoffBand v, f q / (q : ℝ) ∂ν) ≤
      √(∫ q in cutoffBand v, f q ^ 2 ∂ν) * √(2*C/v) := by
  let g := fun q : Level => (max (q : ℝ) v)⁻¹
  have hg := cutoffInvMemLp (ν := ν) hv 2
  have h := nonnegative_Cauchy (hf.restrict (cutoffBand v)) (hg.restrict (cutoffBand v))
    (.of_forall hf0) (.of_forall fun q => inv_nonneg.mpr (hv.le.trans (le_max_right (q : ℝ) v)))
  have he : (∫ q in cutoffBand v, f q / (q : ℝ) ∂ν) =
      ∫ q in cutoffBand v, f q * g q ∂ν := by
    apply setIntegral_congr_fun (cutoffBand_measurable _)
    intro q hq
    simp only [g, max_eq_left (show v ≤ (q : ℝ) from hq), div_eq_mul_inv]
  have hd : (∫ q in cutoffBand v, g q ^ 2 ∂ν) =
      ∫ q in cutoffBand v, ((q : ℝ)^2)⁻¹ ∂ν := by
    apply setIntegral_congr_fun (cutoffBand_measurable _)
    intro q hq
    simp only [g, max_eq_left (show v ≤ (q : ℝ) from hq), inv_pow]
  rw [he]
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (hd.trans_le (cutoffBand_invSquare hv hv1 hC hν))) (Real.sqrt_nonneg _))

section KernelIntegration

variable {ν : Measure Level} [IsFiniteMeasure ν] {v C K : ℝ}

theorem band_weighted_integral (hv1 : v ≤ 1) (hν : CutoffMassBound ν v C)
    {f : Level → ℝ} (hf : MemLp f 2 ν) (hf0 : ∀ q, 0 ≤ f q) :
    (∫ q in cutoffBand v, f q ∂ν) ≤ √(∫ q in cutoffBand v, f q ^ 2 ∂ν) * √C := by
  have hi := nonnegative_Cauchy (hf.restrict (cutoffBand v))
    (memLp_const (μ := ν.restrict (cutoffBand v)) (p := 2) (1 : ℝ))
    (.of_forall hf0) (.of_forall (fun _ => zero_le_one))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul] at hi
  have hm : (ν.restrict (cutoffBand v)).real univ ≤ C := by
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
    exact (measureReal_mono (subset_univ _)).trans (cutoffMass_total hν hv1)
  exact hi.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _))

theorem integrateDifferenceEnvelope (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C)
    (hν : CutoffMassBound ν v C) (hK : 0 ≤ K)
    {f : Level → ℝ} (hf : MemLp f 2 ν) (hf0 : ∀ q, 0 ≤ f q)
    (W : Level → Level → ℝ) (h0 : ∀ p q, 0 ≤ W p q)
    (hW : ∀ q ∈ cutoffBand v, ∀ p < q, W p q ≤
      K * f q / (√(max (p : ℝ) v) * (q : ℝ) * √(q : ℝ))) :
    (∫ q in cutoffBand v, (∫ p in Iio q, W p q ∂ν) ∂ν) ≤
      (2*C*K) * √(∫ q in cutoffBand v, f q ^ 2 ∂ν) * √(2*C/v) := by
  have hi := ((hf.integrable_mul (cutoffInvMemLp hv 2)).const_mul (2*C*K))
    |>.integrableOn (s := cutoffBand v)
  have hi' : IntegrableOn (fun q => 2*C*K*(f q / (q : ℝ))) (cutoffBand v) ν := by
    apply hi.congr_fun _ (cutoffBand_measurable _)
    intro q hq
    simp only [Pi.mul_apply, max_eq_left (show v ≤ (q : ℝ) from hq), div_eq_mul_inv]
  have he (q : Level) (hq : q ∈ cutoffBand v) :
      (∫ p in Iio q, W p q ∂ν) ≤ 2*C*K*(f q/(q : ℝ)) := by
    let Q := (q : ℝ)
    let d := K*f q/(Q*√Q)
    have hq0 : 0 < Q := hv.trans_le hq
    have hd : 0 ≤ d := div_nonneg (mul_nonneg hK (hf0 q))
      (mul_nonneg hq0.le (Real.sqrt_nonneg _))
    calc
      _ ≤ ∫ p in Iio q, d * (√(max (p : ℝ) v))⁻¹ ∂ν := by
        apply setIntegral_mono_of_nonneg (fun p _ => h0 p q) _ ((
          ((cutoffInvSqrtMemLp hv 1).integrable le_rfl).const_mul d).integrableOn)
        intro p hp
        have heq :
            K*f q / (√(max (p : ℝ) v)*Q*√Q) = d * (√(max (p : ℝ) v))⁻¹ := by
          unfold d
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        exact (hW q hq p hp).trans_eq heq
      _ = d * (∫ p in Iio q, (√(max (p : ℝ) v))⁻¹ ∂ν) := integral_const_mul _ _
      _ ≤ d * (2*C*√Q) := mul_le_mul_of_nonneg_left (before_invSqrt hv hq hC hν) hd
      _ = _ := by
        unfold d
        have hs : 0 < √Q := Real.sqrt_pos.mpr hq0
        change K * f q / (Q * √Q) * (2*C*√Q) = 2*C*K*(f q/Q)
        field_simp [hs.ne', hq0.ne']
  calc
    _ ≤ ∫ q in cutoffBand v, (2*C*K) * (f q/(q : ℝ)) ∂ν :=
      setIntegral_mono_of_nonneg (fun q _ => setIntegral_nonneg measurableSet_Iio fun p _ => h0 p q)
        he hi'
    _ = (2*C*K) * (∫ q in cutoffBand v, f q/(q : ℝ) ∂ν) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (inv_weighted_integral hv hv1 hC hν hf hf0)
      (by positivity : 0 ≤ 2*C*K)).trans_eq (mul_assoc _ _ _).symm

theorem integrateCommonEnvelope (hv : 0 < v) (hv1 : v ≤ 1) (hC : 0 ≤ C)
    (hν : CutoffMassBound ν v C) (hK : 0 ≤ K)
    {f : Level → ℝ} (hf : MemLp f 2 ν) (hf0 : ∀ q, 0 ≤ f q)
    (W : Level → Level → Level → ℝ) (h0 : ∀ p q u, 0 ≤ W p q u)
    (hW : ∀ q ∈ cutoffBand v, ∀ u > q, ∀ p < q,
      W p q u ≤ K * f q / (max (p : ℝ) v * √(max (p : ℝ) v) * √(u : ℝ))) :
    (∫ q in cutoffBand v, (∫ u in Ioi q, (∫ p in Iio q, W p q u ∂ν) ∂ν) ∂ν) ≤
      (6*C^2*K/√v) * √(∫ q in cutoffBand v, f q ^ 2 ∂ν) * √C := by
  let J := 6*C^2*K/√v
  have hJ : 0 ≤ J := by unfold J; positivity
  have hi : IntegrableOn (fun q => J*f q) (cutoffBand v) ν :=
    ((hf.integrable (by norm_num)).const_mul J).integrableOn
  have hP (q : Level) (hq : q ∈ cutoffBand v) (u : Level) (hu : q < u) :
      (∫ p in Iio q, W p q u ∂ν) ≤ (3*C*K/√v)*f q*(√(u : ℝ))⁻¹ := by
    let d := K*f q*(√(u : ℝ))⁻¹
    have hd : 0 ≤ d := by unfold d; exact mul_nonneg (mul_nonneg hK (hf0 q)) (by positivity)
    calc
      _ ≤ ∫ p in Iio q, d * (max (p : ℝ) v * √(max (p : ℝ) v))⁻¹ ∂ν := by
        apply setIntegral_mono_of_nonneg (fun p _ => h0 p q u) _ ((
          ((cutoffInvThreeHalvesMemLp hv 1).integrable le_rfl).const_mul d).integrableOn)
        intro p hp
        refine (hW q hq u hu p hp).trans_eq ?_
        unfold d
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = d * (∫ p in Iio q, (max (p : ℝ) v * √(max (p : ℝ) v))⁻¹ ∂ν) :=
        integral_const_mul _ _
      _ ≤ d * (3*C/√v) := mul_le_mul_of_nonneg_left (before_invThreeHalves hv hq hC hν) hd
      _ = _ := by unfold d; ring
  have hPQ (q : Level) (hq : q ∈ cutoffBand v) :
      (∫ u in Ioi q, (∫ p in Iio q, W p q u ∂ν) ∂ν) ≤ J*f q := by
    let d := (3*C*K/√v)*f q
    have hd : 0 ≤ d := mul_nonneg (by positivity) (hf0 q)
    have hi : IntegrableOn (fun u : Level => d * (√(u : ℝ))⁻¹) (Ioi q) ν := by
      apply (((cutoffInvSqrtMemLp hv 1).integrable le_rfl).const_mul d).integrableOn.congr_fun _
        measurableSet_Ioi
      intro u hu
      simp only [max_eq_left ((show v ≤ (q : ℝ) from hq).trans hu.le)]
    calc
      _ ≤ ∫ u in Ioi q, d * (√(u : ℝ))⁻¹ ∂ν :=
        setIntegral_mono_of_nonneg
          (fun u _ => setIntegral_nonneg measurableSet_Iio fun p _ => h0 p q u)
          (hP q hq) hi
      _ = d * (∫ u in Ioi q, (√(u : ℝ))⁻¹ ∂ν) := integral_const_mul _ _
      _ ≤ d * (2*C) := mul_le_mul_of_nonneg_left (after_invSqrt hv hq hC hν) hd
      _ = _ := by unfold J d; ring
  calc
    _ ≤ ∫ q in cutoffBand v, J*f q ∂ν :=
      setIntegral_mono_of_nonneg (fun q _ => setIntegral_nonneg measurableSet_Ioi fun u _ =>
        setIntegral_nonneg measurableSet_Iio fun p _ => h0 p q u) hPQ hi
    _ = J * (∫ q in cutoffBand v, f q ∂ν) := integral_const_mul _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (band_weighted_integral hv1 hν hf hf0) hJ).trans_eq
      (mul_assoc _ _ _).symm

end KernelIntegration

end
end SKSharp.Thermal
