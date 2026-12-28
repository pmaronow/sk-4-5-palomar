module
public import KKernelTime
public import QuantitativeFollowup.ParisiFreeMeasure

@[expose] public section

open MeasureTheory Set Paper QuantitativePaper QuantitativeFollowup FRSB Filter
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

theorem covariancePrimitive_stieltjes (μ : Paper.ParisiMeasure) (q : Paper.Overlap)
    (f : ℝ → ℝ) (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t, ‖f t‖ ≤ B) :
    (∫ z in Iic q, (∫ t in (0:ℝ)..(z:ℝ), f t) ∂(μ:Measure Paper.Overlap)) =
      ∫ t in (0:ℝ)..(q:ℝ), (parisiCDF μ q-parisiCDF μ t)*f t := by
  let τ := volume.restrict (Ioc (0:ℝ) (q:ℝ))
  let ν := (μ:Measure Paper.Overlap).restrict (Iic q)
  let F (z : Paper.Overlap) (t : ℝ) := if t < (z:ℝ) then f t else 0
  have hm : Measurable (Function.uncurry F) := by
    unfold F
    exact (hf.comp measurable_snd).ite
      (measurableSet_lt measurable_snd (measurable_subtype_coe.comp measurable_fst)) measurable_const
  have hI : Integrable (Function.uncurry F) (ν.prod τ) :=
    (integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun z => by
      change ‖(if z.2 < (z.1:ℝ) then f z.2 else 0)‖ ≤ B
      split_ifs
      · exact hb _
      · simpa only [norm_zero] using hB)
  have he : ∀ᵐ z : Paper.Overlap ∂ν, (∫ t in (0:ℝ)..(z:ℝ), f t) = ∫ t, F z t ∂τ := by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    let E := Iio (z:ℝ)
    have hF (t : ℝ) : F z t = E.indicator f t := rfl
    simp_rw [hF]
    rw [integral_indicator measurableSet_Iio,intervalIntegral.integral_of_le z.property.1]
    change (∫ t, f t ∂volume.restrict (Ioc 0 (z:ℝ))) = ∫ t, f t ∂τ.restrict E
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hs : E ∩ Ioc (0:ℝ) (q:ℝ) = Ioo (0:ℝ) (z:ℝ) := by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.le.trans (show (z:ℝ) ≤ q from hz)⟩⟩
    rw [hs,Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hinner (t : ℝ) (ht : t ∈ Ioc 0 (q:ℝ)) :
      (∫ z, F z t ∂ν) = (parisiCDF μ q-parisiCDF μ t)*f t := by
    let S := {z : Paper.Overlap | t < (z:ℝ)}
    have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_subtype_coe
    have hF (z : Paper.Overlap) : F z t = S.indicator (fun _ => f t) z := rfl
    simp_rw [hF]
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul,show ν.real S = _ from measureReal_restrict_apply hS]
    have hsub : {z : Paper.Overlap | (z:ℝ) ≤ t} ⊆ Iic q :=
      fun z h => (show (z:ℝ) ≤ t from h).trans ht.2
    have he : S ∩ Iic q = Iic q \ {z : Paper.Overlap | (z:ℝ) ≤ t} := by
      ext z
      simp only [mem_inter_iff,Set.mem_sdiff,mem_ofPred_eq,not_le,S]
      exact and_comm
    rw [he,measureReal_sdiff (μ := (μ:Measure Paper.Overlap)) hsub
      (measurableSet_le measurable_subtype_coe measurable_const) (measure_ne_top _ _)]
    rfl
  calc
    _ = ∫ z, ∫ t, F z t ∂τ ∂ν := integral_congr_ae he
    _ = ∫ t, ∫ z, F z t ∂ν ∂τ := integral_integral_swap hI
    _ = _ := by
      rw [intervalIntegral.integral_of_le q.property.1]
      apply setIntegral_congr_fun measurableSet_Ioc
      exact hinner

theorem covariancePrimitive_free_cancellation (μ : Paper.ParisiMeasure) (s : ℝ) (q : Paper.Overlap)
    (hs : s ∈ Icc (0:ℝ) 1) (hμ : μ ∈ scalarFloor s)
    (f : ℝ → ℝ) (hf : Measurable f) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t, ‖f t‖ ≤ B) :
    -(parisiCDF μ q)*(∫ t in (0:ℝ)..(q:ℝ), f t) +
      (∫ z in Iic q, (∫ t in (0:ℝ)..(z:ℝ), f t) ∂parisiFreeMeasure μ s) =
        -(∫ t in (0:ℝ)..(q:ℝ), parisiCDF μ t*f t) := by
  let H (z : Paper.Overlap) := ∫ t in (0:ℝ)..(z:ℝ), f t
  have hI (u v : ℝ) : IntervalIntegrable f volume u v :=
    (intervalIntegrable_const (c := B)).mono_fun' hf.aestronglyMeasurable (.of_forall hb)
  have hH : Continuous H := (intervalIntegral.continuous_primitive hI 0).comp continuous_subtype_val
  have hHb (z : Paper.Overlap) : ‖H z‖ ≤ B := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := B)
      (a := (0:ℝ)) (b := (z:ℝ)) (fun t _ => hb t)
    rw [sub_zero,abs_of_nonneg z.property.1] at h
    exact h.trans (mul_le_of_le_one_right hB z.property.2)
  let R := ENNReal.ofReal s • Measure.dirac zeroOverlap
  let ν := parisiFreeMeasure μ s
  have hRfin : IsFiniteMeasure R := ⟨by
    change ((ENNReal.ofReal s • Measure.dirac zeroOverlap) : Measure Paper.Overlap) univ < ⊤
    rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
    exact ENNReal.ofReal_lt_top⟩
  have hInt (m : Measure Paper.Overlap) [IsFiniteMeasure m] : Integrable ((Iic q).indicator H) m :=
    ((integrable_const B).mono' hH.aestronglyMeasurable (.of_forall hHb)).indicator measurableSet_Iic
  have hRoot : (Iic q).indicator H zeroOverlap = 0 := by
    have hzero : H zeroOverlap = 0 := intervalIntegral.integral_same
    by_cases h : zeroOverlap ∈ Iic q
    · rw [indicator_of_mem h,hzero]
    · rw [indicator_of_notMem h]
  have he : (∫ z in Iic q, H z ∂(μ:Measure Paper.Overlap)) = ∫ z in Iic q, H z ∂ν := by
    rw [←integral_indicator measurableSet_Iic,←integral_indicator measurableSet_Iic,
      ←root_add_parisiFreeMeasure μ s hs hμ]
    change (∫ z, (Iic q).indicator H z ∂(R+ν)) = ∫ z, (Iic q).indicator H z ∂ν
    rw [integral_add_measure (hInt R) (hInt ν),show R = _ from rfl,integral_smul_measure,integral_dirac,hRoot,smul_zero,zero_add]
  have hG : IntervalIntegrable (fun t => parisiCDF μ t*f t) volume 0 (q:ℝ) :=
    (intervalIntegrable_const (c := B)).mono_fun'
      ((parisiCDF_measurable μ).mul hf).aestronglyMeasurable (.of_forall fun t => by
        change ‖parisiCDF μ t*f t‖ ≤ B
        rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ t)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ t)).trans (hb t))
  change -(parisiCDF μ q)*(∫ t in (0:ℝ)..(q:ℝ), f t) + (∫ z in Iic q, H z ∂ν) = _
  rw [←he,covariancePrimitive_stieltjes μ q f hf hB hb]
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub ((hI 0 (q:ℝ)).const_mul _) hG,intervalIntegral.integral_const_mul]
  ring

theorem profileStieltjes_increment (μ : Paper.ParisiMeasure) (a b : Paper.Overlap) (hab : a ≤ b)
    (F : Paper.Overlap → ℝ) (k : ℝ → ℝ) (hk : Measurable k) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ t, ‖k t‖ ≤ B)
    (hF : ∀ q ∈ Ioc a b, F q-F a = ∫ t in (a:ℝ)..(q:ℝ), k t) :
    (∫ q in Ioc a b, F q ∂(μ:Measure Paper.Overlap)) =
      parisiCDF μ b*F b-parisiCDF μ a*F a-(∫ t in (a:ℝ)..(b:ℝ), parisiCDF μ t*k t) := by
  rcases hab.eq_or_lt with h|h
  · rw [h]; simp
  let H (q : Paper.Overlap) := ∫ t in (0:ℝ)..(q:ℝ), k t
  let S := (μ:Measure Paper.Overlap)
  have hi (u v : ℝ) : IntervalIntegrable k volume u v :=
    (intervalIntegrable_const (c := B)).mono_fun' hk.aestronglyMeasurable (.of_forall hb)
  have hH : Continuous H := (intervalIntegral.continuous_primitive hi 0).comp continuous_subtype_val
  have hHb (q : Paper.Overlap) : ‖H q‖ ≤ B := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (a := (0:ℝ)) (b := (q:ℝ))
      (fun t _ => hb t)
    rw [sub_zero,abs_of_nonneg q.property.1] at hh
    exact hh.trans (mul_le_of_le_one_right hB q.property.2)
  have hHI : Integrable H S := (integrable_const B).mono' hH.aestronglyMeasurable (.of_forall hHb)
  have heq (q : Paper.Overlap) (hq : q ∈ Ioc a b) : F q = F a-H a+H q := by
    have hh := intervalIntegral.integral_add_adjacent_intervals (hi 0 (a:ℝ)) (hi (a:ℝ) (q:ℝ))
    change H a + (∫ t in (a:ℝ)..(q:ℝ), k t) = H q at hh
    linarith only [hF q hq,hh]
  have hmass : S.real (Ioc a b) = parisiCDF μ b-parisiCDF μ a := by
    have he : Ioc a b = Iic b \ Iic a := by ext q; simp [and_comm]
    rw [he,measureReal_sdiff (Iic_subset_Iic.mpr hab) measurableSet_Iic (measure_ne_top _ _)]
    rfl
  have hHinc : (∫ q in Ioc a b, H q ∂S) = (∫ q in Iic b, H q ∂S)-(∫ q in Iic a, H q ∂S) := by
    have hs : Iic a ∪ Ioc a b = Iic b := by
      ext z
      change z ≤ a ∨ (a < z ∧ z ≤ b) ↔ z ≤ b
      exact ⟨fun hz => hz.elim (fun hz => hz.trans hab) And.right,
        fun hz => (le_or_gt z a).elim Or.inl (fun hy => Or.inr ⟨hy,hz⟩)⟩
    have hd : Disjoint (Iic a) (Ioc a b) := disjoint_left.2 (fun _ hx hy => (not_lt_of_ge hx) hy.1)
    have hj := setIntegral_union hd measurableSet_Ioc hHI.integrableOn hHI.integrableOn
    rw [hs] at hj
    linarith only [hj]
  have hAk (u v : ℝ) : IntervalIntegrable (fun t => parisiCDF μ t*k t) volume u v :=
    (intervalIntegrable_const (c := B)).mono_fun'
      ((parisiCDF_measurable μ).mul hk).aestronglyMeasurable (.of_forall fun t => by
        change ‖parisiCDF μ t*k t‖ ≤ B
        rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ t)]
        exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ t)).trans (hb t))
  have hAt (u v : ℝ) (q : Paper.Overlap) :
      IntervalIntegrable (fun t => parisiCDF μ q*k t) volume u v := (hi u v).const_mul _
  have hJ := intervalIntegral.integral_add_adjacent_intervals (hAk 0 a) (hAk a b)
  calc
    _ = ∫ q in Ioc a b, F a-H a+H q ∂S := setIntegral_congr_fun measurableSet_Ioc heq
    _ = S.real (Ioc a b)*(F a-H a)+(∫ q in Ioc a b, H q ∂S) := by
      rw [integral_add (integrable_const _) hHI.integrableOn,setIntegral_const,smul_eq_mul]
    _ = _ := by
      rw [hmass,hHinc,show (∫ q in Iic b, H q ∂S) = _ from covariancePrimitive_stieltjes μ b k hk hB hb,
        show (∫ q in Iic a, H q ∂S) = _ from covariancePrimitive_stieltjes μ a k hk hB hb]
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub (hAt 0 b b) (hAk 0 b),intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hAt 0 a a) (hAk 0 a),intervalIntegral.integral_const_mul]
      change parisiCDF μ b*(F a-H a)-parisiCDF μ a*(F a-H a)+
        (parisiCDF μ b*H b-(∫ t in (0:ℝ)..(b:ℝ), parisiCDF μ t*k t)-
          (parisiCDF μ a*H a-(∫ t in (0:ℝ)..(a:ℝ), parisiCDF μ t*k t))) = _
      rw [heq b ⟨h,le_rfl⟩]
      linarith only [hJ]

end
end SKSharp.Scalar
