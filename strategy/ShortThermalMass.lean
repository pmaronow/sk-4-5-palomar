module
public import Mathlib

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SKSharp.Thermal
noncomputable section

private def cutoffMeasure (v q : ℝ) : Measure ℝ :=
  volume.restrict (Ioc v q) + ENNReal.ofReal v • Measure.dirac v

private instance cutoffMeasure_finite (v q : ℝ) : IsFiniteMeasure (cutoffMeasure v q) := by
  refine ⟨?_⟩
  simp [cutoffMeasure, Measure.add_apply, Measure.restrict_apply]

private theorem cutoffMeasure_mass {v q r : ℝ} (hv : 0 ≤ v) (hvr : v ≤ r) (hrq : r ≤ q) :
    (cutoffMeasure v q).real (Icc v r) = r := by
  have he : Icc v r ∩ Ioc v q = Ioc v r := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨hy.1,hx.2⟩
    · intro hx
      exact ⟨⟨hx.1.le,hx.2⟩,⟨hx.1,hx.2.trans hrq⟩⟩
  change ((volume.restrict (Ioc v q) + ENNReal.ofReal v • Measure.dirac v) (Icc v r)).toReal = r
  rw [Measure.add_apply, Measure.restrict_apply measurableSet_Icc,
    he, Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Icc]
  simp only [mem_Icc, le_rfl, hvr, and_self, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one,
    Real.volume_Ioc]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hvr) hv, sub_add_cancel, ENNReal.toReal_ofReal]
  exact hv.trans hvr

private theorem cutoffTailIntegrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (F : Ω → ℝ) (B : ℝ) :
    Integrable (fun t => μ.real {w | t ≤ F w}) (volume.restrict (Ioc 0 B)) := by
  let : IsFiniteMeasure (volume.restrict (Ioc 0 B)) := ⟨by simp⟩
  have hmono : Antitone (fun t => μ.real {w | t ≤ F w}) :=
    fun _ _ h => measureReal_mono (fun _ hw => h.trans hw)
  refine Integrable.of_bound hmono.measurable.aestronglyMeasurable (μ.real univ)
    (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (show 0 ≤ μ.real _ from ENNReal.toReal_nonneg)]
  exact measureReal_mono (subset_univ _)

theorem cutoff_weight_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    {x : Ω → ℝ} (hx : Measurable x) {v q C : ℝ} (hv : 0 ≤ v) (hvq : v ≤ q) (hC : 0 ≤ C)
    (mass : ∀ r ∈ Icc v q, ν.real {ω | x ω ≤ r} ≤ C*r)
    {f : ℝ → ℝ} (hm : Measurable f) (hf : AntitoneOn f (Icc v q))
    {B : ℝ} (hb : ∀ t, f t ∈ Icc 0 B) :
    (∫ ω in {ω | x ω ≤ q}, f (max (x ω) v) ∂ν) ≤
      C * (v * f v + ∫ t in Ioc v q, f t) := by
  let U := {ω | x ω ≤ q}
  let J := cutoffMeasure v q
  let g := fun ω => f (max (x ω) v)
  have hg : Measurable g := hm.comp (hx.max measurable_const)
  have hbi (t : ℝ) : ‖f t‖ ≤ B :=
    (Real.norm_of_nonneg (hb t).1).le.trans (hb t).2
  have hgi : Integrable g (ν.restrict U) := Integrable.of_bound hg.aestronglyMeasurable B
    (.of_forall fun ω => hbi _)
  have hfi : Integrable f J := Integrable.of_bound hm.aestronglyMeasurable B (.of_forall hbi)
  have hmass (t : ℝ) : (ν.restrict U).real {ω | t ≤ g ω} ≤ C * J.real {s | t ≤ f s} := by
    let A := {s ∈ Icc v q | t ≤ f s}
    have hA : BddAbove A := ⟨q,fun _ h => h.1.2⟩
    have he : MeasurableSet {ω | t ≤ g ω} := measurableSet_le measurable_const hg
    rw [Measure.real, Measure.restrict_apply he]
    by_cases hne : A.Nonempty
    · let r := sSup A
      have hvr : v ≤ r := by
        obtain ⟨z,hz⟩ := hne
        exact hz.1.1.trans (le_csSup hA hz)
      have hrq : r ≤ q := csSup_le hne fun _ hz => hz.1.2
      have hsub : {ω | t ≤ g ω} ∩ U ⊆ {ω | x ω ≤ r} := by
        intro ω hω
        have hz : max (x ω) v ∈ A := ⟨⟨le_max_right _ _,max_le hω.2 hvq⟩,hω.1⟩
        exact (le_max_left _ _).trans (le_csSup hA hz)
      have hr : r ≤ J.real {s | t ≤ f s} := by
        apply csSup_le hne
        intro z hz
        have hI : Icc v z ⊆ {s | t ≤ f s} :=
          fun s hs => hz.2.trans (hf ⟨hs.1,hs.2.trans hz.1.2⟩ hz.1 hs.2)
        rw [← cutoffMeasure_mass hv hz.1.1 hz.1.2]
        exact measureReal_mono hI
      exact (measureReal_mono hsub).trans ((mass r ⟨hvr,hrq⟩).trans
        (mul_le_mul_of_nonneg_left hr hC))
    · have h0 : {ω | t ≤ g ω} ∩ U = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro ω hω
        exact hne ⟨max (x ω) v, ⟨le_max_right _ _, max_le hω.2 hvq⟩,hω.1⟩
      simp only [h0, measure_empty, ENNReal.toReal_zero]
      exact mul_nonneg hC ENNReal.toReal_nonneg
  change (∫ ω, g ω ∂ν.restrict U) ≤ _
  rw [hgi.integral_eq_integral_Ioc_meas_le (.of_forall fun ω => (hb _).1)
    (.of_forall fun ω => (hb _).2)]
  calc
    _ ≤ ∫ t in Ioc 0 B, C * J.real {s | t ≤ f s} :=
      integral_mono (cutoffTailIntegrable (ν.restrict U) g B)
        ((cutoffTailIntegrable J f B).const_mul C) hmass
    _ = C * ∫ s, f s ∂J := by
      rw [integral_const_mul, hfi.integral_eq_integral_Ioc_meas_le (.of_forall fun t => (hb t).1)
        (.of_forall fun t => (hb t).2)]
    _ = _ := by
      unfold J cutoffMeasure
      have hi : Integrable f (volume.restrict (Ioc v q)) := by
        let : IsFiniteMeasure (volume.restrict (Ioc v q)) := ⟨by simp⟩
        exact Integrable.of_bound hm.aestronglyMeasurable B (.of_forall hbi)
      have hd : Integrable f (Measure.dirac v) := integrable_dirac (by finiteness)
      rw [integral_add_measure hi (hd.smul_measure (by finiteness)),
        integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hv, smul_eq_mul, add_comm]

section InverseWeights

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {x : Ω → ℝ} (hx : Measurable x) {v q C : ℝ} (hv : 0 < v) (hvq : v ≤ q)
  (hC : 0 ≤ C) (mass : ∀ r ∈ Icc v q, ν.real {ω | x ω ≤ r} ≤ C*r)

include hx hv hvq hC mass

private theorem cutoff_rpow (b : ℝ) (hb : b ≤ 0) :
    (∫ ω in {ω | x ω ≤ q}, (max (x ω) v) ^ b ∂ν) ≤
      C * (v * v ^ b + ∫ t in v..q, t ^ b) := by
  let f := fun p : ℝ => (max p v) ^ b
  have h := cutoff_weight_integral hx hv.le hvq hC mass (f := f)
    (((continuous_id.max continuous_const).rpow_const
      (fun p => Or.inl ((hv.trans_le (le_max_right p v)).ne'))).measurable)
    (fun _ _ _ _ h => Real.rpow_le_rpow_of_nonpos (hv.trans_le (le_max_right _ _))
      (max_le_max h le_rfl) hb)
    (B := v ^ b) (fun t => ⟨Real.rpow_nonneg (hv.le.trans (le_max_right t v)) _,
      Real.rpow_le_rpow_of_nonpos hv (le_max_right t v) hb⟩)
  rw [intervalIntegral.integral_of_le hvq]
  convert h using 1
  · simp only [f, max_assoc, max_self]
  · have hq : (∫ t in Ioc v q, f t) = ∫ t in Ioc v q, t ^ b := by
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by
        simp only [f, max_eq_left ht.1.le]
    rw [hq]
    simp only [f, max_self]

theorem cutoff_invSqrt_integral :
    (∫ ω in {ω | x ω ≤ q}, (√(max (x ω) v))⁻¹ ∂ν) ≤ 2*C*√q := by
  have h := cutoff_rpow hx hv hvq hC mass (-1/2) (by norm_num)
  rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1/2)),
    show (-1/2 : ℝ) + 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hv' : v * v ^ (-1/2 : ℝ) = √v := by
    nth_rw 1 [← Real.rpow_one v]
    rw [← Real.rpow_add hv, show (1 : ℝ) + -1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]

  have hpower (t : ℝ) (ht : 0 ≤ t) : t ^ (-1/2 : ℝ) = (√t)⁻¹ := by
    rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg ht, ← Real.sqrt_eq_rpow]
  simp_rw [hpower _ (hv.le.trans (le_max_right _ _))] at h
  rw [hv'] at h
  have hn : 0 ≤ C * √v := mul_nonneg hC (Real.sqrt_nonneg _)
  nlinarith [h]

theorem cutoff_invThreeHalves_integral :
    (∫ ω in {ω | x ω ≤ q}, ((max (x ω) v) * √(max (x ω) v))⁻¹ ∂ν) ≤
      3*C/√v := by
  have h := cutoff_rpow hx hv hvq hC mass (-3/2) (by norm_num)
  rw [integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hv (hv.trans_le hvq)⟩),
    show (-3/2 : ℝ) + 1 = -(1/2) by norm_num,
    Real.rpow_neg hv.le, Real.rpow_neg (hv.le.trans hvq),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  have hv' : v * v ^ (-3/2 : ℝ) = (√v)⁻¹ := by
    nth_rw 1 [← Real.rpow_one v]
    rw [← Real.rpow_add hv, show (1 : ℝ) + -3/2 = -(1/2) by norm_num, Real.rpow_neg hv.le,
      ← Real.sqrt_eq_rpow]
  have hpower (t : ℝ) (ht : 0 < t) : t ^ (-3/2 : ℝ) = (t * √t)⁻¹ := by
    rw [show (-3/2 : ℝ) = -(1+1/2) by ring, Real.rpow_neg ht.le, Real.rpow_add ht,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  simp_rw [hpower _ (hv.trans_le (le_max_right _ _))] at h
  rw [hv'] at h
  have hn : 0 ≤ C * (√q)⁻¹ := mul_nonneg hC (by positivity)
  rw [div_eq_mul_inv]
  nlinarith [h]

theorem cutoff_invSquare_integral :
    (∫ ω in {ω | x ω ≤ q}, ((max (x ω) v) ^ 2)⁻¹ ∂ν) ≤ 2*C/v := by
  have h := cutoff_rpow hx hv hvq hC mass (-2) (by norm_num)
  rw [integral_rpow (Or.inr ⟨by norm_num, notMem_uIcc_of_lt hv (hv.trans_le hvq)⟩),
    show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one] at h
  have hv' : v * v ^ (-2 : ℝ) = v⁻¹ := by
    nth_rw 1 [← Real.rpow_one v]
    rw [← Real.rpow_add hv, show (1 : ℝ) + -2 = -1 by norm_num, Real.rpow_neg_one]
  have hpower (t : ℝ) (ht : 0 ≤ t) : t ^ (-2 : ℝ) = (t^2)⁻¹ := by
    rw [Real.rpow_neg ht, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  simp_rw [hpower _ (hv.le.trans (le_max_right _ _))] at h
  rw [hv'] at h
  have hn : 0 ≤ C * q⁻¹ := mul_nonneg hC (inv_nonneg.mpr (hv.le.trans hvq))
  rw [div_eq_mul_inv]
  nlinarith [h]

theorem cutoff_inv_integral :
    (∫ ω in {ω | x ω ≤ q}, (max (x ω) v)⁻¹ ∂ν) ≤ C * (1 + Real.log (q/v)) := by
  have h := cutoff_rpow hx hv hvq hC mass (-1) (by norm_num)
  simpa only [Real.rpow_neg_one, mul_inv_cancel₀ hv.ne', integral_inv_of_pos hv (hv.trans_le hvq)] using h

end InverseWeights

end
end SKSharp.Thermal
