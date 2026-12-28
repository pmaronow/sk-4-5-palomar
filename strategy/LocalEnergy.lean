module
public import Prepared

@[expose] public section

open MeasureTheory Set SKUpper QuantitativeFollowup
namespace SKSharp
noncomputable section

variable {β B M L δ R : ℝ} {J : Core β} {D : Trial} {n : ℕ} {t : Fin n → ℝ}

def splitError (D : Trial) (y : ℝ) :=
  localMoment D (projIcc 0 1 zero_le_one y)

theorem splitError_nonneg (D : Trial) (y : ℝ) : 0 ≤ splitError D y :=
  (QuantitativePaper.vectorConditionalReplicaDefect_bounds D.positiveSize
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) _).1

theorem splitError_meas (hρ : 0 < D.ρ) : Measurable (localMoment D) :=
  QuantitativePaper.measurable_vectorConditionalReplicaDefect D.positiveSize D.profile.val D.β
    (oldTime D) D.s D.positiveBeta.ne' (by unfold oldTime; linarith)

theorem splitError_int (hρ : 0 < D.ρ) {a c : ℝ} :
    IntegrableOn (splitError D) (Ioc a c) := by
  refine (integrable_const (4:ℝ)).mono'
    ((splitError_meas hρ).comp continuous_projIcc.measurable).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (splitError_nonneg _ _)]
  exact (QuantitativePaper.vectorConditionalReplicaDefect_bounds D.positiveSize D.profile.val
    D.β (oldTime D) D.s (oldTimeBound D) _).2

theorem splitError_lower (hρ : 0 < D.ρ) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    (realMean D D.profile y-y)^2 ≤ splitError D y := by
  have h := pointError D D.profile hρ (projIcc 0 1 zero_le_one y)
  change (realMean D D.profile y - (projIcc 0 1 zero_le_one y:ℝ))^2 ≤ splitError D y at h
  rwa [show (projIcc 0 1 zero_le_one y:ℝ) = y from
    congrArg Subtype.val (projIcc_of_mem zero_le_one hy)] at h

theorem coreEnergy (hρ : 0 < D.ρ) (d : Design D J t B M L δ R) (v : Fin n → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) t L δ v) :
    J.k/2 * (∫ y in Ioc J.a J.c, splitError D y) ≤ defect D := by
  have hk := J.positive
  have hm : ENNReal.ofReal (J.k/2) •
      (volume.restrict (Ioc J.a J.c)).map (projIcc 0 1 zero_le_one) ≤ freeMeasure D := by
    refine coreMass D J.start J.width.le (by positivity) ?_ ?_
    · exact ((J.spreadCont d.hot D.s R).add (tapsCont t L δ v)).continuousOn.congr
        (fun x hx => hf _ (Ioo_subset_Icc_self (J.inside hx)))
    · intro x hx y hy hxy
      have h := (d.increments v hf x (Ioo_subset_Icc_self (J.inside hx)) y
        (Ioo_subset_Icc_self (J.inside hy)) hxy).1
      rw [d.smoothEq _ hx,d.smoothEq _ hy] at h
      linarith only [h,J.lower _ hx _ hy hxy,mul_nonneg hk.le (sub_nonneg.mpr hxy)]
  have : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have h := integral_mono_measure (f := localMoment D) hm
    (.of_forall (fun z => (QuantitativePaper.vectorConditionalReplicaDefect_bounds D.positiveSize
      D.profile.val D.β (oldTime D) D.s (oldTimeBound D) z).1))
    (localMoment_integrable D hρ _)
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map continuous_projIcc.measurable.aemeasurable
      (splitError_meas hρ).aestronglyMeasurable] at h
  exact h

theorem weightedErrors (hρ : 0 < D.ρ) (d : Design D J t B M L δ R) (v : Fin n → Bool)
    (hf : Formula D.profile (J.spreadCDF D.s R) t L δ v)
    (w : Fin n → ℝ → ℝ) (hc : ∀ i, Continuous (w i))
    (hw : ∀ i y, 0 ≤ w i y) {K : ℝ} (hk : 0 ≤ K)
    (hs : ∀ y, (∑ i, w i y) ≤ K) :
    J.k/2 * (∑ i, ∫ y in Ioc J.a J.c, w i y * splitError D y) ≤ K * defect D := by
  have hfint : IntegrableOn (splitError D) (Ioc J.a J.c) := splitError_int hρ
  have hi (i : Fin n) : IntegrableOn (fun y => w i y * splitError D y) (Ioc J.a J.c) := by
    refine (hfint.const_mul K).mono'
      ((hc i).aestronglyMeasurable.mul hfint.aestronglyMeasurable) ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (hw i y) (splitError_nonneg D y))]
    exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum
      (f := fun j => w j y) (fun j _ => hw j y) (Finset.mem_univ i)).trans (hs y))
      (splitError_nonneg D y)
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  have hbound : (∫ y in Ioc J.a J.c, ∑ i, w i y * splitError D y) ≤
      K * ∫ y in Ioc J.a J.c, splitError D y := by
    rw [← integral_const_mul]
    apply integral_mono (integrable_finsetSum _ (fun i _ => hi i)) (hfint.const_mul K)
    intro y
    dsimp only
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hs y) (splitError_nonneg D y)
  have h := mul_le_mul_of_nonneg_left hbound (half_pos J.positive).le
  rw [mul_left_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (coreEnergy hρ d v hf) hk)

end
end SKSharp
