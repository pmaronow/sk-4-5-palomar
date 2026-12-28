module
public import Extrapolate
public import ExactOrder

@[expose] public section

open MeasureTheory SKUpper Set QuantitativeFollowup
namespace SKSharp
noncomputable section

variable (O : Trial) (p m : Profile O.s) (μ : Measure Level)
variable {l L δ C r : ℝ}

structure CellChange (l L δ C : ℝ) : Prop where
  inside : Ioc l (l+L) ⊆ Ioc (0:ℝ) 1
  support : ∀ z ∈ Icc (0:ℝ) 1, Paper.parisiCDF p.val z ≠ Paper.parisiCDF m.val z →
    z ∈ Ioc l (l+L) ∧ |Paper.parisiCDF p.val z - Paper.parisiCDF m.val z| ≤ C*δ*L ∧
    2 ≤ C * Paper.parisiCDF p.val z ∧ 2 ≤ C * Paper.parisiCDF m.val z ∧
    |C*(Paper.parisiCDF p.val z - Paper.parisiCDF m.val z)| ≤ 1/2
  ratio : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
    let a := Paper.parisiCDF p.val y - Paper.parisiCDF p.val x
    let b := Paper.parisiCDF m.val y - Paper.parisiCDF m.val x
    2*b ≤ 3*a ∧ 2*a ≤ 3*b
  cover : (volume.restrict (Ioc l (l+L))).map (projIcc 0 1 zero_le_one) ≤ ENNReal.ofReal L • μ

private theorem covered [IsFiniteMeasure μ] (hl : 0 < L) (h : CellChange O p m μ l L δ C) :
    (∫ z in Ioc l (l+L), |realMean O p z - realMean O m z|) ≤ L * clockChange O p m μ := by
  let f := fun z => |expectedSelfOverlap (atProfile O p) z - expectedSelfOverlap (atProfile O m) z|
  have hc (k : Profile O.s) : Continuous (expectedSelfOverlap (atProfile O k)) :=
    continuous_vectorMeanOverlap k.val O.β (oldTime O) O.s (oldTimeBound O)
  have hf : Measurable f := ((hc p).sub (hc m)).abs.measurable
  have hi : Integrable f μ := by
    refine (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (.of_forall fun z => ?_)
    have hu (k : Profile O.s) :
        0 ≤ expectedSelfOverlap (atProfile O k) z ∧ expectedSelfOverlap (atProfile O k) z ≤ 1 :=
      vectorMeanOverlap_nonneg_le_one k.val O.β (oldTime O) O.s (oldTimeBound O) z
    unfold f
    rw [Real.norm_eq_abs,abs_abs,abs_le]
    constructor <;> linarith [hu p, hu m]
  have ht := integral_mono_measure h.cover (.of_forall fun _ => abs_nonneg _)
    (hi.smul_measure ENNReal.ofReal_ne_top)
  rw [integral_map continuous_projIcc.measurable.aemeasurable hf.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal hl.le, smul_eq_mul] at ht
  exact ht

theorem cellExtrapolations (h : CellChange O p m μ l L δ C) : Extrapolate p m C ∧ Extrapolate m p C := by
  have h0 : Paper.parisiCDF p.val 0 = Paper.parisiCDF m.val 0 := by
    by_contra he
    exact lt_irrefl _ (h.inside (h.support 0 ⟨le_rfl,zero_le_one⟩ he).1).1
  constructor
  · refine extrapolate p m h0 ?_ (fun x hx y hy hxy => (h.ratio x hx y hy hxy).1)
    intro x hx he
    exact (h.support x hx he).2.2.2
  · refine extrapolate m p h0.symm ?_ (fun x hx y hy hxy => (h.ratio x hx y hy hxy).2)
    intro x hx he
    have hu := (h.support x hx (Ne.symm he)).2.2
    refine ⟨hu.1,?_⟩
    rw [← neg_sub (Paper.parisiCDF p.val x), mul_neg, abs_neg]
    exact hu.2.2

private theorem costAt (hc : 0 < C) (hl : 0 < L) (hd : 0 < δ)
    (h : CellChange O p m μ l L δ C) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) :
    increment O p m C z + increment O m p C z ≤
      (Ioc l (l+L)).indicator
        (fun t => C*δ*L*|realMean O p t - realMean O m t| + (C*δ*L)^2*(2*C)) z := by
  have heq : increment O p m C z + increment O m p C z =
      (Paper.parisiCDF p.val z - Paper.parisiCDF m.val z)*(realMean O p z - realMean O m z) +
      (Paper.parisiCDF p.val z - Paper.parisiCDF m.val z)^2 *
        (C*(realMean O p z + realMean O m z)) := by unfold increment; ring
  rw [heq]
  by_cases he : Paper.parisiCDF p.val z = Paper.parisiCDF m.val z
  · simp only [he, sub_self, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  obtain ⟨hi,hb,_⟩ := h.support z (Ioc_subset_Icc_self hz) he
  rw [indicator_of_mem hi]
  have hv : C*(realMean O p z + realMean O m z) ≤ 2*C := by
    rw [mul_comm 2 C]
    exact mul_le_mul_of_nonneg_left (by linarith [(meanBounds O p z).2, (meanBounds O m z).2]) hc.le
  refine add_le_add ?_ ?_
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  · refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2

theorem cellCost [IsFiniteMeasure μ] (hc : 0 < C) (hl : 0 < L) (hd : 0 < δ)
    (h : CellChange O p m μ l L δ C) :
    pairEnergy O p m C ≤ halfScale O * ((C+2*C^3) * (δ*L^2*clockChange O p m μ + δ^2*L^3)) := by
  let S := Ioc (0:ℝ) 1
  let I := Ioc l (l+L)
  let f := fun z => |realMean O p z - realMean O m z|
  have hi : Integrable (fun z => increment O p m C z + increment O m p C z) (volume.restrict S) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      ((incrementInt O p m C).add (incrementInt O m p C))
  have hm (k : Profile O.s) : Continuous (realMean O k) :=
    continuous_vectorMeanOverlapReal k.val O.β (oldTime O) O.s (oldTimeBound O)
  have hf (u v : ℝ) : Integrable f (volume.restrict (Ioc u v)) :=
    ((hm p).sub (hm m)).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hF (u v : ℝ) := ((hf u v).const_mul (C*δ*L)).add
    (integrable_const ((C*δ*L)^2*(2*C)))
  have h₁ := integral_mono_ae hi ((hF 0 1).indicator (s := I) measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun _ => costAt O p m μ hc hl hd h))
  have hv : volume.real (Ioc l (l+L)) = L := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hl.le]
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset h.inside,
    integral_add' ((hf l (l+L)).const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, measureReal_restrict_apply_univ, hv] at h₁
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ halfScale O from by
    have := O.timeRange.1
    unfold halfScale
    positivity)
  refine (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (covered O p m μ hl h) (by positivity)) le_rfl)).trans ?_
  have hn : 0 ≤ clockChange O p m μ := integral_nonneg fun _ => abs_nonneg _
  linarith only [show 0 ≤ 2*C^3*δ*L^2*clockChange O p m μ + C*δ^2*L^3 by positivity]

theorem cellClock [IsFiniteMeasure μ] (hρ : 0 < O.ρ) (hc : 0 < C)
    (hl : 0 < L) (hd : 0 < δ) (hm : μ.real univ ≤ 4)
    (h : CellChange O p m μ l L δ C) :
    clockChange O p m μ ^ 2 ≤
      4 * (∫ z, localMoment (atProfile O p) z + localMoment (atProfile O m) z ∂μ) *
        (4 * (halfScale O * ((C+2*C^3) * (δ*L^2*clockChange O p m μ + δ^2*L^3)))) := by
  obtain ⟨hp,hq⟩ := cellExtrapolations O p m μ h
  exact changeBound O p m hρ μ hm _ hp hq
    (mul_le_mul_of_nonneg_left (cellCost O p m μ hc hl hd h) (by norm_num))

theorem halfScale_radius (hρ : O.ρ = radius O.N ^ 2) :
    halfScale O = O.β^2 / (2 * radius O.N^3) := by
  have hn := O.positiveSize
  have hN : (O.N:ℝ) * radius O.N^5 = 1 := by
    unfold radius
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    rw [show -(1/5:ℝ) * ↑(5:ℕ) = -1 by norm_num,Real.rpow_neg_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  have hr := radius_pos hn
  unfold halfScale
  rw [hρ]
  apply (eq_div_iff (by positivity)).mpr
  linear_combination O.β^2*hN

end
end SKSharp
