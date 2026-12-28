module
public import SKUpper.Assemblies.III.ColumnHeatRecordV3
public import QuantitativeFollowup.FollowupCavityMixtureMovingCovariance
public import SKUpper.Marked.DyadicRowLimit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativeFollowup QuantitativePaper
open scoped BigOperators

namespace SKUpper.ColumnHeat

def retimedShiftRow (D : Trial) (b : ℝ) (x : Field D.N) : CascadeRow (D.N + 1) :=
  let R := columnRow D (fun i => x i)
  { R with clock := fun i q =>
      if i.val = D.N then R.clock i q - b * extendedMean D q else R.clock i q }

@[simp] theorem retimedShiftRow_zero (D : Trial) (x : Field D.N) :
    retimedShiftRow D 0 x = columnRow D (fun i => x i) := by
  unfold retimedShiftRow
  simp only [zero_mul, sub_zero, ite_self]

theorem retimedShiftRow_eq_heatedColumnWithShifts (D : Trial) (ζ : Level) (x : Field D.N) :
    retimedShiftRow D ((ζ : ℝ) * incidentVariance D) x =
      heatedColumnWithShifts D ζ (fun i => x i) := by
  unfold retimedShiftRow heatedColumnWithShifts columnHeatRow
  rfl

inductive SpinMoment
  | active
  | prior
  | joint

def spinMomentTest (D : Trial) (q : Level) : SpinMoment → ColumnSample D → ℝ
  | .active => columnActive D
  | .prior => columnProtected D q
  | .joint => fun z => columnActive D z * columnProtected D q z

def retimedNormalizer (D : Trial) (z : ℝ × Field D.N) : ℝ :=
  rootNormalizer (retimedShiftRow D z.1 z.2)

def retimedMoment (D : Trial) (p q : Level) (test : SpinMoment) (z : ℝ × Field D.N) : ℝ :=
  ∫ w, spinMomentTest D q test w
    ∂rawLaw (retimedShiftRow D z.1 z.2) (protectedSchedule p q) protectedTree

structure RetimedMomentJetsOn (D : Trial) (p q : Level) (l r : ℝ) : Prop where
  interior : (0 : ℝ) ∈ Ioo l r
  root : Nonempty (CavityMovingRowHeatData (retimedNormalizer D) l r)
  moment : ∀ test : SpinMoment, Nonempty (CavityMovingRowHeatData
    (fun z => retimedNormalizer D z * retimedMoment D p q test z) l r)
  zero_factor : ∀ b ∈ Ioo l r,
    retimedMoment D p q .joint (b, 0) =
      retimedMoment D p q .active (b, 0) * retimedMoment D p q .prior (b, 0)
  root_derivative : fderiv ℝ (fun x => retimedNormalizer D (0, x)) 0 = 0
  active_derivative : fderiv ℝ (fun x => retimedMoment D p q .active (0, x)) 0 = 0

def RetimedMomentJetsV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ p q : Level, orderedOriginals D p q → ∃ l r, RetimedMomentJetsOn D p q l r

def shiftMask {n : ℕ} (keep : Fin n → Bool) : Field n →L[ℝ] Field n :=
  (show Field n →ₗ[ℝ] Field n from
    { toFun := fun x => WithLp.toLp 2 (fun i => if keep i then x i else 0)
      map_add' := fun x y => by ext i; by_cases h : keep i <;> simp [h]
      map_smul' := fun c x => by ext i; by_cases h : keep i <;> simp [h] }).toContinuousLinearMap

@[simp] theorem shiftMask_apply {n : ℕ} (keep : Fin n → Bool) (x : Field n) (i : Fin n) :
    shiftMask keep x i = if keep i then x i else 0 := rfl

def RetimedMomentMixtureV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ p q : Level, orderedOriginals D p q →
    ∀ (keep : Fin D.N → Bool) (scale : ℝ), 0 ≤ scale →
    ∀ (ζ : Level) (test : SpinMoment),
      let b := (ζ : ℝ) * incidentVariance D
      let v := (ζ : ℝ) * scale
      let R := heatedColumnWithVariances D ζ (fun i => if keep i then v else 0)
      (∫ w, spinMomentTest D q test w ∂rawLaw R (protectedSchedule p q) protectedTree) =
        cavityRowWeightedAverage (fun x => retimedNormalizer D (b, shiftMask keep x))
          (fun x => retimedMoment D p q test (b, shiftMask keep x)) v

private theorem fderiv_comp_linear {n : ℕ} (F : Field n → ℝ) (A : Field n →L[ℝ] Field n)
    (hf : ContDiff ℝ 2 F) (x : Field n) :
    fderiv ℝ (fun y => F (A y)) x = (fderiv ℝ F (A x)).comp A :=
  (((hf.differentiable (by norm_num) (A x)).hasFDerivAt.comp x A.hasFDerivAt).fderiv)

private def postcomposeMask {n : ℕ} (A : Field n →L[ℝ] Field n) :
    (Field n →L[ℝ] ℝ) →L[ℝ] (Field n →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ (Field n) (Field n) ℝ).flip A

private theorem hessian_comp_linear {n : ℕ} (F : Field n → ℝ) (A : Field n →L[ℝ] Field n)
    (hf : ContDiff ℝ 2 F) (x : Field n) :
    fderiv ℝ (fderiv ℝ (fun y => F (A y))) x =
      ((postcomposeMask A).comp (fderiv ℝ (fderiv ℝ F) (A x))).comp A := by
  have hc : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by norm_num)
  have he : fderiv ℝ (fun y => F (A y)) = postcomposeMask A ∘ fderiv ℝ F ∘ A :=
    funext (fderiv_comp_linear F A hf)
  rw [he]
  exact ((postcomposeMask A).hasFDerivAt.comp x
    (((hc.differentiable (by norm_num) (A x)).hasFDerivAt.comp x A.hasFDerivAt))).fderiv

private def movingHeatData_comp_linear {n : ℕ} (F : ℝ × Field n → ℝ) (l r : ℝ)
    (hF : CavityMovingRowHeatData F l r) (A : Field n →L[ℝ] Field n) :
    CavityMovingRowHeatData (fun z => F (z.1, A z.2)) l r := by
  let domain := Ioo l r ×ˢ (univ : Set (Field n))
  let chart := fun z : ℝ × Field n => (z.1, A z.2)
  let C := 1 + ‖A‖ + ‖postcomposeMask A‖ * ‖A‖
  have hOp := norm_nonneg A
  have hPost := norm_nonneg (postcomposeMask A)
  have hProd := mul_nonneg hPost hOp
  have hOne : 1 ≤ C := by dsimp [C]; linarith
  have hFirst : ‖A‖ ≤ C := by dsimp [C]; linarith
  have hSecond : ‖postcomposeMask A‖ * ‖A‖ ≤ C := by dsimp [C]; linarith
  have hC : 0 ≤ C := zero_le_one.trans hOne
  have hChart : Continuous chart := continuous_fst.prodMk (A.continuous.comp continuous_snd)
  have hMap : MapsTo chart domain domain := fun z hz => ⟨hz.1, mem_univ _⟩
  have hBound (y : Field n) : Real.exp (hF.rate * ‖A y‖) ≤
      Real.exp ((hF.rate * ‖A‖) * ‖y‖) :=
    Real.exp_le_exp.mpr (by simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left (A.le_opNorm y) hF.rate_nonneg)
  have hStep (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (y₀ : Field n) :
      x * (hF.bound * Real.exp (hF.rate * ‖A y₀‖)) ≤
        y * (hF.bound * Real.exp ((hF.rate * ‖A‖) * ‖y₀‖)) :=
    mul_le_mul hxy (mul_le_mul_of_nonneg_left (hBound y₀) hF.bound_nonneg)
      (by positivity [hF.bound_nonneg]) (hx.trans hxy)
  refine ⟨fun b hb => (hF.smooth b hb).comp A.contDiff, hF.continuous.comp hChart.continuousOn hMap,
    ?_, C * hF.bound, hF.rate * ‖A‖, mul_nonneg hC hF.bound_nonneg,
    mul_nonneg hF.rate_nonneg (norm_nonneg _), ?_, ?_, ?_⟩
  · have hh := hF.hessian_continuous.comp hChart.continuousOn hMap
    apply ((continuousOn_const.clm_comp hh).clm_comp continuousOn_const).congr
    intro z hz
    exact hessian_comp_linear (fun y => F (z.1, y)) A (hF.smooth z.1 hz.1) z.2
  · intro b hb y
    simpa only [one_mul, mul_assoc] using
      (hF.value b hb (A y)).trans
        (by simpa only [one_mul, mul_assoc] using hStep 1 C zero_le_one hOne y)
  · intro b hb y
    rw [fderiv_comp_linear _ A (hF.smooth b hb) y]
    calc
      _ ≤ ‖fderiv ℝ (fun x => F (b, x)) (A y)‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A‖ * (hF.bound * Real.exp (hF.rate * ‖A y‖)) := by
        rw [mul_comm ‖A‖]
        exact mul_le_mul_of_nonneg_right (hF.first b hb (A y)) (norm_nonneg _)
      _ ≤ _ := by
        simpa only [mul_assoc] using hStep ‖A‖ C hOp hFirst y
  · intro b hb y
    rw [hessian_comp_linear _ A (hF.smooth b hb) y]
    calc
      _ ≤ ‖(postcomposeMask A).comp (fderiv ℝ (fderiv ℝ (fun x => F (b, x))) (A y))‖ * ‖A‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖postcomposeMask A‖ * (hF.bound * Real.exp (hF.rate * ‖A y‖))) * ‖A‖ :=
        mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (hF.second b hb (A y)) (norm_nonneg _))) (norm_nonneg _)
      _ = (‖postcomposeMask A‖ * ‖A‖) * (hF.bound * Real.exp (hF.rate * ‖A y‖)) := by ring
      _ ≤ _ := by
        simpa only [mul_assoc] using hStep (‖postcomposeMask A‖ * ‖A‖) C
          hProd hSecond y

private theorem directional_hessian {n : ℕ} (F : Field n → ℝ) (hf : ContDiff ℝ 2 F) (i : Fin n) :
    fderiv ℝ (fderiv ℝ F) 0 (EuclideanSpace.basisFun (Fin n) ℝ i)
      (EuclideanSpace.basisFun (Fin n) ℝ i) =
      deriv (deriv (fun t => F (WithLp.toLp 2 (columnDirection i t)))) 0 := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ i
  have hline (t : ℝ) : (WithLp.toLp 2 (columnDirection i t) : Field n) = t • b := by
    ext j
    by_cases hij : j = i <;> simp [b, columnDirection, EuclideanSpace.basisFun_apply, hij]
  simp only [hline]
  have hlin (t : ℝ) : HasDerivAt (fun s : ℝ => s • b) b t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const b
  have hfirst (t : ℝ) : deriv (fun s : ℝ => F (s • b)) t = fderiv ℝ F (t • b) b :=
    ((hf.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (hlin t)).deriv
  rw [funext hfirst]
  have hc : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (by norm_num)
  have hsecond :=
    ((hc.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 (hlin 0)).clm_apply
      (hasDerivAt_const 0 b)
  simpa only [Function.comp_apply, zero_smul, map_zero, add_zero] using hsecond.deriv.symm

private theorem masked_trace {n : ℕ} (F : Field n → ℝ) (hf : ContDiff ℝ 2 F)
    (keep : Fin n → Bool) :
    cavityRowHessianTrace (fun x => F (shiftMask keep x)) =
      ∑ i ∈ Finset.univ.filter (fun i => keep i),
        deriv (deriv (fun t => F (WithLp.toLp 2 (columnDirection i t)))) 0 := by
  rw [Finset.sum_filter]
  unfold cavityRowHessianTrace
  apply Finset.sum_congr rfl
  intro i _
  rw [directional_hessian (fun x => F (shiftMask keep x))
    (hf.comp (shiftMask keep).contDiff) i]
  by_cases hi : keep i
  · rw [ite_eq_left hi]
    congr 2
    funext t
    congr 1
    ext j
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp [columnDirection, hji]
  · rw [ite_eq_right hi]
    have he (t : ℝ) : shiftMask keep (WithLp.toLp 2 (columnDirection i t)) = 0 := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [hi]
      · simp [columnDirection, hji]
    simp [he]

private theorem incidentVariance_nonneg (D : Trial) : 0 ≤ incidentVariance D := by
  have hN : (1 : ℝ) ≤ D.N := by exact_mod_cast D.positiveSize
  unfold incidentVariance oldTime
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
    (sub_nonneg.mpr hN)) (Nat.cast_nonneg _)

theorem heatedColumn_derivativeV3
    (rows : Marked.TrialRowsAdmissibleStatement)
    (jets : RetimedMomentJetsV3Statement) (mixture : RetimedMomentMixtureV3Statement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (domain : sourceTestDomain D K tag) (p q : Level) (hpq : orderedOriginals D p q)
    (keep : Fin D.N → Bool) (count : ℝ) (hc : 0 < count) :
    let scale := incidentVariance D / count
    HasDerivWithinAt (fun a : ℝ => columnReadout D p q
      (heatedColumnWithVariances D (sourceParameter a)
        (fun i => if keep i then (sourceParameter a : ℝ) * scale else 0)))
      (incidentVariance D / (2 * count) *
        ∑ i ∈ Finset.univ.filter (fun i => keep i),
          deriv (deriv (fun t => columnCovariance D p q (columnDirection i t))) 0)
      (Icc 0 1) 0 := by
  classical
  obtain ⟨l, r, hj⟩ := jets D K tag domain p q hpq
  let Z := retimedNormalizer D
  let f := retimedMoment D p q .active
  let g := retimedMoment D p q .prior
  let h := retimedMoment D p q .joint
  let A := shiftMask keep
  let Zm := fun z : ℝ × Field D.N => Z (z.1, A z.2)
  let fm := fun z : ℝ × Field D.N => f (z.1, A z.2)
  let gm := fun z : ℝ × Field D.N => g (z.1, A z.2)
  let hm := fun z : ℝ × Field D.N => h (z.1, A z.2)
  let scale := incidentVariance D / count
  have hs : 0 ≤ scale := div_nonneg (incidentVariance_nonneg D) hc.le
  let hZ := hj.root.some
  have hData (test : SpinMoment) := (hj.moment test).some
  have hZpos (x : Field D.N) : 0 < Z (0, x) := by
    change 0 < rootNormalizer (retimedShiftRow D 0 x)
    rw [retimedShiftRow_zero]
    exact (Marked.rowRoot_integrable_of_admissible _ ((rows D K tag domain.2.1 domain.2.2).2 _)).1.2
  have hSmooth (test : SpinMoment) : ContDiff ℝ 2 (fun x => retimedMoment D p q test (0, x)) := by
    convert ((hData test).smooth 0 hj.interior).div
      (hZ.smooth 0 hj.interior) (fun x => (hZpos x).ne') using 1
    funext x
    exact (mul_div_cancel_left₀ _ (hZpos x).ne').symm
  have hCov (x : Field D.N) :
      h (0, x) - f (0, x) * g (0, x) = columnCovariance D p q (fun i => x i) := by
    simp only [h, f, g, retimedMoment, retimedShiftRow_zero]
    rfl
  have hZ' : fderiv ℝ (fun x => Zm (0, x)) 0 = 0 := by
    rw [show (fun x => Zm (0, x)) = (fun x => Z (0, A x)) by rfl,
      fderiv_comp_linear _ A (hZ.smooth 0 hj.interior), map_zero, hj.root_derivative]
    rfl
  have hf' : fderiv ℝ (fun x => fm (0, x)) 0 = 0 := by
    rw [show (fun x => fm (0, x)) = (fun x => f (0, A x)) by rfl,
      fderiv_comp_linear _ A (hSmooth .active), map_zero, hj.active_derivative]
    rfl
  have hDerivative := hasDerivWithinAt_cavityMovingRowWeightedCovariance_zero Zm fm gm hm
    l r 0 (-count) (movingHeatData_comp_linear _ l r hZ A)
    (movingHeatData_comp_linear _ l r (hData .active) A)
    (movingHeatData_comp_linear _ l r (hData .prior) A)
    (movingHeatData_comp_linear _ l r (hData .joint) A)
    hj.interior (by simpa [Zm] using hZpos 0)
    ((hSmooth .active).comp A.contDiff) ((hSmooth .prior).comp A.contDiff)
    ((hSmooth .joint).comp A.contDiff) hZ' hf'
    (fun b hb => by simpa [fm, gm, hm] using hj.zero_factor b hb)
  have hScale : HasDerivWithinAt (fun a : ℝ => scale * a) scale (Icc 0 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul scale).hasDerivWithinAt
  have hComp := hDerivative.comp_of_eq 0 hScale (fun a ha => mul_nonneg hs ha.1) (by simp)
  let F := fun x : Field D.N => h (0, x) - f (0, x) * g (0, x)
  have hTrace := masked_trace F ((hSmooth .joint).sub ((hSmooth .active).mul (hSmooth .prior))) keep
  have hSum :
      (∑ i ∈ Finset.univ.filter (fun i => keep i),
        deriv (deriv (fun t => F (WithLp.toLp 2 (columnDirection i t)))) 0) =
      ∑ i ∈ Finset.univ.filter (fun i => keep i),
        deriv (deriv (fun t => columnCovariance D p q (columnDirection i t))) 0 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [F, hCov]
  rw [show (fun x => hm (0, x) - fm (0, x) * gm (0, x)) =
    (fun x => F (shiftMask keep x)) by rfl, hTrace, hSum] at hComp
  have hCoef (s : ℝ) : (1 / 2 * s) * scale =
      incidentVariance D / (2 * count) * s := by
    dsimp [scale]
    ring
  rw [hCoef] at hComp
  have hMixture (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
      columnReadout D p q (heatedColumnWithVariances D (sourceParameter a)
        (fun i => if keep i then (sourceParameter a : ℝ) * scale else 0)) =
      cavityMovingRowWeightedCovariance Zm fm gm hm 0 (-count) (scale * a) := by
    let ζ := sourceParameter a
    have hζ : (ζ : ℝ) = a := by
      dsimp [ζ, sourceParameter]
      rw [coe_projIcc, min_eq_right ha.2, max_eq_right ha.1]
    have hB : 0 - -count * (scale * a) = (ζ : ℝ) * incidentVariance D := by
      rw [hζ]
      dsimp [scale]
      field_simp [hc.ne']
      <;> ring
    have hV : (ζ : ℝ) * scale = scale * a := by rw [hζ, mul_comm]
    have hM := mixture D K tag domain p q hpq keep scale hs ζ
    unfold cavityMovingRowWeightedCovariance
    rw [hB]
    change
      (∫ w, spinMomentTest D q .joint w ∂rawLaw
        (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0))
        (protectedSchedule p q) protectedTree) -
      (∫ w, spinMomentTest D q .active w ∂rawLaw
        (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0))
        (protectedSchedule p q) protectedTree) *
      (∫ w, spinMomentTest D q .prior w ∂rawLaw
        (heatedColumnWithVariances D ζ (fun i => if keep i then (ζ : ℝ) * scale else 0))
        (protectedSchedule p q) protectedTree) = _
    rw [hM .joint, hM .active, hM .prior, hV]
  exact hComp.congr_of_mem (fun a ha => hMixture a ha) (by norm_num)

theorem physicalColumnFullSiteHeat_of_retimedJetsV3
    (rows : Marked.TrialRowsAdmissibleStatement)
    (jets : RetimedMomentJetsV3Statement) (mixture : RetimedMomentMixtureV3Statement) :
    PhysicalColumnFullSiteHeatStatement := by
  intro D K tag hD p q hp hq hqp
  have domain : sourceTestDomain D K tag := ⟨hD.1, hD.2.1, hD⟩
  have hpq : orderedOriginals D p q := ⟨⟨hp.2, hp.1⟩, ⟨hq.2, hq.1⟩, hqp⟩
  have hn : 0 < (D.N : ℝ) := by exact_mod_cast D.positiveSize
  have h := heatedColumn_derivativeV3 rows jets mixture D K tag domain p q hpq (fun _ => true) D.N hn
  dsimp only at h
  simp only [Finset.filter_true, ite_true] at h
  apply h.congr_of_mem
  · intro a _
    change columnReadout D p q (columnHeatRow D (sourceParameter a)) = _
    rw [fullSite_variance_row]
    simp only [mul_div_assoc]
  · norm_num

theorem activeProtectedColumnLaw_of_retimedJetsV3
    (rows : Marked.TrialRowsAdmissibleStatement)
    (jets : RetimedMomentJetsV3Statement) (mixture : RetimedMomentMixtureV3Statement)
    (endpoint : PhysicalSourceEndpointStatement) : ActiveProtectedColumnLawStatement := by
  apply columnLaw_of_restHeat endpoint (physicalColumnFullSiteHeat_of_retimedJetsV3 rows jets mixture)
  intro D K tag domain p q hpq
  have hn : 0 < ((D.N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D.N - 1 by have := domain.2.1; omega)
  have h := heatedColumn_derivativeV3 rows jets mixture D K tag domain p q hpq
    (fun i => decide (i.val < D.N - 1)) ((D.N - 1 : ℕ) : ℝ) hn
  dsimp only at h
  simp only [decide_eq_true_eq] at h
  apply h.congr_of_mem
  · intro a _
    rw [firstRest_variance_row]
    simp only [mul_div_assoc]
  · norm_num

end SKUpper.ColumnHeat
