module
public import ShortThermalTrace
public import QuantitativePaper.VectorPhysicalFutureConditionalLaw

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped InnerProductSpace ENNReal

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

private instance : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

def spinComponent (i : Fin D.N) (z : Sample D) : ℝ := Paper.spinSign (z.2 i)

def meanComponent (q : Level) (i : Fin D.N) (z : Sample D) : ℝ := spinMean D q z.1 i

theorem spinComponent_measurable (i : Fin D.N) : Measurable (spinComponent D i) :=
  (measurable_of_finite fun σ : Configuration D.N => Paper.spinSign (σ i)).comp measurable_snd

theorem spinComponent_abs_le (i : Fin D.N) (z : Sample D) : |spinComponent D i z| ≤ 1 :=
  (Paper.abs_spinSign _).le

theorem meanComponent_adapted (q : Level) (i : Fin D.N) :
    Measurable[brownianPast D q] (meanComponent D q i) :=
  adapted_vectorMeasureSpinMean_joint _ _ _ _ _ _

theorem meanComponent_measurable (q : Level) (i : Fin D.N) :
    Measurable (meanComponent D q i) :=
  (meanComponent_adapted D q i).mono (vectorSpinPast_le _ _) le_rfl

theorem meanComponent_abs_le (q : Level) (i : Fin D.N) (z : Sample D) :
    |meanComponent D q i z| ≤ 1 :=
  vectorMeasureSpinMean_component_bound _ _ _ _ _ _ _

theorem spinResidualProduct_condExp (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (q : Level) (i j : Fin D.N) :
    (physicalLaw D)[fun z =>
      (spinComponent D i z - meanComponent D q i z) *
        (spinComponent D j z - meanComponent D q j z) | brownianPast D q] =ᵐ[physicalLaw D]
      fun z => spinCovariance D q z.1 i j := by
  let μ := physicalLaw D
  let m := brownianPast D q
  let yi := spinComponent D i
  let yj := spinComponent D j
  let xi := meanComponent D q i
  let xj := meanComponent D q j
  let B := yi*yj
  let E := xi*yj
  let F := xj*yi
  let G := xi*xj
  have hm : m ≤ Prod.instMeasurableSpace := vectorSpinPast_le _ _
  have hyi := spinComponent_measurable D i
  have hyj := spinComponent_measurable D j
  have hxi := meanComponent_measurable D q i
  have hxj := meanComponent_measurable D q j
  have hxia := (meanComponent_adapted D q i).stronglyMeasurable
  have hxja := (meanComponent_adapted D q j).stronglyMeasurable
  have hyib : ∀ z, |yi z| ≤ 1 := spinComponent_abs_le D i
  have hyjb : ∀ z, |yj z| ≤ 1 := spinComponent_abs_le D j
  have hxib : ∀ z, |xi z| ≤ 1 := meanComponent_abs_le D q i
  have hxjb : ∀ z, |xj z| ≤ 1 := meanComponent_abs_le D q j
  have int {f : Sample D → ℝ} (hf : Measurable[Prod.instMeasurableSpace] f)
      (hfb : ∀ z, |f z| ≤ 1) :
      Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (hfb z))
  have prodBound {f g : Sample D → ℝ} (hf : ∀ z, |f z| ≤ 1) (hg : ∀ z, |g z| ≤ 1)
      (z : Sample D) : |(f*g) z| ≤ 1 := by
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_mul (hf z) (hg z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hBi : Integrable B μ := int (hyi.mul hyj) (prodBound hyib hyjb)
  have hEi : Integrable E μ := int (hxi.mul hyj) (prodBound hxib hyjb)
  have hFi : Integrable F μ := int (hxj.mul hyi) (prodBound hxjb hyib)
  have hGi : Integrable G μ := int (hxi.mul hxj) (prodBound hxib hxjb)
  obtain ⟨hobs,hspin⟩ := native.spin.1 D hN ht
  have hs (k : Fin D.N) :
      (physicalLaw D)[fun z => Paper.spinSign (z.2 k) | brownianPast D q] =ᵐ[physicalLaw D]
        fun z => spinMean D q z.1 k := by
    rw [← hobs q]
    exact (hspin q k k).1
  have hyi' := hs i
  have hyj' := hs j
  change μ[yi | m] =ᵐ[μ] xi at hyi'
  change μ[yj | m] =ᵐ[μ] xj at hyj'
  have hBij := (hspin q i j).2.1
  rw [hobs q] at hBij
  change μ[B | m] =ᵐ[μ] (fun z => spinCovariance D q z.1 i j + G z) at hBij
  have hEproj := condExp_stronglyMeasurable_mul_of_bound hm hxia (int hyj hyjb) 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hxib ω))
  have hFproj := condExp_stronglyMeasurable_mul_of_bound hm hxja (int hyi hyib) 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hxjb ω))
  have hGproj := condExp_of_stronglyMeasurable hm (hxia.mul hxja) hGi
  have he : (fun z => (yi z-xi z)*(yj z-xj z)) = B-E-F+G := by
    funext z
    simp only [B,E,F,G,Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
    ring
  change μ[fun z => (yi z-xi z)*(yj z-xj z) | m] =ᵐ[μ] _
  rw [he]
  filter_upwards [condExp_add ((hBi.sub hEi).sub hFi) hGi m,
    condExp_sub (hBi.sub hEi) hFi m, condExp_sub hBi hEi m,
    hyi',hyj',hBij,hEproj,hFproj] with z h0 h1 h2 hi hj hB' hE' hF'
  rw [h0, Pi.add_apply, h1, Pi.sub_apply, h2, Pi.sub_apply, hGproj]
  change μ[E | m] z = xi z * μ[yj | m] z at hE'
  change μ[F | m] z = xj z * μ[yi | m] z at hF'
  rw [hB', hE', hF', hi, hj]
  simp only [G, Pi.mul_apply]
  ring

theorem direction_eq_component (p u : Level) (z : Path.Point D) :
    direction D p u z = (∑ i, meanComponent D p i z *
      (spinComponent D i z - meanComponent D u i z)) / (D.N : ℝ) := by
  let c := (Real.sqrt (D.N : ℝ))⁻¹
  have hc : c^2 = (D.N : ℝ)⁻¹ := by
    rw [show c = (Real.sqrt (D.N : ℝ))⁻¹ from rfl, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  change ⟪c • spinMean D p z.1, c • spinVector z.2 - c • spinMean D u z.1⟫_ℝ = _
  rw [← smul_sub, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two, hc]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, spinVector, PiLp.sub_apply,
    spinComponent, meanComponent]
  simp_rw [mul_comm (_ - _)]
  rw [div_eq_mul_inv, mul_comm]

theorem integratedResidualComponents (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q u : Level} (hpu : p ≤ u) (hqu : q ≤ u) (i j : Fin D.N) :
    (∫ z, (meanComponent D p i z * meanComponent D q j z) *
        ((spinComponent D i z - meanComponent D u i z) *
          (spinComponent D j z - meanComponent D u j z)) ∂physicalLaw D) =
      ∫ z, (meanComponent D p i z * meanComponent D q j z) * spinCovariance D u z.1 i j
        ∂physicalLaw D := by
  let μ := physicalLaw D
  let m := brownianPast D u
  let W := meanComponent D p i * meanComponent D q j
  let R := fun z => (spinComponent D i z - meanComponent D u i z) *
    (spinComponent D j z - meanComponent D u j z)
  have hm : m ≤ Prod.instMeasurableSpace := vectorSpinPast_le _ _
  have adapt {r : Level} (hru : r ≤ u) (k : Fin D.N) :
      Measurable[m] (meanComponent D r k) := (meanComponent_adapted D r k).mono
    (MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).mono
      (Real.toNNReal_mono hru))) le_rfl
  have hW : Measurable[m] W := (adapt hpu i).mul (adapt hqu j)
  have hR : Measurable[Prod.instMeasurableSpace] R :=
    ((spinComponent_measurable D i).sub (meanComponent_measurable D u i)).mul
      ((spinComponent_measurable D j).sub (meanComponent_measurable D u j))
  have hWb : ∀ z, ‖W z‖ ≤ 1 := by
    intro z
    simp only [W, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (meanComponent_abs_le D p i z) (meanComponent_abs_le D q j z)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hRb (k : Fin D.N) (z : Sample D) :
      |spinComponent D k z - meanComponent D u k z| ≤ 2 :=
    (abs_sub _ _).trans ((add_le_add (spinComponent_abs_le D k z)
      (meanComponent_abs_le D u k z)).trans (by norm_num))
  have hRi : Integrable R μ := Integrable.of_bound hR.aestronglyMeasurable 4 <|
    .of_forall fun z => by
      simp only [R, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (hRb i z) (hRb j z) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  change (∫ z, (W * R) z ∂μ) = _
  rw [← integral_condExp hm]
  apply integral_congr_ae
  filter_upwards [condExp_stronglyMeasurable_mul_of_bound hm hW.stronglyMeasurable hRi 1
    (.of_forall hWb), spinResidualProduct_condExp D hN ht u i j] with z hWR hR'
  rw [hWR, Pi.mul_apply]
  change μ[R | m] z = _ at hR'
  rw [hR']
  rfl

theorem residualCovariance_eq_nativeMatrix (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {p q u : Level} (hpu : p ≤ u) (hqu : q ≤ u) :
    residualCovariance D p q u =
      (∫ z, ∑ i, ∑ j, meanComponent D p i z * meanComponent D q j z *
          spinCovariance D u z.1 i j ∂physicalLaw D) / (D.N : ℝ)^2 := by
  let W (i j : Fin D.N) : Sample D → ℝ := meanComponent D p i * meanComponent D q j
  let R (i j : Fin D.N) (z : Sample D) :=
    (spinComponent D i z - meanComponent D u i z) *
      (spinComponent D j z - meanComponent D u j z)
  let f (i j : Fin D.N) := W i j * R i j
  let g (i j : Fin D.N) (z : Sample D) := W i j z * spinCovariance D u z.1 i j
  have hf (i j : Fin D.N) : Measurable (f i j) :=
    ((meanComponent_measurable D p i).mul (meanComponent_measurable D q j)).mul
      (((spinComponent_measurable D i).sub (meanComponent_measurable D u i)).mul
        ((spinComponent_measurable D j).sub (meanComponent_measurable D u j)))
  have hfInt (i j : Fin D.N) : Integrable (f i j) (physicalLaw D) := by
    apply Integrable.of_bound (hf i j).aestronglyMeasurable 4
    filter_upwards with z
    simp only [f, W, R, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    have hb (k : Fin D.N) : |spinComponent D k z - meanComponent D u k z| ≤ 2 :=
      (abs_sub _ _).trans ((add_le_add (spinComponent_abs_le D k z)
        (meanComponent_abs_le D u k z)).trans (by norm_num))
    calc
      _ ≤ (1 : ℝ)*1* (2*2) := by
        exact mul_le_mul
          (mul_le_mul (meanComponent_abs_le D p i z) (meanComponent_abs_le D q j z)
            (abs_nonneg _) zero_le_one)
          (mul_le_mul (hb i) (hb j) (abs_nonneg _) (by norm_num))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _ = 4 := by norm_num
  have hgInt (i j : Fin D.N) : Integrable (g i j) (physicalLaw D) := by
    let k := fun z : Sample D => W i j z *
      vectorMeasureSpinCovariance D.profile.val D.β (oldTime D) D.s (oldTimeBound D) u z.1 i j
    have he : g i j =ᵐ[physicalLaw D] k :=
      (covariance_ae_eq_native D hN ht u).mono fun z hz => by simp only [g, k, hz]
    refine (Integrable.of_bound ?_ 2 ?_).congr he.symm
    · exact (((meanComponent_measurable D p i).mul (meanComponent_measurable D q j)).mul
        ((measurable_vectorMeasureSpinCovariance_entry D.profile.val D.β (oldTime D) D.s
          (oldTimeBound D) u i j).comp measurable_fst)).aestronglyMeasurable
    · have h := (measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N) D.profile.val D.β
        (oldTime D) D.s (oldTimeBound D)).quasiMeasurePreserving.ae
          (vectorMeasureSpinCovariance_entry_bound (n := D.N) D.profile.val D.β (oldTime D)
            D.s (oldTimeBound D) u)
      filter_upwards [h] with z hz
      simp only [k, W, Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (mul_le_mul (meanComponent_abs_le D p i z) (meanComponent_abs_le D q j z)
        (abs_nonneg _) zero_le_one) (hz i j) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  change (∫ z, direction D p u z * direction D q u z ∂Path.law D) =
    (∫ z, ∑ i, ∑ j, g i j z ∂physicalLaw D) / (D.N : ℝ)^2
  calc
    _ = (∫ z, ∑ i, ∑ j, f i j z ∂Path.law D) / (D.N : ℝ)^2 := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards with z
      rw [direction_eq_component, direction_eq_component, div_mul_div_comm, ← pow_two,
        Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      change meanComponent D p i z * (spinComponent D i z - meanComponent D u i z) *
        (meanComponent D q j z * (spinComponent D j z - meanComponent D u j z)) =
        meanComponent D p i z * meanComponent D q j z *
          ((spinComponent D i z - meanComponent D u i z) *
            (spinComponent D j z - meanComponent D u j z))
      ring
    _ = (∫ z, ∑ i, ∑ j, f i j z ∂physicalLaw D) / (D.N : ℝ)^2 := by
      rw [integralCompletion (physicalLaw D) (f := fun z => ∑ i, ∑ j, f i j z)
        (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hf i j)]
    _ = _ := by
      congr 1
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hfInt i j),
        integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hgInt i j)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum _ (fun j _ => hfInt i j),
        integral_finsetSum _ (fun j _ => hgInt i j)]
      exact Finset.sum_congr rfl fun j _ => integratedResidualComponents D hN ht hpu hqu i j

def expectedFutureCovariance (q u : Level) (z : Sample D) (i j : Fin D.N) : ℝ :=
  vectorMeasureExpectedFutureCovarianceMatrix D.profile.val D.β (oldTime D) D.s q
    (oldTimeBound D) u z.1 i j

theorem futureCovariance_condExp (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {q u : Level}
    (hqu : q ≤ u) (i j : Fin D.N) :
    (physicalLaw D)[fun z => spinCovariance D u z.1 i j | brownianPast D q] =ᵐ[physicalLaw D]
      fun z => expectedFutureCovariance D q u z i j := by
  have h := vectorPhysicalExpectedFutureCovariance_condExp D.profile.val D.β
    (oldTime D) D.s q u (oldTimeBound D) hqu i j
  refine (condExp_congr_ae (μ := physicalLaw D) (m := brownianPast D q) ?_).trans h
  filter_upwards [covariance_ae_eq_native D hN ht u,
    vectorPhysicalSpinCovariance_eq_base (n := D.N) D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D) u] with z hz hphys
  rw [hz, hphys]

theorem freeMeasure_restrict_above (q : Level) :
    (freeMeasure D).restrict (Ioi q) = (D.profile.val : Measure Level).restrict (Ioi q) := by
  classical
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  rw [← root_add_parisiFreeMeasure D.profile.val D.s hs D.profile.property,
    Measure.restrict_add, Measure.restrict_smul]
  have h : zeroOverlap ∉ Ioi q := fun h => not_lt_of_ge q.property.1 h
  rw [restrict_dirac' measurableSet_Ioi, ite_eq_right h, smul_zero, zero_add]
  rfl

theorem freeMeasure_tailMass (q : Level) : (freeMeasure D).real (Ioi q) = 1 - cdf D q := by
  have h := congrArg (fun ν : Measure Level => ν.real univ) (freeMeasure_restrict_above D q)
  simp only [Measure.real, Measure.restrict_apply_univ] at h
  rw [Measure.real, h, ← Measure.real]
  change (D.profile.val : Measure Level).real (Ioi q) = _
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ]
  rfl

theorem hessian_future_covariance (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    ∀ᵐ z ∂physicalLaw D, ∀ i j : Fin D.N,
      vectorMeasureHessianMatrix D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1 i j =
        Paper.parisiCDF D.profile.val q * spinCovariance D q z.1 i j +
          ∫ u in Ioi q, expectedFutureCovariance D q u z i j ∂freeMeasure D := by
  have h := vectorMeasureHessianMatrix_physical_future_covariance_integral (n := D.N)
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' (by unfold oldTime; linarith) q
  filter_upwards [h, covariance_ae_eq_native D hN ht q] with z hz hcz
  intro i j
  rw [hcz, hz i j, freeMeasure_restrict_above D q, ← integral_indicator measurableSet_Ioi]
  rfl

end
end SKSharp.Thermal
