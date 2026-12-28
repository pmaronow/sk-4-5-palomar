module
public import ShortThermalMatrix

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

private instance : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

def spinResidualComponent (q : Level) (i : Fin D.N) : Sample D → ℝ :=
  spinComponent D i - meanComponent D q i

def spinMeanIncrement (q u : Level) (i : Fin D.N) : Sample D → ℝ :=
  meanComponent D u i - meanComponent D q i

theorem spinResidual_condExp_zero (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) (i : Fin D.N) :
    (physicalLaw D)[spinResidualComponent D q i | brownianPast D q] =ᵐ[physicalLaw D] 0 := by
  let P := physicalLaw D
  let m := brownianPast D q
  let y := spinComponent D i
  let x := meanComponent D q i
  have hm : m ≤ Prod.instMeasurableSpace := vectorSpinPast_le _ _
  have hy : Integrable y P := Integrable.of_bound (spinComponent_measurable D i).aestronglyMeasurable 1
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (spinComponent_abs_le D i z))
  have hx : Integrable x P := Integrable.of_bound (meanComponent_measurable D q i).aestronglyMeasurable 1
    (.of_forall fun z => (Real.norm_eq_abs _).trans_le (meanComponent_abs_le D q i z))
  obtain ⟨hobs,hspin⟩ := native.spin.1 D hN ht
  have he := (hspin q i i).1
  rw [hobs q] at he
  change P[y | m] =ᵐ[P] x at he
  change P[y-x | m] =ᵐ[P] 0
  filter_upwards [condExp_sub hy hx m, he] with z h h'
  change P[y-x | m] z = P[y|m] z-P[x|m] z at h
  rw [h, h', condExp_of_stronglyMeasurable hm (meanComponent_adapted D q i).stronglyMeasurable hx]
  simp [x]

theorem spinMeanIncrement_adapted {q u : Level} (hqu : q ≤ u) (i : Fin D.N) :
    Measurable[brownianPast D u] (spinMeanIncrement D q u i) :=
  (meanComponent_adapted D u i).sub ((meanComponent_adapted D q i).mono
    (MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).mono (Real.toNNReal_mono hqu))) le_rfl)

theorem covarianceDifference_condExp (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {q u : Level} (hqu : q ≤ u) (i j : Fin D.N) :
    (physicalLaw D)[spinMeanIncrement D q u i * spinMeanIncrement D q u j | brownianPast D q] =ᵐ[physicalLaw D]
      fun z => spinCovariance D q z.1 i j - expectedFutureCovariance D q u z i j := by
  let P := physicalLaw D
  let m := brownianPast D q
  let k := brownianPast D u
  let Ri := spinResidualComponent D u i
  let Rj := spinResidualComponent D u j
  let Di := spinMeanIncrement D q u i
  let Dj := spinMeanIncrement D q u j
  let A := Ri * Rj
  let B := Dj * Ri
  let C := Di * Rj
  let G := Di * Dj
  let Z := spinResidualComponent D q i * spinResidualComponent D q j
  have hm : m ≤ k := MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).mono
    (Real.toNNReal_mono hqu))
  have hk : k ≤ Prod.instMeasurableSpace := vectorSpinPast_le _ _
  have hR (r : Fin D.N) : Measurable[Prod.instMeasurableSpace] (spinResidualComponent D u r) :=
    (spinComponent_measurable D r).sub (meanComponent_measurable D u r)
  have hDb (r : Fin D.N) (z : Sample D) : ‖spinMeanIncrement D q u r z‖ ≤ 2 := by
    change ‖meanComponent D u r z - meanComponent D q r z‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (meanComponent_abs_le D u r z)
      (meanComponent_abs_le D q r z)).trans (by norm_num))
  have hRb (r : Fin D.N) (z : Sample D) : ‖spinResidualComponent D u r z‖ ≤ 2 := by
    change ‖spinComponent D r z-meanComponent D u r z‖ ≤ 2
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add (spinComponent_abs_le D r z)
      (meanComponent_abs_le D u r z)).trans (by norm_num))
  have hAda (r : Fin D.N) := spinMeanIncrement_adapted D hqu r
  have hD (r : Fin D.N) : Measurable[Prod.instMeasurableSpace] (spinMeanIncrement D q u r) :=
    (hAda r).mono hk le_rfl
  have hInt {f g : Sample D → ℝ} (hf : Measurable[Prod.instMeasurableSpace] f)
      (hg : Measurable[Prod.instMeasurableSpace] g) (hfb : ∀ z, ‖f z‖ ≤ 2)
      (hgb : ∀ z, ‖g z‖ ≤ 2) : Integrable (f*g) P :=
    Integrable.of_bound (hf.mul hg).aestronglyMeasurable 4 <|
      .of_forall fun z => by
        rw [Pi.mul_apply, norm_mul]
        exact (mul_le_mul (hfb z) (hgb z) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hAi : Integrable A P := hInt (hR i) (hR j) (hRb i) (hRb j)
  have hBi : Integrable B P := hInt (hD j) (hR i) (hDb j) (hRb i)
  have hCi : Integrable C P := hInt (hD i) (hR j) (hDb i) (hRb j)
  have hGi : Integrable G P := hInt (hD i) (hD j) (hDb i) (hDb j)
  have hRint (r : Fin D.N) : Integrable (spinResidualComponent D u r) P :=
    Integrable.of_bound (hR r).aestronglyMeasurable 2 (.of_forall (hRb r))
  have hB := condExp_stronglyMeasurable_mul_of_bound hk (hAda j).stronglyMeasurable
    (hRint i) 2 (.of_forall (hDb j))
  have hC := condExp_stronglyMeasurable_mul_of_bound hk (hAda i).stronglyMeasurable
    (hRint j) 2 (.of_forall (hDb i))
  have hG := condExp_of_stronglyMeasurable hk ((hAda i).mul (hAda j)).stronglyMeasurable hGi
  have he : Z = A+B+C+G := by
    funext z
    simp only [Z,A,B,C,G,Ri,Rj,Di,Dj,spinResidualComponent,spinMeanIncrement,
      Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    ring
  have hZatU : P[Z | k] =ᵐ[P] fun z => spinCovariance D u z.1 i j + G z := by
    rw [he]
    filter_upwards [condExp_add ((hAi.add hBi).add hCi) hGi k,
      condExp_add (hAi.add hBi) hCi k, condExp_add hAi hBi k,
      hB, hC, spinResidual_condExp_zero D hN ht u i, spinResidual_condExp_zero D hN ht u j,
      spinResidualProduct_condExp D hN ht u i j] with z h0 h1 h2 hBz hCz hRi hRj hAz
    change P[A+B+C+G | k] z = P[A+B+C | k] z+P[G|k] z at h0
    change P[A+B+C | k] z = P[A+B | k] z+P[C|k] z at h1
    change P[A+B | k] z = P[A | k] z+P[B|k] z at h2
    change P[B|k] z = Dj z*P[Ri|k] z at hBz
    change P[C|k] z = Di z*P[Rj|k] z at hCz
    change P[Ri|k] z = 0 at hRi
    change P[Rj|k] z = 0 at hRj
    change P[A|k] z = _ at hAz
    rw [h0,h1,h2,hG,hAz,hBz,hCz,hRi,hRj]
    simp [G, Di, Dj]
  let K := fun z : Sample D => spinCovariance D u z.1 i j
  have hKi : Integrable K P := (integrable_condExp (μ := P) (m := k) (f := A)).congr
    (spinResidualProduct_condExp D hN ht u i j)
  have hP := condExp_congr_ae (μ := P) (m := m) hZatU
  have hTower := condExp_condExp_of_le (μ := P) (f := Z) hm hk
  have hAdd := condExp_add hKi hGi m
  filter_upwards [hP, hTower, hAdd, futureCovariance_condExp D hN ht hqu i j,
    spinResidualProduct_condExp D hN ht q i j] with z hp htw hadd hu hq
  change P[(P[Z|k]) | m] z = P[K+G|m] z at hp
  change P[(P[Z|k]) | m] z = P[Z|m] z at htw
  change P[K+G|m] z = P[K|m] z+P[G|m] z at hadd
  change P[K|m] z = _ at hu
  change P[Z|m] z = _ at hq
  rw [htw, hq, hadd, hu] at hp
  exact eq_sub_of_add_eq' hp.symm

end
end SKSharp.Thermal
