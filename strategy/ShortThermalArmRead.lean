module
public import ShortThermalCovarianceDiff
public import ShortThermalReadTransport

@[expose] public section

open MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup

namespace SKSharp.Thermal
noncomputable section

variable (D : Trial)

private instance : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

theorem componentMean_condExp (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {q u : Level}
    (hqu : q ≤ u) (i : Fin D.N) :
    (physicalLaw D)[meanComponent D u i | brownianPast D q] =ᵐ[physicalLaw D] meanComponent D q i := by
  let P := physicalLaw D
  let m := brownianPast D q
  let k := brownianPast D u
  let y := spinComponent D i
  have hm : m ≤ k := MeasurableSpace.comap_mono ((vectorBrownianFiltration D.N).mono
    (Real.toNNReal_mono hqu))
  have hk : k ≤ Prod.instMeasurableSpace := vectorSpinPast_le _ _
  obtain ⟨hobs,hspin⟩ := native.spin.1 D hN ht
  have hu := (hspin u i i).1
  have hq := (hspin q i i).1
  rw [hobs u] at hu
  rw [hobs q] at hq
  change P[y | k] =ᵐ[P] meanComponent D u i at hu
  change P[y | m] =ᵐ[P] meanComponent D q i at hq
  exact (condExp_congr_ae (μ := P) (m := m) hu.symm).trans
    ((condExp_condExp_of_le (μ := P) (f := y) hm hk).trans hq)

def armCovariance (q : Level) (fresh : Option Level) (z : Sample D) (i j : Fin D.N) : ℝ :=
  spinCovariance D q z.1 i j -
    match fresh with
    | none => 0
    | some u => expectedFutureCovariance D q u z i j

theorem freshMeanProduct_condExp (hN : 2 ≤ D.N) (ht : 0 < D.ρ) {q u : Level}
    (hqu : q ≤ u) (i j : Fin D.N) :
    (physicalLaw D)[meanComponent D u i * meanComponent D u j | brownianPast D q] =ᵐ[physicalLaw D]
      fun z => (meanComponent D q i z * meanComponent D q j z) + armCovariance D q (some u) z i j := by
  let P := physicalLaw D
  let m := brownianPast D q
  let x := meanComponent D q
  let d := spinMeanIncrement D q u
  let M := meanComponent D u
  let K := d i*d j
  let L := x i*d j
  let R := x j*d i
  let W := x i*x j
  have hm : m ≤ Prod.instMeasurableSpace := vectorSpinPast_le _ _
  have hMb (r : Fin D.N) : ∀ z, ‖M r z‖ ≤ 1 := meanComponent_abs_le D u r
  have hxb (r : Fin D.N) : ∀ z, ‖x r z‖ ≤ 1 := meanComponent_abs_le D q r
  have hDb (r : Fin D.N) : ∀ z, ‖d r z‖ ≤ 2 := spinDifference_abs_le_two (hMb r) (hxb r)
  have hxi (r : Fin D.N) : Integrable (x r) P :=
    Integrable.of_bound (meanComponent_measurable D q r).aestronglyMeasurable 1 (.of_forall <| hxb r)
  have hMi (r : Fin D.N) : Integrable (M r) P :=
    Integrable.of_bound (meanComponent_measurable D u r).aestronglyMeasurable 1 (.of_forall <| hMb r)
  have hDi (r : Fin D.N) : Integrable (d r) P := (hMi r).sub (hxi r)
  have hxM (r : Fin D.N) : StronglyMeasurable[m] (x r) :=
    (meanComponent_adapted D q r).stronglyMeasurable
  have hLi : Integrable L P :=
    (hDi j).bdd_mul (hxi i).aestronglyMeasurable (.of_forall (hxb i))
  have hRi : Integrable R P :=
    (hDi i).bdd_mul (hxi j).aestronglyMeasurable (.of_forall (hxb j))
  have hKi : Integrable K P :=
    (hDi i).mul_bdd (hDi j).aestronglyMeasurable (.of_forall (hDb j))
  have hWi : Integrable W P :=
    (hxi i).mul_bdd (hxi j).aestronglyMeasurable (.of_forall (hxb j))
  have dZero (r : Fin D.N) : P[d r | m] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (hMi r) (hxi r) m, componentMean_condExp D hN ht hqu r] with z ha hb
    change P[d r | m] z = P[M r | m] z-P[x r | m] z at ha
    change P[M r | m] z = x r z at hb
    rw [ha, hb, condExp_of_stronglyMeasurable hm (hxM r) (hxi r), sub_self, Pi.zero_apply]
  have hL := condExp_stronglyMeasurable_mul_of_bound hm (hxM i) (hDi j) 1 (.of_forall (hxb i))
  have hR := condExp_stronglyMeasurable_mul_of_bound hm (hxM j) (hDi i) 1 (.of_forall (hxb j))
  have hW := condExp_of_stronglyMeasurable hm ((hxM i).mul (hxM j)) hWi
  have he : M i*M j = W+L+R+K := by
    funext z
    simp only [W,L,R,K,d,M,x,spinMeanIncrement,Pi.mul_apply,Pi.add_apply,Pi.sub_apply]
    ring
  change P[M i*M j | m] =ᵐ[P] _
  rw [he]
  filter_upwards [condExp_add ((hWi.add hLi).add hRi) hKi m, condExp_add (hWi.add hLi) hRi m,
    condExp_add hWi hLi m,hL,hR,dZero i,dZero j,covarianceDifference_condExp D hN ht hqu i j] with z
      h0 h1 h2 hLz hRz hdi hdj hKz
  change P[W+L+R+K | m] z = P[W+L+R | m] z+P[K | m] z at h0
  change P[W+L+R | m] z = P[W+L | m] z+P[R | m] z at h1
  change P[W+L | m] z = P[W | m] z+P[L | m] z at h2
  change P[L | m] z = x i z * P[d j | m] z at hLz
  change P[R | m] z = x j z * P[d i | m] z at hRz
  change P[d i | m] z = 0 at hdi
  change P[d j | m] z = 0 at hdj
  change P[K | m] z = armCovariance D q (some u) z i j at hKz
  rw [h0,h1,h2,hW,hLz,hRz,hdi,hdj,hKz,mul_zero,mul_zero,add_zero,add_zero]
  rfl

end
end SKSharp.Thermal
