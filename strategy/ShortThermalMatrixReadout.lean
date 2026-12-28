module
public import ShortThermalSameLevelPhysical

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper

namespace SKSharp.Thermal
noncomputable section

def armLongitudinalRead (D : Trial) (q : Level) (U : Option Level) (z : Sample D) : ℝ :=
  (1/(D.N:ℝ))^2 * ∑ i, ∑ j, meanComponent D q i z * meanComponent D q j z * armCovariance D q U z i j

def armTraceRead (D : Trial) (q : Level) (U V : Option Level) (z : Sample D) : ℝ :=
  (1/(D.N:ℝ))^2 * entryProductSum (Matrix.of (armCovariance D q U z)) (Matrix.of (armCovariance D q V z))

theorem armTraceRead_eq_trace (D : Trial) (q : Level) (U V : Option Level) (z : Sample D) :
    armTraceRead D q U V z =
      Matrix.trace (Matrix.of (armCovariance D q U z) * Matrix.of (armCovariance D q V z))/(D.N:ℝ)^2 := by
  have hsym : (Matrix.of (armCovariance D q V z)).IsSymm := by
    ext i j
    exact armCovariance_symm_entry D q V z j i
  unfold armTraceRead
  rw [entryProductSum_eq_trace _ _ hsym]
  ring

def ifSelected (a b k : Fin 5) (x : ℝ) : ℝ := if k=a ∨ k=b then x else 0

theorem starPhysicalResponse_fields (D : Trial) (q : Level) (U : Fin 5 → Option Level) (a b : Fin 5)
    (z : Sample D) :
    starPhysicalResponse D q U a b z =
      ifSelected a b 0 (armLongitudinalRead D q (U 0) z) -
      ifSelected a b 3 (armLongitudinalRead D q (U 3) z) +
      ifSelected a b 2 (ifSelected a b 0 (armTraceRead D q (U 0) (U 2) z) -
        ifSelected a b 3 (armTraceRead D q (U 3) (U 2) z)) := by
  unfold starPhysicalResponse forkMatrixResponse chosenEntry armLongitudinalRead armTraceRead
    entryProductSum ifSelected
  have swap (k : Fin 5) :
      (∑ i, ∑ j, armCovariance D q (U 2) z i j * armCovariance D q (U k) z i j) =
        ∑ i, ∑ j, armCovariance D q (U k) z i j * armCovariance D q (U 2) z i j :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  by_cases h₀ : (0:Fin 5)=a ∨ (0:Fin 5)=b <;> by_cases h₂ : (2:Fin 5)=a ∨ (2:Fin 5)=b <;>
    by_cases h₃ : (3:Fin 5)=a ∨ (3:Fin 5)=b
  all_goals simp only [h₀,h₂,h₃,ite_true,ite_false,add_zero,sub_zero,zero_sub,mul_zero,
    Matrix.of_apply,add_mul,mul_sub,mul_neg,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
    Finset.sum_const_zero]
  all_goals (try rw [swap 0]); (try rw [swap 3]); ring

private theorem spinCovariance_entry_integrable (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (u : Level) (i j : Fin D.N) :
    Integrable (fun z : Sample D => spinCovariance D u z.1 i j) (physicalLaw D) := by
  have hi := integrable_vectorMeasureSpinCovariance_entry D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) u i j
  let H := measurePreserving_vectorMeasureSpinPathLaw_fst (n := D.N) D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D)
  exact (H.integrable_comp_of_integrable hi).congr
    ((covariance_ae_eq_native D hN ht u).mono fun _ h => congrFun (congrFun h.symm i) j)

theorem futureCovariance_weighted (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {q u : Level} (hqu : q ≤ u) (i j : Fin D.N) :
    (∫ z, (meanComponent D q i z * meanComponent D q j z)*expectedFutureCovariance D q u z i j ∂physicalLaw D) =
      ∫ z, (meanComponent D q i z * meanComponent D q j z)*spinCovariance D u z.1 i j ∂physicalLaw D := by
  let P := physicalLaw D
  let m := brownianPast D q
  let W := meanComponent D q i * meanComponent D q j
  let X := fun z : Sample D => spinCovariance D u z.1 i j
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)
  have hm : m ≤ Prod.instMeasurableSpace := vectorSpinPast_le _ _
  have hW : StronglyMeasurable[m] W := ((meanComponent_adapted D q i).mul (meanComponent_adapted D q j)).stronglyMeasurable
  have hWb (z) : ‖W z‖ ≤ 1 := spinProduct_abs_le_one (meanComponent_abs_le D q i) (meanComponent_abs_le D q j) z
  have hX : Integrable X P := spinCovariance_entry_integrable D hN ht u i j
  have hp := condExp_stronglyMeasurable_mul_of_bound hm hW hX 1 (.of_forall hWb)
  change (∫ z, W z*expectedFutureCovariance D q u z i j ∂P) = ∫ z, (W*X) z ∂P
  rw [← integral_condExp hm (μ := P) (f := W*X)]
  apply integral_congr_ae
  filter_upwards [hp,futureCovariance_condExp D hN ht hqu i j] with z hz hXz
  change P[W*X | m] z = W z*P[X | m] z at hz
  change P[X | m] z = expectedFutureCovariance D q u z i j at hXz
  rw [hz,hXz]

theorem armLongitudinalRead_old (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level) :
    (∫ z, armLongitudinalRead D q none z ∂physicalLaw D) = longitudinal D q := by
  have h := residualCovariance_eq_nativeMatrix D hN ht (le_rfl (a := q)) (le_rfl (a := q))
  rw [show residualCovariance D q q q = longitudinal D q by
    rw [← longitudinal_eq_native D q]
    unfold residualCovariance residualVariance
    simp only [sq]] at h
  unfold armLongitudinalRead armCovariance
  simp only [sub_zero,integral_const_mul]
  rw [h]
  ring

set_option maxHeartbeats 800000 in
theorem armLongitudinalRead_fresh (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    {q u : Level} (hqu : q ≤ u) :
    (∫ z, armLongitudinalRead D q (some u) z ∂physicalLaw D) =
      longitudinal D q - residualVariance D q u := by
  let P := physicalLaw D
  let W (i j) := meanComponent D q i * meanComponent D q j
  let X (r : Level) (i j) := fun z : Sample D => W i j z * spinCovariance D r z.1 i j
  let Y (i j) := fun z : Sample D => W i j z * expectedFutureCovariance D q u z i j
  have hm (i j) : Measurable (W i j) := (meanComponent_measurable D q i).mul (meanComponent_measurable D q j)
  have hb (i j) (z) : ‖W i j z‖ ≤ 1 :=
    spinProduct_abs_le_one (meanComponent_abs_le D q i) (meanComponent_abs_le D q j) z
  have hX (r i j) : Integrable (X r i j) P :=
    (spinCovariance_entry_integrable D hN ht r i j).bdd_mul (hm i j).aestronglyMeasurable (.of_forall (hb i j))
  have hY (i j) : Integrable (Y i j) P :=
    (integrable_condExp.congr (futureCovariance_condExp D hN ht hqu i j)).bdd_mul
      (hm i j).aestronglyMeasurable (.of_forall (hb i j))
  have hSum : (∫ z, ∑ i, ∑ j, Y i j z ∂P) = ∫ z, ∑ i, ∑ j, X u i j z ∂P := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hY i j),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hX u i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hY i j),integral_finsetSum _ (fun j _ => hX u i j)]
    exact Finset.sum_congr rfl fun j _ => futureCovariance_weighted D hN ht hqu i j
  have hOld := armLongitudinalRead_old D hN ht q
  have hFuture := residualCovariance_eq_nativeMatrix D hN ht hqu hqu
  have hSame : residualVariance D q u = residualCovariance D q q u := by
    unfold residualVariance residualCovariance
    simp only [sq]
  have hArm (z : Sample D) : armLongitudinalRead D q (some u) z =
      armLongitudinalRead D q none z - (1/(D.N:ℝ))^2*(∑ i, ∑ j, Y i j z) := by
    simp only [armLongitudinalRead,armCovariance,sub_zero,mul_sub, Finset.sum_sub_distrib, Y,W,Pi.mul_apply]
  simp_rw [hArm]
  have hOi : Integrable (armLongitudinalRead D q none) P := by
    change Integrable (fun z => (1/(D.N:ℝ))^2*(∑ i, ∑ j, W i j z *
      (spinCovariance D q z.1 i j-0))) P
    simp only [sub_zero]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hX q i j).const_mul _
  have hYi : Integrable (fun z => (1/(D.N:ℝ))^2*(∑ i, ∑ j, Y i j z)) P :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hY i j).const_mul _
  rw [integral_sub hOi hYi,hOld,integral_const_mul,hSum,hSame,hFuture]
  simp only [X,W,P,Pi.mul_apply]
  ring

end
end SKSharp.Thermal
