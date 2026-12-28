module
public import ShortThermalArmKernel
public import ShortThermalForkProduct

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper

namespace SKSharp.Thermal
noncomputable section

variable {n : ℕ}

def forkOverlapTest (a b : Fin 5) (g : ℝ) (z : Fin 5 → Configuration n × Configuration n) : ℝ :=
  (overlap n (z a).2 (z b).2-g) *
    (overlap n (z 0).1 (z 2).1-overlap n (z 3).1 (z 2).1)

def chosenEntry (a b k : Fin 5) (R : Fin 5 → Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ℝ :=
  if k=a ∨ k=b then R k i j else 0

def forkMatrixResponse (a b : Fin 5) (x : Fin n → ℝ) (R : Fin 5 → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (1/(n:ℝ))^2 * ∑ i, ∑ j,
    (x i*x j+chosenEntry a b 2 R i j)*(chosenEntry a b 0 R i j-chosenEntry a b 3 R i j)

theorem spinCovariance_symm_entry (D : Trial) (q : Level)
    (z : VectorDisorderBrownianSample D.N) (i j : Fin D.N) :
    spinCovariance D q z i j = spinCovariance D q z j i := by
  unfold spinCovariance
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun σ _ =>
    congrArg (· * restartSpinWeight D q z σ) (mul_comm _ _)) (mul_comm _ _)

theorem expectedFutureCovariance_symm_entry (D : Trial) (q u : Level) (z : Sample D) (i j : Fin D.N) :
    expectedFutureCovariance D q u z i j = expectedFutureCovariance D q u z j i := by
  unfold expectedFutureCovariance vectorMeasureExpectedFutureCovarianceMatrix
  rw [add_comm (EuclideanSpace.single i (1:ℝ))]
  ring

theorem armCovariance_symm_entry (D : Trial) (q : Level) (U : Option Level) (z : Sample D) (i j : Fin D.N) :
    armCovariance D q U z i j = armCovariance D q U z j i := by
  unfold armCovariance
  apply congrArg₂ (· - ·)
  · exact spinCovariance_symm_entry D q z.1 i j
  · cases U with
    | none => rfl
    | some u => exact expectedFutureCovariance_symm_entry D q u z i j

theorem forkProduct_overlapResponse (hn : 0 < n)
    (P : Fin 5 → Measure (Configuration n × Configuration n)) [∀ k, IsProbabilityMeasure (P k)]
    (a b : Fin 5) (hab : a ≠ b) (g : ℝ) (m : Fin n → ℝ) (R : Fin 5 → Matrix (Fin n) (Fin n) ℝ)
    (he : ∀ k i, (∫ w, Paper.spinSign (w.2 i) ∂P k) = m i)
    (hs : ∀ k i, (∫ w, Paper.spinSign (w.1 i) ∂P k) = m i)
    (hR : ∀ k i j, (∫ w, Paper.spinSign (w.2 i)*Paper.spinSign (w.1 j) ∂P k) = m i*m j+R k i j) :
    (∫ z, forkOverlapTest a b g z ∂Measure.pi P) = forkMatrixResponse a b m R := by
  let Q := Measure.pi P
  let C := fun i (z : Fin 5 → Configuration n × Configuration n) =>
    Paper.spinSign ((z a).2 i)*Paper.spinSign ((z b).2 i)-g
  let W := fun j (z : Fin 5 → Configuration n × Configuration n) =>
    (Paper.spinSign ((z 0).1 j)-Paper.spinSign ((z 3).1 j))*Paper.spinSign ((z 2).1 j)
  have proofSum (z : Fin 5 → Configuration n × Configuration n) :
      forkOverlapTest a b g z = (1/(n:ℝ))^2 * ∑ i, ∑ j, C i z*W j z := by
    unfold forkOverlapTest overlap
    rw [← Finset.sum_mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    simp only [C,W,sub_mul,Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  simp_rw [proofSum, integral_const_mul]
  unfold forkMatrixResponse
  apply congrArg ((1/(n:ℝ))^2 * ·)
  rw [integral_finsetSum _ (fun i _ => (Integrable.of_finite : Integrable _ Q))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => (Integrable.of_finite : Integrable _ Q))]
  apply Finset.sum_congr rfl
  intro j _
  exact forkProduct_coordinateResponse P (fun σ => Paper.spinSign (σ i)) (fun σ => Paper.spinSign (σ j))
    a b hab (m i) (m j) g (fun k => R k i j) (fun k => he k i) (fun k => hs k j) (fun k => hR k i j)

theorem forkNative_overlapResponse_ae (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (q : Level)
    (U : Fin 5 → Option Level) (hU : ∀ k, ∀ u ∈ U k, q ≤ u) (a b : Fin 5) (hab : a ≠ b) :
    ∀ᵐ z ∂trialNativeLaw D ht,
      (∫ σ, forkOverlapTest a b (expectedSelfOverlap D q) σ ∂
        Measure.pi (fun k => nativeArm D ht q (U k) (trialState D ht q z))) =
      forkMatrixResponse a b (fun i => meanComponent D q i (standardSKMarkedCompression z))
        (fun k => Matrix.of (armCovariance D q (U k) (standardSKMarkedCompression z))) := by
  have hM := ae_all_iff.2 fun k : Fin 5 => ae_all_iff.2 fun i : Fin D.N =>
    nativeArm_coordinate_marginals D ht q (U k) (hU k) i
  have hR := ae_all_iff.2 fun k : Fin 5 => ae_all_iff.2 fun i : Fin D.N => ae_all_iff.2 fun j : Fin D.N =>
    nativeArm_product D ht hN q (U k) (hU k) i j
  filter_upwards [hM,hR] with z hm hr
  let P := fun k => nativeArm D ht q (U k) (trialState D ht q z)
  let _ : ∀ k : Fin 5, IsProbabilityMeasure (P k) := fun k =>
    let _ := nativeArm_markov D ht q (U k)
    inferInstanceAs (IsProbabilityMeasure ((nativeArm D ht q (U k)) (trialState D ht q z)))
  exact forkProduct_overlapResponse D.positiveSize P a b hab (expectedSelfOverlap D q)
    (fun i => meanComponent D q i (standardSKMarkedCompression z))
    (fun k => Matrix.of (armCovariance D q (U k) (standardSKMarkedCompression z)))
    (fun k i => (hm k i).2) (fun k i => (hm k i).1) (fun k i j =>
      (integral_congr_ae (.of_forall fun _ => mul_comm _ _)).trans ((hr k j i).trans
        (congrArg₂ (· + ·) (mul_comm _ _) (armCovariance_symm_entry D q (U k) _ j i))))

end
end SKSharp.Thermal
