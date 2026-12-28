module
public import UShortListMixed

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

theorem unary_partition_seed {T I : Type*} [MeasurableSpace T] [Fintype I] (D : Trial)
    (hD : MomentTrial D) {v : ℝ} (hv : 0 < v) (χ : Measure T) [IsFiniteMeasure χ]
    (hMass : χ.real univ ≤ 2*v)
    (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)] (hDom : (∑ i,η i) ≤ χ)
    {q : T → Level} (hq : Measurable q) (hν : χ.map q ≤ freeMeasure D)
    (hCarrier : ∀ᵐ x ∂χ, v ≤ cdf D (q x))
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0)
    {w : I → T → ℝ} (hw : ∀ i, Measurable (w i)) (hW : ∀ i x, |w i x| ≤ 1) :
    (∑ i,variance (fun z => ∫ x,w i x*φ (rawPlanted D (q x) z) ∂(η i)) (physicalLaw D)) ≤
      64/clockMass D.N D.β D.ρ := by
  have h := unary_partition_variance D hD hv χ η hDom hq hν hCarrier hφ hφ₀ hw hW
  have hM := Energy.clockMass_pos D hD.2.2.1
  refine h.trans ((mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq ?_)
  field_simp
  ring

theorem mixed_partition_seed {T I : Type*} [MeasurableSpace T] [Fintype I] (D : Trial)
    (hD : MomentTrial D) {v : ℝ} (hv : 0 < v) (χ : Measure T) [IsFiniteMeasure χ]
    (hMass : χ.real univ ≤ 2*v)
    (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)] (hDom : (∑ i,η i) ≤ χ)
    {q t : T → Level} (hq : Measurable q) (ht : Measurable t)
    (h₁ : χ.map q ≤ freeMeasure D) (h₂ : χ.map t ≤ freeMeasure D)
    (hCar : ∀ᵐ z ∂χ, t z ∈ pinCarrier D v)
    {W H A L : ℝ} (hW : 0 < W) (hH : 0 ≤ H) (hHW : H ≤ W) (hA : 1 ≤ A)
    (hMixed : weightedMixedMoment D χ q t W 2 ≤ L*A^(1/200:ℝ)/clockMass D.N D.β D.ρ)
    (w : I → T → ℝ) (hw : ∀ i, Measurable (w i)) (hWgt : ∀ i p, |w i p| ≤ 1) :
    (∑ i,variance (fun p =>
      ∫ z,w i z*SKUpper.clip H (rawPlanted D (q z) p)*rawPlanted D (t z) p ∂(η i))
        (physicalLaw D)) ≤
      (8*(L+8))*(W*A^(1/400:ℝ))^2/clockMass D.N D.β D.ρ := by
  let M := clockMass D.N D.β D.ρ
  have hM : 0 < M := Energy.clockMass_pos D hD.2.2.1
  have hAt : weightedMixedMoment D χ t q W 0 ≤ 8/M := by
    refine (pair_innovation_mass D hD χ ht hq hv hCar (W:=W)).trans ?_
    change (4/(M*v))*χ.real univ ≤ 8/M
    exact (mul_le_mul_of_nonneg_left hMass (by positivity)).trans_eq (by
      field_simp [hM.ne',hv.ne']
      norm_num)
  have hH' : H^2*(8/M) ≤ W^2*A^(1/200:ℝ)*(8/M) :=
    mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ hH hHW 2).trans
      (le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_rpow hA (by norm_num)))) (by positivity)
  have hV := clipped_list_pair_partition_variance D hD χ η hDom hq ht h₁ h₂ hW hH w hw hWgt
  refine hV.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hMixed (sq_nonneg W)) (mul_le_mul_of_nonneg_left hAt (sq_nonneg H)))
    (by norm_num)).trans ?_)
  change 8*(W^2*(L*A^(1/200:ℝ)/M)+H^2*(8/M)) ≤ _
  calc
    _ ≤ 8*(W^2*(L*A^(1/200:ℝ)/M)+W^2*A^(1/200:ℝ)*(8/M)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hH') (by norm_num)
    _ = 8*(L+8)*W^2*A^(1/200:ℝ)/M := by ring
    _ = _ := by
      have he : (A^(1/400:ℝ))^2 = A^(1/200:ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hA)]
        norm_num
      rw [mul_pow,he]
      ring

end
end SKSharp.UpperFlank
