module
public import UShortVarianceSums
public import UShortNormalizedSlots

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 1600000 in
theorem partition_variance_weighted_sum_le {T Ω I J : Type*} [MeasurableSpace T]
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsFiniteMeasure P]
    (χ : Measure T) (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)]
    (hη : (∑ i,η i) ≤ χ) (s : Finset J)
    (F : J → T → Ω → ℝ) (hF : ∀ j ∈ s, Measurable (Function.uncurry (F j)))
    {U : J → ℝ} (hU : ∀ j ∈ s, ∀ z p, |F j z p| ≤ U j)
    (a : J → T → ℝ) (ha : ∀ j ∈ s, Measurable (a j))
    {B C : J → ℝ} (hB : ∀ j ∈ s, 0 < B j)
    (hA : ∀ j ∈ s, ∀ᵐ z ∂χ, |a j z| ≤ B j)
    (w : I → T → ℝ) (hw : ∀ i, Measurable (w i)) (hW : ∀ i z, |w i z| ≤ 1)
    (hEstimate : ∀ j∈s, ∀ c : I → T → ℝ, (∀ i, Measurable (c i)) → (∀ i z, |c i z| ≤ 1) →
      (∑ i,variance (fun p => ∫ z,c i z*F j z p ∂(η i)) P) ≤ C j) :
    (∑ i,variance (fun p => ∫ z,w i z*(∑ j ∈ s,a j z*F j z p) ∂(η i)) P) ≤
      (s.card:ℝ)*(∑ j ∈ s,(B j)^2*C j) := by
  let c (j : J) (z : T) := SKUpper.clip (B j) (a j z)
  let G (j : J) (z : T) (p : Ω) := c j z*F j z p
  have hCm (j : J) (hj : j∈s) : Measurable (c j) :=
    ((LipschitzWith.id.const_min (B j)).const_max (-B j)).continuous.measurable.comp (ha j hj)
  have hcB (j : J) (hj : j∈s) (z : T) : |c j z| ≤ B j := by
    change |SKUpper.clip (B j) (a j z)| ≤ B j
    rw [SKUpper.clip,abs_le]
    exact ⟨le_max_left _ _,max_le ((neg_nonpos.mpr (hB j hj).le).trans (hB j hj).le) (min_le_left _ _)⟩
  have hcEq (j : J) (hj : j∈s) : c j =ᵐ[χ] a j := by
    filter_upwards [hA j hj] with z hz
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp hz
    change max (-B j) (min (B j) (a j z)) = a j z
    rw [min_eq_right ha₂,max_eq_right ha₁]
  have hEq : ∀ᵐ z ∂χ, ∀ j∈s, c j z = a j z :=
    s.eventually_all.mpr hcEq
  have hη' (i : I) : η i ≤ χ := (Measure.le_sum η i).trans (Measure.sum_fintype η ▸ hη)
  have hReplace (i : I) : (fun p => ∫ z,w i z*(∑ j ∈ s,a j z*F j z p) ∂(η i)) =
      fun p => ∫ z,w i z*(∑ j ∈ s,G j z p) ∂(η i) := by
    funext p
    apply integral_congr_ae
    filter_upwards [hEq.filter_mono (ae_mono (hη' i))] with z hz
    congr 1
    exact Finset.sum_congr rfl fun j hj => congrArg (fun b : ℝ => b*F j z p) (hz j hj).symm
  have hGm (j : J) (hj : j∈s) : Measurable (Function.uncurry (G j)) :=
    ((hCm j hj).comp measurable_fst).mul (hF j hj)
  have hGB (j : J) (hj : j∈s) (z : T) (p : Ω) : |G j z p| ≤ B j*U j :=
    (abs_mul _ _).trans_le (mul_le_mul (hcB j hj z) (hU j hj z p) (abs_nonneg _) (hB j hj).le)
  have hTerm (j : J) (hj : j∈s) :
      (∑ i,variance (fun p => ∫ z,w i z*G j z p ∂(η i)) P) ≤ (B j)^2*C j := by
    let d (i : I) (z : T) := w i z*c j z/B j
    have hd (i : I) : Measurable (d i) := ((hw i).mul (hCm j hj)).div_const _
    have hdB (i : I) (z : T) : |d i z| ≤ 1 := by
      change |w i z*c j z/B j| ≤ 1
      rw [abs_div,abs_mul,abs_of_pos (hB j hj),div_le_one (hB j hj)]
      exact (mul_le_mul (hW i z) (hcB j hj z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdRead (i : I) (p : Ω) : (∫ z,w i z*G j z p ∂(η i)) =
        B j*(∫ z,d i z*F j z p ∂(η i)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun z => by unfold G d; field_simp [(hB j hj).ne']
    simp_rw [hdRead,variance_const_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hEstimate j hj d hd hdB) (sq_nonneg _)
  simp_rw [hReplace]
  exact (partition_variance_finset_sum_le P η s G hGm hGB w hw hW).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hTerm) (Nat.cast_nonneg _))

end
end SKSharp.UpperFlank
