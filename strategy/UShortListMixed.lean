module
public import UShortSquarePartition
public import UShortProductLipschitz
public import UShortActualMixedSquares

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper SKUpper
open scoped NNReal

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.Path

set_option maxHeartbeats 2500000

theorem list_pair_energy_read {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level} (hq : Measurable q) (ht : Measurable t) {W H : ℝ} (hW : 0 < W) :
    (∫ z,8*(∫ p, (rawPlanted D (t p) z)^2*rawInnovation D (q p) z+
        H^2*rawInnovation D (t p) z ∂χ) ∂physicalLaw D) =
      8*(W^2*weightedMixedMoment D χ q t W 2+
        H^2*weightedMixedMoment D χ t q W 0) := by
  let P : Measure (Sample D) := physicalLaw D
  let _ : IsProbabilityMeasure P :=
    vectorMeasureSpinPathLaw_probability (n:=D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  let F (p : T) (z : Sample D) := (rawPlanted D (t p) z)^2*rawInnovation D (q p) z
  let G (p : T) (z : Sample D) := rawInnovation D (t p) z
  have hFm : Measurable (Function.uncurry F) := by
    change Measurable (fun z : T×Sample D => (rawPlanted D (t z.1) z.2)^2*rawInnovation D (q z.1) z.2)
    simpa only [div_one,mul_comm] using
      raw_mixed_integrand D (T:=T) hq ht 1 2
  have hGm : Measurable (Function.uncurry G) := by
    change Measurable (fun z : T×Sample D => rawInnovation D (t z.1) z.2)
    simpa only [pow_zero,mul_one] using
      raw_mixed_integrand D (T:=T) ht hq 1 0
  have hFb p z : ‖F p z‖ ≤ 64 := by
    unfold F
    rw [norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (rawPlanted_bound D _ _) 2)
      (rawInnovation_bound D _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hGb p z : ‖G p z‖ ≤ 4 := rawInnovation_bound D _ _
  have hFi : Integrable (Function.uncurry F) (χ.prod P) :=
    Integrable.of_bound hFm.aestronglyMeasurable 64 (.of_forall fun z => hFb z.1 z.2)
  have hGi : Integrable (Function.uncurry G) (χ.prod P) :=
    Integrable.of_bound hGm.aestronglyMeasurable 4 (.of_forall fun z => hGb z.1 z.2)
  have hFS (z : Sample D) : Integrable (fun p => F p z) χ :=
    Integrable.of_bound (hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      64 (.of_forall fun p => hFb p z)
  have hGS (z : Sample D) : Integrable (fun p => G p z) χ :=
    Integrable.of_bound (hGm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      4 (.of_forall fun p => hGb p z)
  have hFG (z : Sample D) :
      (∫ p,F p z+H^2*G p z ∂χ) = (∫ p,F p z ∂χ)+H^2*(∫ p,G p z ∂χ) := by
    rw [integral_add (hFS z) ((hGS z).const_mul _),integral_const_mul]
  have hFRead :
      (∫ z,∫ p,F p z ∂χ ∂P) = W^2*weightedMixedMoment D χ q t W 2 := by
    rw [weightedMixedMoment_raw D χ hq ht,← integral_const_mul]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    change (∫ p,F p z ∂χ) = W^2*(∫ p,rawInnovation D (q p) z*(rawPlanted D (t p) z/W)^2 ∂χ)
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun p => by unfold F; field_simp [hW.ne']
  have hGRead :
      (∫ z,∫ p,G p z ∂χ ∂P) = weightedMixedMoment D χ t q W 0 := by
    rw [weightedMixedMoment_raw D χ ht hq]
    simp only [pow_zero,mul_one,G]
    rfl
  change (∫ z,8*(∫ p,F p z+H^2*G p z ∂χ) ∂P) = _
  simp_rw [hFG]
  have hFi' : Integrable (fun z : Sample D => ∫ p,F p z ∂χ) P := hFi.integral_prod_right
  have hGi' : Integrable (fun z : Sample D => ∫ p,G p z ∂χ) P := hGi.integral_prod_right
  rw [integral_const_mul,integral_add hFi' (hGi'.const_mul _),integral_const_mul,hFRead,hGRead]

private theorem sharpClip_abs_le {H : ℝ} (hH : 0 ≤ H) (x : ℝ) : |SKUpper.clip H x| ≤ H := by
  rw [SKUpper.clip,abs_le]
  exact ⟨le_max_left _ _,max_le ((neg_nonpos.mpr hH).trans hH) (min_le_left _ _)⟩

private theorem sharpClip_eq {x : ℝ} (hx : |x| ≤ 4) : SKUpper.clip 4 x = x := by
  have h := abs_le.mp hx
  rw [SKUpper.clip,min_eq_right h.2,max_eq_right h.1]

theorem clipped_list_pair_variance {T : Type*} [MeasurableSpace T] (D : Trial) (hD : MomentTrial D)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level} (hq : Measurable q) (ht : Measurable t)
    (h₁ : χ.map q ≤ freeMeasure D) (h₂ : χ.map t ≤ freeMeasure D)
    {H W : ℝ} (hH : 0 ≤ H) (hW : 0 < W)
    {w : T → ℝ} (hw : Measurable w) (hWeight : ∀ z, |w z| ≤ 1) :
    variance (fun p => ∫ z,w z*SKUpper.clip H (rawPlanted D (q z) p)*rawPlanted D (t z) p ∂χ)
        (physicalLaw D) ≤
      8*(W^2*weightedMixedMoment D χ q t W 2+H^2*weightedMixedMoment D χ t q W 0) := by
  let m (j : Bool) := if j then t else q
  let B (j : Bool) : ℝ := if j then 4 else H
  let f (j : Bool) := SKUpper.clip (B j)
  have hm (j : Bool) : Measurable (m j) := by cases j <;> assumption
  have hM (j : Bool) : χ.map (m j) ≤ freeMeasure D := by cases j <;> assumption
  have hB (j : Bool) : 0 ≤ B j := by cases j <;> first | exact hH | norm_num [B]
  have hf (j : Bool) : LipschitzWith 1 (f j) := (LipschitzWith.id.const_min _).const_max _
  have hF (j : Bool) (x : ℝ) : |f j x| ≤ B j := sharpClip_abs_le (hB j) x
  have he (z : T) (p : Sample D) : markedProductTest D m w f (rawPlanted D) (z,p) =
      w z*SKUpper.clip H (rawPlanted D (q z) p)*rawPlanted D (t z) p := by
    simp only [markedProductTest,Fintype.prod_bool,m,f,B,Bool.false_eq_true,ite_false,ite_true,
      sharpClip_eq (rawPlanted_bound D _ _)]
    ring
  have hE (z : T) (p : Sample D) : markedProductEnergy D m f (fun _ => (1:ℝ))
      (rawPlanted D) (rawInnovation D) (z,p) ≤
      (rawPlanted D (t z) p)^2*rawInnovation D (q z) p+H^2*rawInnovation D (t z) p := by
    have hU : (SKUpper.clip H (rawPlanted D (q z) p))^2 ≤ H^2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg hH]
      exact sharpClip_abs_le hH _)
    have hFalse : (Finset.univ.erase false : Finset Bool) = {true} := by decide
    have hTrue : (Finset.univ.erase true : Finset Bool) = {false} := by decide
    simp only [markedProductEnergy,Fintype.sum_bool,m,f,B,Bool.false_eq_true,ite_false,ite_true,one_mul,
      hFalse,hTrue,Finset.prod_singleton,sharpClip_eq (rawPlanted_bound D _ _)]
    have hInn : 0 ≤ rawInnovation D (t z) p := (rawInnovation_eq D _ _).symm ▸ innovation_nonneg D _ _
    exact (add_le_add (mul_le_mul_of_nonneg_right hU hInn) (le_refl _)).trans_eq (add_comm _ _)
  have hV := physical_product_variance_lipschitz D hD.1 hD.2.2.1 χ m hm hM hw hWeight hf hF
  simp_rw [he] at hV
  rw [Fintype.card_bool,Nat.cast_ofNat,show 4*(2:ℝ)=8 by norm_num] at hV
  refine hV.trans ?_
  rw [← list_pair_energy_read D χ hq ht hW]
  let P := physicalLaw D
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability ..
  let E (z : T) (p : Sample D) := markedProductEnergy D m f (fun _ => (1:ℝ))
    (rawPlanted D) (rawInnovation D) (z,p)
  let G (z : T) (p : Sample D) :=
    (rawPlanted D (t z) p)^2*rawInnovation D (q z) p+H^2*rawInnovation D (t z) p
  have hEm : Measurable (Function.uncurry E) :=
    markedProductEnergy_joint D hm (fun j => (hf j).continuous.measurable)
      (fun _ => 1) (rawPlanted_joint D) (rawInnovation_joint D)
  have hEb (z : T) (p : Sample D) : ‖E z p‖ ≤ markedEnergyBound (fun _ => 1) B :=
    markedProductEnergy_bound D m (fun j x _ => hF j x) (fun _ => 1)
      (rawPlanted_bound D) (rawInnovation_bound D) (z,p)
  have hGM : Measurable (Function.uncurry G) := by
    have hq' := (rawInnovation_joint D).comp ((hq.comp measurable_fst).prodMk measurable_snd)
    have ht' := (rawInnovation_joint D).comp ((ht.comp measurable_fst).prodMk measurable_snd)
    have hY := (rawPlanted_joint D).comp ((ht.comp measurable_fst).prodMk measurable_snd)
    exact ((hY.pow_const 2).mul hq').add (ht'.const_mul _)
  have hGb (z : T) (p : Sample D) : ‖G z p‖ ≤ 64+H^2*4 := by
    change ‖(rawPlanted D (t z) p)^2*rawInnovation D (q z) p+H^2*rawInnovation D (t z) p‖ ≤ _
    have hz := mul_le_mul
      (pow_le_pow_left₀ (abs_nonneg _) (rawPlanted_bound D (t z) p) 2)
      (rawInnovation_bound D (q z) p) (abs_nonneg _) (by norm_num)
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |(rawPlanted D (t z) p)^2*rawInnovation D (q z) p|+
          |H^2*rawInnovation D (t z) p| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (sq_nonneg H)]
        exact add_le_add (hz.trans_eq (by norm_num))
          (mul_le_mul_of_nonneg_left (rawInnovation_bound D (t z) p) (sq_nonneg H))
  have hEInt : Integrable (Function.uncurry E) (χ.prod P) :=
    Integrable.of_bound hEm.aestronglyMeasurable _ (.of_forall fun z => hEb z.1 z.2)
  have hGInt : Integrable (Function.uncurry G) (χ.prod P) :=
    Integrable.of_bound hGM.aestronglyMeasurable _ (.of_forall fun z => hGb z.1 z.2)
  change (∫ p,8*(∫ z,E z p ∂χ) ∂P) ≤ ∫ p,8*(∫ z,G z p ∂χ) ∂P
  apply integral_mono (hEInt.integral_prod_right.const_mul _) (hGInt.integral_prod_right.const_mul _)
  intro p
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hEi : Integrable (fun z => E z p) χ := Integrable.of_bound
    (hEm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    _ (.of_forall fun z => hEb z p)
  have hGi : Integrable (fun z => G z p) χ := Integrable.of_bound
    (hGM.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    _ (.of_forall fun z => hGb z p)
  exact integral_mono hEi hGi (fun z => hE z p)

theorem clipped_list_pair_partition_variance {T I : Type*} [MeasurableSpace T] [Fintype I]
    (D : Trial) (hD : MomentTrial D) (χ : Measure T) [IsFiniteMeasure χ]
    (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)] (hDom : (∑ i,η i) ≤ χ)
    {q t : T → Level} (hq : Measurable q) (ht : Measurable t)
    (h₁ : χ.map q ≤ freeMeasure D) (h₂ : χ.map t ≤ freeMeasure D)
    {W H : ℝ} (hW : 0 < W) (hH : 0 ≤ H)
    (w : I → T → ℝ) (hw : ∀ i, Measurable (w i)) (hWgt : ∀ i p, |w i p| ≤ 1) :
    (∑ i,variance (fun p =>
      ∫ z,w i z*SKUpper.clip H (rawPlanted D (q z) p)*rawPlanted D (t z) p ∂(η i))
        (physicalLaw D)) ≤
      8*(W^2*weightedMixedMoment D χ q t W 2+H^2*weightedMixedMoment D χ t q W 0) := by
  have hSmall (i : I) : η i ≤ χ := (Measure.le_sum η i).trans (Measure.sum_fintype η ▸ hDom)
  refine (Finset.sum_le_sum (fun i _ => clipped_list_pair_variance D hD (η i) hq ht
    ((Measure.map_mono (hSmall i) hq).trans h₁) ((Measure.map_mono (hSmall i) ht).trans h₂)
    hH hW (hw i) (hWgt i))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have h2 := weighted_mixed_sum_le_of_dom D χ η hDom hq ht W 1
  have h0 := weighted_mixed_sum_le_of_dom D χ η hDom ht hq W 0
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg W))
    (mul_le_mul_of_nonneg_left h0 (sq_nonneg H))) (by norm_num)

end
end SKSharp.UpperFlank
