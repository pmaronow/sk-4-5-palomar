module
public import UPhysicalTrimMass
public import UCoarsePrice

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

def trimRejectCell (ν : Measure Level) (W m : ℝ) (i : ℕ) : Measure Level :=
  (cellLaw ν W i).restrict (trimmedCarrier ν W m)ᶜ

theorem trimmed_partition {ν : Measure Level} {W m R : ℝ} (hW : 0 < W)
    (hRange : ∀ᵐ q : Level ∂ν, (q:ℝ) ≤ R) :
    let N := cellIndex W R+1
    ν.restrict (trimmedCarrier ν W m)ᶜ = ∑ i : Fin N, trimRejectCell ν W m i.val := by
  let N := cellIndex W R+1
  let E (i : Fin N) := (Subtype.val : Level → ℝ) ⁻¹' Sides.bin W i.val
  let μ := ν.restrict (trimmedCarrier ν W m)ᶜ
  have hE (i : Fin N) : MeasurableSet (E i) := measurable_subtype_coe measurableSet_Ico
  have hPair : Pairwise (Function.onFun Disjoint E) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro q hq hq'
    exact h (Fin.ext ((cellIndex_of_mem_bin hW hq).symm.trans (cellIndex_of_mem_bin hW hq')))
  have hC : ∀ᵐ q ∂ν, q ∈ ⋃ i, E i := by
    filter_upwards [hRange] with q hq
    let i : Fin N := ⟨cellIndex W q, Nat.lt_succ_of_le (cellIndex_mono hW.le hq)⟩
    exact mem_iUnion.mpr ⟨i,mem_cellIndex_bin hW q.prop.1⟩
  have he : μ = μ.restrict (⋃ i, E i) :=
    (Measure.restrict_eq_self_of_ae_mem (hC.filter_mono (ae_mono Measure.restrict_le_self))).symm
  change μ = ∑ i : Fin N, trimRejectCell ν W m i.val
  rw [he,Measure.restrict_iUnion hPair hE,Measure.sum_fintype]
  apply Finset.sum_congr rfl
  intro i _
  unfold μ trimRejectCell cellLaw
  rw [Measure.restrict_restrict (hE i),Measure.restrict_restrict
    (trimmedCarrier_measurable _ _ _).compl,inter_comm]

set_option maxHeartbeats 1800000 in
theorem physical_trim_clipped_price (D : Trial) (hTrial : MomentTrial D)
    (hClock : VarianceClockGeometry D) (j : ℕ) (ν : Measure Level)
    (hν : ν ≤ (freeMeasure D).restrict (cdfBand D j))
    {W m R K T : ℝ} (hW : 0 < W) (hm : 0 ≤ m) (hR : 0 ≤ R) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (hD : ν ≤ ENNReal.ofReal K • levelLength)
    (hRange : ∀ᵐ q : Level ∂ν, (q:ℝ) ≤ R) :
    let M := clockMass D.N D.β D.ρ * bandValue D.s j
    let count := 1+R/W
    let mass := 2*m*count
    (∫ q in (trimmedCarrier ν W m)ᶜ, clippedPhysicalVarianceAt D T q ∂ν) ≤
      1024*count/M*Real.log (1+mass*T*M/(512*count)) +
        (512*4^(2/3:ℝ))*M^(-(2/3:ℝ))*(R+W)^(2/3:ℝ)*mass^(1/3:ℝ) := by
  let M := clockMass D.N D.β D.ρ * bandValue D.s j
  let count := 1+R/W
  let mass := 2*m*count
  let N := cellIndex W R+1
  let η (i : Fin N) := trimRejectCell ν W m i.val
  let F (i : Fin N) := (Subtype.val : Level → ℝ) ⁻¹' Sides.bin W i.val
  let lo (i : Fin N) := (i.val:ℝ)*W
  let hi (i : Fin N) := ((i.val:ℝ)+1)*W
  have hN : (N:ℝ) ≤ count := by
    have h := Nat.floor_le (div_nonneg hR hW.le)
    dsimp [count,N,cellIndex]
    push_cast
    linarith only [h]
  have hC : 0 < count := by unfold count; positivity
  have hFin : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le (freeMeasure D) (hν.trans Measure.restrict_le_self)
  have hηLe (i : Fin N) : η i ≤ ν :=
    Measure.restrict_le_self.trans (cellLaw_le ν W i.val)
  have hF (i : Fin N) : MeasurableSet (F i) := measurable_subtype_coe measurableSet_Ico
  have hA (i : Fin N) : lo i ≤ hi i := by
    dsimp [lo,hi]
    apply mul_le_mul_of_nonneg_right _ hW.le
    linarith
  have hFam (i : Fin N) : lo i ≤ hi i ∧ η i ≤ (freeMeasure D).restrict (cdfBand D j) ∧
      (η i).restrict (BandIntervalAxis.coordinate D .physical ⁻¹' Icc (lo i) (hi i)) = η i := by
    refine ⟨hA i,(hηLe i).trans hν,?_⟩
    have hS : ∀ᵐ z ∂η i, z ∈ F i :=
      (ae_restrict_mem (hF i)).filter_mono (ae_mono Measure.restrict_le_self)
    exact Measure.restrict_eq_self_of_ae_mem (hS.mono fun _ hz => Ico_subset_Icc_self hz)
  have hP := clippedPhysicalFamily_price D hTrial hClock j .physical N η lo hi
    hFam hT hC hN
  have hL : ∑ i, (hi i-lo i) ≤ R+W := by
    calc
      _ = ∑ _i : Fin N, W := Finset.sum_congr rfl fun i _ => by dsimp [hi,lo]; ring
      _ = (N:ℝ)*W := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ count*W := mul_le_mul_of_nonneg_right hN hW.le
      _ = _ := by unfold count; field_simp; ring
  have hSum : ∑ i, (η i).real univ ≤ mass := by
    calc
      _ ≤ ∑ _i : Fin N, 2*m := by
        apply Finset.sum_le_sum
        intro i _
        simp only [η,trimRejectCell,measureReal_restrict_apply_univ]
        exact trimmedCell_removed_mass hm hK hD i.val
      _ = (N:ℝ)*(2*m) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ count*(2*m) := mul_le_mul_of_nonneg_right hN (by positivity)
      _ = mass := by unfold mass; ring
  have hInt (i : Fin N) : Integrable (clippedPhysicalVarianceAt D T) (η i) := by
    have : IsFiniteMeasure (η i) := isFiniteMeasure_of_le ν (hηLe i)
    refine Integrable.of_bound (clippedPhysicalVariance_measurable D T).aestronglyMeasurable T ?_
    exact .of_forall fun q => by simpa only [Real.norm_eq_abs] using clipped_nonneg_bound D hT q
  have hM : 0 < M := mul_pos (Energy.clockMass_pos D hTrial.2.2.1) (Geometry.bandValue_pos D j)
  have hMass₀ : 0 ≤ ∑ i, (η i).real univ := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have hLen₀ : 0 ≤ ∑ i, (hi i-lo i) := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hA i)
  change (∫ q in (trimmedCarrier ν W m)ᶜ, clippedPhysicalVarianceAt D T q ∂ν) ≤
    1024*count/M*Real.log (1+mass*T*M/(512*count)) +
      (512*4^(2/3:ℝ))*M^(-(2/3:ℝ))*(R+W)^(2/3:ℝ)*mass^(1/3:ℝ)
  rw [trimmed_partition hW hRange,integral_finsetSum_measure (fun i _ => hInt i)]
  refine hP.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.log_le_log (by positivity)
    apply add_le_add_right _ 1
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSum hT) hM.le) (by positivity)
  · change 512*4^(2/3:ℝ)*M^(-(2/3:ℝ))*(∑ i,(hi i-lo i))^(2/3:ℝ)*
        (∑ i,(η i).real univ)^(1/3:ℝ) ≤ 512*4^(2/3:ℝ)*M^(-(2/3:ℝ))*(R+W)^(2/3:ℝ)*mass^(1/3:ℝ)
    simp only [mul_assoc (512*4^(2/3:ℝ)*M^(-(2/3:ℝ)))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (Real.rpow_le_rpow hLen₀ hL (by norm_num))
      (Real.rpow_le_rpow hMass₀ hSum (by norm_num)) (Real.rpow_nonneg hMass₀ _)
      (Real.rpow_nonneg (hLen₀.trans hL) _)

end
end SKSharp.UpperFlank
