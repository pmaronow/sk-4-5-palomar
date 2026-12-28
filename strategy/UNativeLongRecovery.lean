module
public import UNativeLongKeep
import all UFarSummation
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

open private cutLog_count farVariance_union_finset from UFarSummation

def NativeLongRowsOn {β : ℝ} (K : Constants β) (Cv C k : ℝ) (eligible : Trial → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop,
    ∀ (D : Trial) (_hN : D.N = n) (hDB : D.β = β), SectionFive D (hDB.symm ▸ K) .middle →
      eligible D →
      let A := D.ρ/hardStart n
      let r := radius n
      let H := rankWidth r A
      let B := r*A^(49/50:ℝ)
      ∀ i ∈ nativeHighBandIndices D A,
        let S := nativeLongKeep D i K.far
        let η := (freeMeasure D).restrict S
        let F := actualCurvaturePairCell D i S (3*K.far+1) K.far Cv H H B
        ∀ j < recoveryDepth A,
          ActualOrderedGeometry D η S H H B (orderedGeneration η F j) →
          LongSignedPrice D η A H B C k (orderedGeneration η F j)

abbrev NativeLongRows {β : ℝ} (K : Constants β) (Cv C k : ℝ) : Prop :=
  NativeLongRowsOn K Cv C k (fun _ => True)

def lateNativeTime (D : Trial) : Prop :=
  (radius D.N)^(-(7/20:ℝ)) ≤ D.ρ/hardStart D.N

private theorem nativeLongBand_decomposition {D : Trial} {i : ℕ} {far : ℝ}
    (hρ : 0 < D.ρ) :
    integratedVariance D ((freeMeasure D).restrict (nativeNearRetained D i far)) ≤
      integratedVariance D ((freeMeasure D).restrict (nativeLongKeep D i far))+
      integratedVariance D ((freeMeasure D).restrict (nativeLongDiscard D i far)) := by
  let μ := freeMeasure D
  let S := nativeNearRetained D i far
  let S₀ := S ∩ freeSupport D
  let U := nativeLongKeep D i far
  let V := nativeLongDiscard D i far
  have hAE : ∀ᵐ q ∂μ.restrict S, q ∈ freeSupport D :=
    ae_mono Measure.restrict_le_self Measure.support_mem_ae
  have hE := Measure.restrict_eq_self_of_ae_mem hAE
  have hSupp : MeasurableSet (freeSupport D) := Measure.isClosed_support.measurableSet
  rw [Measure.restrict_restrict hSupp,inter_comm] at hE
  have hSplit : S₀ ⊆ U ∪ V := fun q hq =>
    (le_or_gt (q:ℝ) ((3*far+1)*bandValue D.s i)).elim
      (fun h => Or.inl ⟨hq,h⟩) (fun h => Or.inr ⟨hq,h⟩)
  have hDom : μ.restrict S ≤ μ.restrict U+μ.restrict V := by
    rw [← hE]
    exact (Measure.restrict_mono hSplit le_rfl).trans (Measure.restrict_union_le _ _)
  have hI := (physicalTraceDecompositionV3 D hρ).varianceIntegrable
  have hB := integral_mono_measure hDom (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    (hI.restrict.add_measure hI.restrict)
  exact hB.trans_eq (integral_add_measure hI.restrict hI.restrict)

set_option maxHeartbeats 2400000 in
theorem nativeMiddleRetained_of_long_rowsOn {β : ℝ} (hβ : 1 < β) (K : Constants β)
    {eligible : Trial → Prop}
    (hRows : ∀ Cv : ℝ, 0 < Cv → ∃ C k : ℝ, 0 ≤ C ∧ NativeLongRowsOn K Cv C k eligible) :
    NativeRetainedVarianceOn β K eligible := by
  obtain ⟨Bc,hBc,chooseCut⟩ := nativeMiddleNearCut hβ
  obtain ⟨Bb,hBb,chooseBudget⟩ := nativeMiddleBudget hβ
  let K₁ : Constants β := { K with
    defectFactor := max (max Bc Bb) K.defectFactor
    positive := ⟨K.positive.1,K.positive.2.1,K.positive.2.2.1,K.positive.2.2.2.1,
      K.positive.2.2.2.2.1,K.positive.2.2.2.2.2.1,K.positive.2.2.2.2.2.2.1,
      K.positive.2.2.2.2.2.2.2.1,
      (hBc.trans_le (le_max_left _ _)).trans_le (le_max_left _ _),K.positive.2.2.2.2.2.2.2.2.2⟩ }
  obtain ⟨_,_,nearCut⟩ := chooseCut K₁ ((le_max_left Bc Bb).trans (le_max_left _ _))
  obtain ⟨_,_,getBudget⟩ := chooseBudget K₁ ((le_max_right Bc Bb).trans (le_max_left _ _))
  have hFar := K.positive.2.2.1
  obtain ⟨Cv,hCv,getNear⟩ := actualNearGeometry nativeFarInputs.curvature hβ K
  obtain ⟨C,k,hC,rows⟩ := hRows Cv hCv
  obtain ⟨B₀,hB₀,band⟩ := long_band_recovery (kr:=k) hβ hFar.le (by positivity : 0 ≤ 3*K.far+1) hCv hC
  let c := 2+(Real.log 2)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hCFin : 0 < (32+β)*c := mul_pos (by linarith only [hβ]) hc
  refine ⟨(32+β)*c,hCFin,?_⟩
  filter_upwards [nearCut, rows, band, eventual_near_inverseSize,
    nativeMiddleRelative_large K.positive.2.1,
    eventual_logSize_le_relative_rpow (show 0 < (1/4:ℝ) by norm_num)
      (show 0 < (1:ℝ) by norm_num) hB₀.le,
    eventual_logSize_le_relative_rpow (show 0 < (1/4:ℝ) by norm_num)
      (show 0 < (1/1000:ℝ) by norm_num) (show 0 ≤ (1:ℝ) by norm_num)]
    with n hCut hRows' hBand hInv hLarge hLog hSmall
  intro D hN hDB hFive hEligible
  subst n
  let K' : Constants D.β := hDB.symm ▸ K
  let A := D.ρ/hardStart D.N
  let r := radius D.N
  let H := rankWidth r A
  let B := r*A^(49/50:ℝ)
  let P := pressureBudget D.N
  let I := nativeHighBandIndices D A
  let U := fun i => nativeNearRetained D i K.far
  have hFive₁ : SectionFive D (hDB.symm ▸ K₁) .middle := by cases hDB; exact hFive
  have hSt : Standing K' D.N := hFive.2.2.1
  have hWin := hFive.2.2.2.1
  have hs : D.s = scheduledFloor D.N D.β := hFive.2.2.2.2.1
  have hFar₁ : (hDB.symm ▸ K₁).far = K.far := by cases hDB; rfl
  have hCutEq : K'.cutoff = K.cutoff := by unfold K'; cases hDB; rfl
  have hρ := hSt.2.2.2.1.le.trans hWin.1
  have ht := hWin.2.trans hSt.2.2.2.2.2.1
  have hρ₀ := (sq_pos_of_pos (radius_pos D.positiveSize)).trans_le hρ
  have hA := (centerScales D hρ).1
  have hA₀ := zero_lt_one.trans_le hA
  have hP : 0 < P := pow_pos (radius_pos D.positiveSize) 4
  have hA' : (radius D.N)^(-(1/4:ℝ)) ≤ A := hLarge D.ρ (hCutEq ▸ hWin.1)
  have hLarge' : logSize D.N^B₀ ≤ A := by simpa only [Real.rpow_one] using hLog A hA'
  have hL : logSize D.N ≤ A^(1/1000:ℝ) := by simpa only [Real.rpow_one] using hSmall A hA'
  obtain ⟨clock,mass⟩ := nativeFarInputs.transport D K' .middle hFive
  have hMoment := singleForkMomentTrial_of_penalizedSlope native.slope.1 D K' .middle (by intro he; cases he) hFive
  have hAtom := actualFree_atomless clock mass
  have hκ := responseFactor_abs_le_one hFive.2.1 clock
  have hMismatch := (getBudget D hDB hFive₁).2.2
  have hPrice (i : ℕ) (hi : i ∈ I) :
      D.ρ*integratedVariance D ((freeMeasure D).restrict (U i)) ≤
        (32+β)*(P*A^(-(1/500:ℝ))) := by
    by_cases hExist : (U i).Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp hExist,Measure.restrict_empty,integratedVariance,integral_zero_measure,mul_zero]
      positivity
    obtain ⟨q,hq⟩ := hExist
    have hv₁ : bandValue D.s i ≤ 1 := hq.1.1.1.1
    have hvmin : A^(-(501/500:ℝ)) ≤ bandValue D.s i := (Finset.mem_filter.mp hi).2.le
    obtain ⟨hDel,hSurvive,_⟩ := hCut D rfl hDB hFive₁ i hvmin
    let S := nativeLongKeep D i K.far
    let η := (freeMeasure D).restrict S
    obtain ⟨hS,hDiscard⟩ := nativeLongKeep_measurable clock hDel
    have hSub : S ⊆ (hardNear D i K.far ∩ freeSupport D) ∩ physicalInterior :=
      fun q hq => ⟨⟨hq.1.1.1.1,hq.1.2⟩,hq.1.1.1.2⟩
    have hKeep (q : Level) (hq : q ∈ S) :
        varianceMap D q ∉ curvatureSelection D (scalarNearBand D i K.far) B := by
      intro h
      exact hq.1.1.2 ⟨Or.inl h,(hSub hq).2⟩
    have hSurvive' (q : Level) (hq : q ∈ S) :
        |imageMultiplier D (varianceMap D q)-1| ≤ D.ρ/4 := (hSurvive q hq.1.1).2
    have hNear := (getNear D hDB hFive.2.1 clock mass hAtom i).1
    have hRow := hRows' D rfl hDB hFive hEligible i hi
    have hKept := hBand D rfl hDB hMoment hρ ht (hInv D.ρ hρ) hκ (hDB ▸ hs)
      hLarge' clock mass i hv₁ hNear S hS hSub (fun _ hq => hq.2) hKeep hSurvive'
      η Measure.restrict_le_self (ae_restrict_mem hS) H le_rfl hRow
    have hDisc := nativeLongDiscard_price hFive.2.1 hFive.1 hρ ht hs i K.far hDiscard hMismatch
    have hSplit := mul_le_mul_of_nonneg_left (nativeLongBand_decomposition (i:=i) (far:=K.far) hρ₀) hρ₀.le
    rw [mul_add] at hSplit
    refine hSplit.trans ((add_le_add hKept hDisc).trans_eq ?_)
    rw [hDB]
    ring
  have hSum := farVariance_union_finset D hρ₀ I U
  have hHS : (D.N:ℝ)⁻¹ ≤ D.s := by rw [hs]; exact hSt.2.2.2.2.2.2.2.2.2.2.2
  have hCount := (cutLog_count D hHS).1
  have hCount' : (I.card:ℝ) ≤ c*A^(1/1000:ℝ) :=
    (show (I.card:ℝ) ≤ ((cutBandIndices D.s).card:ℝ) by exact_mod_cast Finset.card_filter_le _ _).trans
      (hCount.trans (mul_le_mul_of_nonneg_left hL hc.le))
  have hAll : D.ρ*integratedVariance D ((freeMeasure D).restrict (nativeHighNearRetained D A K.far)) ≤
      (32+β)*c*(P*A^(-(1/1000:ℝ))) := by
    refine (mul_le_mul_of_nonneg_left hSum hρ₀.le).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum hPrice).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hCount' (by positivity : 0 ≤ (32+β)*(P*A^(-(1/500:ℝ))))).trans_eq ?_
    have he : A^(1/1000:ℝ)*A^(-(1/500:ℝ)) = A^(-(1/1000:ℝ)) := by
      rw [← Real.rpow_add hA₀,show (1/1000:ℝ)+ -(1/500) = -(1/1000) by norm_num]
    linear_combination (32+β)*c*P*he
  have hRest : 0 ≤ D.ρ*defect D/4 := by
    have hDef := QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val
      D.s D.β (oldTime D) (oldTimeBound D)
    exact div_nonneg (mul_nonneg hρ₀.le hDef) (by norm_num)
  change D.ρ*integratedVariance D ((freeMeasure D).restrict (nativeHighNearRetained D A K.far)) ≤
    (32+β)*c*(P*A^(-(1/10000:ℝ)))+D.ρ*defect D/4
  have hE : A^(-(1/1000:ℝ)) ≤ A^(-(1/10000:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  exact hAll.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hP.le) hCFin.le).trans
    (le_add_of_nonneg_right hRest))

theorem nativeMiddleNear_of_long_rows {β : ℝ} (hβ : 1 < β) (K : Constants β)
    (hRows : ∀ Cv : ℝ, 0 < Cv → ∃ C k : ℝ, 0 ≤ C ∧ NativeLongRows K Cv C k) :
    NativeHighNearVariance β K := by
  obtain ⟨C,hC,hPrice⟩ := nativeMiddleNear_of_retainedOn hβ K (nativeMiddleRetained_of_long_rowsOn hβ K hRows)
  refine ⟨C,hC,?_⟩
  filter_upwards [hPrice] with n hPrice
  exact fun D hN hβ hFive => hPrice D hN hβ hFive trivial

theorem nativeMiddleNear_of_late_long_rows {β : ℝ} (hβ : 1 < β) (K : Constants β)
    (hRows : ∀ Cv : ℝ, 0 < Cv → ∃ C k : ℝ, 0 ≤ C ∧ NativeLongRowsOn K Cv C k lateNativeTime) :
    NativeHighNearVarianceOn β K lateNativeTime :=
  nativeMiddleNear_of_retainedOn hβ K (nativeMiddleRetained_of_long_rowsOn hβ K hRows)

end
end SKSharp.UpperFlank
