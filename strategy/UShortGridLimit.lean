module
public import UShortGridPair
public import UShortLinearPin
public import QuantitativePaper.VectorDyadicGridJetAgreement

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology NNReal ENNReal

namespace SKSharp.UpperFlank
noncomputable section

set_option maxHeartbeats 650000

theorem shortDyadic_profile (D : Trial) (j : ℕ) :
    (pinRoundedTrial D shortDyadicMesh j).profile.val =
      Paper.parisiGridMeasure D.profile.val (vectorDyadicIndex j) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem shortDyadic_law (D : Trial) (j : ℕ) :
    physicalLaw (pinRoundedTrial D shortDyadicMesh j) =
      vectorFiniteSpinPathLaw (n:=D.N) (Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j))
        D.β (oldTime D) D.s (oldTimeBound D) := by
  let μ := D.profile.val
  let β := D.β
  let t := oldTime D
  let a := D.s
  let ht := oldTimeBound D
  let G := Paper.parisiGridMeasure μ (vectorDyadicIndex j)
  let s := Paper.parisiGridRSBScheme μ (vectorDyadicIndex j)
  have hPot (p : Couplings D.N × ℝ) :
      vectorMeasurePotential G β t p 0 = vectorRecursion s β t p (vectorDyadicIndex j+3) 0 :=
    congrFun (vectorMeasurePotential_grid_eq_finite μ j β t ht p) 0
  have hW (p : Couplings D.N × ℝ) :
      vectorMeasureOuterWeight G β t a p = vectorOuterWeight s β t a p := by
    unfold vectorMeasureOuterWeight vectorOuterWeight vectorMeasureOuterPartition vectorOuterPartition
    simp only [hPot]
  have hTilt : vectorMeasureDisorderTilt (n:=D.N) G β t a = vectorFiniteDisorderTilt s β t a := by
    exact congrArg ((vectorDisorderBrownianMeasure D.N).withDensity) (funext fun z => congrArg ENNReal.ofReal (hW z.1))
  have hState : vectorMeasureJointState (n:=D.N) G β t ht 1 = vectorFiniteJointState s β t ht 1 := by
    funext z
    unfold vectorMeasureJointState vectorFiniteJointState
    rw [vectorMeasureState_grid_eq_finite μ j β t ht 1 le_rfl z]
  change vectorMeasureSpinPathLaw G β t a ht = vectorFiniteSpinPathLaw s β t a ht
  unfold vectorMeasureSpinPathLaw vectorFiniteSpinPathLaw
  rw [hTilt]
  apply congrArg (fun K => (vectorFiniteDisorderTilt s β t a) ⊗ₘ K)
  ext z : 1
  rw [Kernel.comap_apply,Kernel.comap_apply,congrFun hState z]

set_option backward.isDefEq.respectTransparency false in
theorem roundedPlanted_eq (D : Trial) (j : ℕ) (q : Level) (z : Sample D) :
    roundedPlanted D j q z =
      2*vectorDyadicOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D) q j z -
        expectedSelfOverlap D (shortDyadicMesh.round j q) := by
  let μ := D.profile.val
  let t := oldTime D
  let ht := oldTimeBound D
  let β := D.β
  let p := shortDyadicMesh.round j q
  have hp : (p:ℝ).toNNReal ≤ 1 := Real.toNNReal_le_one.mpr p.prop.2
  unfold roundedPlanted
  change 2*vectorMeasureOverlapScore (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht p z -
    expectedSelfOverlap D p = _
  unfold vectorMeasureOverlapScore vectorDyadicOverlapScore vectorMeasureSpinMean
  rw [vectorMeasureState_grid_eq_finite μ j β t ht _ hp z.1,
    vectorMeasureGradient_grid_eq_finite μ j β t ht p z.1.1]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem roundedInnovation_eq (D : Trial) (j : ℕ) (q : Level) (z : Sample D) :
    roundedInnovation D j q z =
      Energy.finiteMarkedEnergy (Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j))
        D.β (oldTime D) (oldTimeBound D) (shortDyadicMesh.round j q) z/(D.N:ℝ)^2 := by
  let μ := D.profile.val
  let t := oldTime D
  let ht := oldTimeBound D
  let β := D.β
  let p := shortDyadicMesh.round j q
  have hp : (p:ℝ).toNNReal ≤ 1 := Real.toNNReal_le_one.mpr p.prop.2
  change Energy.measureMarkedEnergy (Paper.parisiGridMeasure μ (vectorDyadicIndex j)) β t ht p z/(D.N:ℝ)^2 = _
  unfold Energy.measureMarkedEnergy Energy.finiteMarkedEnergy vectorMeasureSpinMean
  rw [vectorMeasureState_grid_eq_finite μ j β t ht _ hp z.1,
    vectorMeasureGradient_grid_eq_finite μ j β t ht p z.1.1,
    vectorMeasureHessian_grid_eq_finite μ j β t ht p z.1.1]
  rfl

theorem roundedPlanted_joint (D : Trial) (j : ℕ) :
    Measurable (Function.uncurry (roundedPlanted D j)) := by
  let R := pinRoundedTrial D shortDyadicMesh j
  let F (z : Level × Sample D) : Level × Sample R := (shortDyadicMesh.round j z.1,z.2)
  have hF : Measurable F := ((shortDyadicMesh.measurable j).comp measurable_fst).prodMk measurable_snd
  have h := (measurable_uncurry_vectorMeasureOverlapScore R.profile.val R.β (oldTime R)
    (oldTimeBound R)).comp hF
  have hg : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact (h.const_mul 2).sub (hg.measurable.comp ((shortDyadicMesh.measurable j).comp measurable_fst))

theorem roundedInnovation_joint (D : Trial) (j : ℕ) :
    Measurable (Function.uncurry (roundedInnovation D j)) := by
  let F (z : Level × Sample D) : Level × Sample D := (shortDyadicMesh.round j z.1,z.2)
  have hF : Measurable F := ((shortDyadicMesh.measurable j).comp measurable_fst).prodMk measurable_snd
  have h := ((Energy.measurable_uncurry_finiteMarkedEnergy
    (Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j)) D.β (oldTime D) (oldTimeBound D)).comp hF).div_const ((D.N:ℝ)^2)
  convert h using 1
  funext z
  exact roundedInnovation_eq D j z.1 z.2

theorem roundedPlanted_bound (D : Trial) (j : ℕ) (q : Level) (z : Sample D) :
    |roundedPlanted D j q z| ≤ 4 := by
  rw [roundedPlanted_eq]
  have h := vectorDyadicOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q j z
  have hm := Path.mean01 D (shortDyadicMesh.round j q)
  rw [abs_le]
  exact ⟨by linarith only [(abs_le.mp h).1,hm.2],by linarith only [(abs_le.mp h).2,hm.1]⟩

theorem rawInnovation_bound (D : Trial) (q : Level) (z : Sample D) :
    |rawInnovation D q z| ≤ 4 := by
  rw [rawInnovation_eq,abs_of_nonneg (Path.innovation_nonneg D q z)]
  exact Path.innovation_le D q z

theorem roundedInnovation_bound (D : Trial) (j : ℕ) (q : Level) (z : Sample D) :
    |roundedInnovation D j q z| ≤ 4 := by
  rw [roundedInnovation_eq,abs_div,abs_of_nonneg (sq_nonneg (D.N:ℝ))]
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr D.positiveSize) 2)).mpr (by
    simpa only [Real.norm_eq_abs] using Energy.finiteMarkedEnergy_bound _ _ _ _ _ z)

theorem roundedPlanted_limit (D : Trial) (q : Level) (z : Sample D) :
    Tendsto (fun j => roundedPlanted D j q z) atTop (𝓝 (rawPlanted D q z)) := by
  simp_rw [roundedPlanted_eq,rawPlanted]
  have hg : Continuous (expectedSelfOverlap D) :=
    continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  exact ((tendsto_vectorDyadicOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D)
    q z.1 z.2).const_mul 2).sub
      ((hg.tendsto q).comp ((Paper.tendsto_parisiGridRound q).comp tendsto_vectorDyadicIndex))

theorem roundedInnovation_limit (D : Trial) (q : Level) (z : Sample D) :
    Tendsto (fun j => roundedInnovation D j q z) atTop (𝓝 (rawInnovation D q z)) := by
  simp_rw [roundedInnovation_eq,rawInnovation]
  exact (Energy.tendsto_finiteMarkedEnergy D.profile.val D.β (oldTime D) (oldTimeBound D) q z).div_const _

end
end SKSharp.UpperFlank
