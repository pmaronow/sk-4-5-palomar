module
public import SX.EarlyLong.Statements.Cubic
public import UQScalarSingleton
public import HeatTrialExpansion

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Scalar SKSharp.Thermal
open SKSharp.EL SKSharp.Heat.MarkedNames SKSharp.Cavity SKSharp.UpperFlank
open scoped Classical

namespace SKSharp.EL

private theorem cubic_compactTransition_abs_dom (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Level) {F H : ℝ → ℝ} (hM : Measurable H) {B : ℝ}
    (hB : ∀ y, ‖H y‖ ≤ B) (hF : ∀ y, |F y| ≤ H y) (x : ℝ) :
    |compactTransition β μ a b F x| ≤ compactTransition β μ a b H x := by
  unfold compactTransition scalarTransitionExpectation
  exact abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
      (compactTransition_integrable β μ a b hM hB x) (.of_forall fun _ => hF _))

private theorem cubic_maskedFork_bound (β θ : ℝ) (hθ : θ ≠ 0)
    (hθβ : θ ^ 2 ≤ β ^ 2) (μ : Paper.ParisiMeasure)
    (S : Spine CubicName) (hS : scalarSpineOrdered 0 S)
    (q : Level) (hcut : S.cut 0 ≤ q) (B C : CubicTree) (K : CubicName → Bool)
    (hB : ∀ y, |maskedScalarTree θ μ q K B y| ≤ scalarTreeSlopeCap β 18 * |y|)
    (hC : ∀ y, |maskedScalarTree θ μ q K C y| ≤ scalarTreeSlopeCap β 18 * |y|) :
    |scalarSelected θ μ K (S.plug (cubeFork q B C))| ≤ cubeOddCap β * (q : ℝ) := by
  let T := scalarTreeSlopeCap β 18
  let U : CubicTree := cubeFork q B C
  let H : ℝ → ℝ := fun y => min 1 (T ^ 2 * y ^ 2)
  have hT : 0 ≤ T := scalarTreeSlopeCap_nonneg β 18
  have hHnonneg (y : ℝ) : 0 ≤ H y :=
    le_min zero_le_one (mul_nonneg (sq_nonneg T) (sq_nonneg y))
  have hHone (y : ℝ) : H y ≤ 1 := min_le_left _ _
  have hHm : Measurable H := by
    exact (continuous_const.min (continuous_const.mul (continuous_id.pow 2))).measurable
  have hHb (y : ℝ) : ‖H y‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hHnonneg y)]
    exact hHone y
  have hFork (y : ℝ) : maskedScalarTree θ μ q K U y =
      maskedScalarTree θ μ q K B y * maskedScalarTree θ μ q K C y := by
    change scalarTreeValue θ μ q
      (CompactTree.fork q (selectForestMarks K (.cons B (.cons C .nil)))) y = _
    rw [scalarTreeValue_fork_on_level θ hθ μ q]
    simp [selectForestMarks, scalarForestValue, maskedScalarTree]
  have hDom (y : ℝ) : |maskedScalarTree θ μ q K U y| ≤ H y := by
    rw [hFork, abs_mul]
    have hB1 : |maskedScalarTree θ μ q K B y| ≤ 1 :=
      (Real.norm_eq_abs _).symm.trans_le (norm_maskedScalarTree_le_one θ μ q K B y)
    have hC1 : |maskedScalarTree θ μ q K C y| ≤ 1 :=
      (Real.norm_eq_abs _).symm.trans_le (norm_maskedScalarTree_le_one θ μ q K C y)
    have hOne : |maskedScalarTree θ μ q K B y| * |maskedScalarTree θ μ q K C y| ≤ 1 := by
      calc
        _ ≤ |maskedScalarTree θ μ q K B y| * 1 :=
          mul_le_mul_of_nonneg_left hC1 (abs_nonneg _)
        _ ≤ 1 := by simpa using hB1
    have hSquare : |maskedScalarTree θ μ q K B y| * |maskedScalarTree θ μ q K C y| ≤
        T ^ 2 * y ^ 2 := by
      calc
        _ ≤ (T * |y|) * (T * |y|) :=
          mul_le_mul (hB y) (hC y) (abs_nonneg _)
            (mul_nonneg hT (abs_nonneg _))
        _ = T ^ 2 * y ^ 2 := by rw [← sq_abs y]; ring
    exact le_min hOne hSquare
  have hTreeBound (y : ℝ) : |maskedScalarTree θ μ q K U y| ≤ H y := hDom y
  have hTransition (x : ℝ) :
      |compactTransition θ μ (S.cut 0) q (maskedScalarTree θ μ q K U) x| ≤
        compactTransition θ μ (S.cut 0) q H x :=
    cubic_compactTransition_abs_dom θ μ (S.cut 0) q hHm hHb hTreeBound x
  have hCutTree (c : Level) (cs : CompactForest CubicName)
      (he : U = CompactTree.fork c cs) : q ≤ c := by
    have hc : q = c := by
      have hfork : CompactTree.fork q (.cons B (.cons C .nil)) = CompactTree.fork c cs := by
        simpa [U, cubeFork] using he
      exact (CompactTree.fork.inj hfork).1
    subst c
    rfl
  have hEq (x : ℝ) : maskedScalarTree θ μ (S.cut 0) K U x =
      compactTransition θ μ (S.cut 0) q (maskedScalarTree θ μ q K U) x := by
    symm
    exact maskedScalarTree_compactTransition θ hθ μ (S.cut 0) q hcut K U hCutTree x
  have hLift := scalarSpineLift_abs_dom θ hθ μ K 0 S hS
    (F := maskedScalarTree θ μ (S.cut 0) K U)
    (H := compactTransition θ μ (S.cut 0) q H)
    (measurable_compactTransition θ hθ μ (S.cut 0) q hHm)
    (compactTransition_bound θ μ (S.cut 0) q hHb)
    (fun y => by rw [hEq y]; exact hTransition y) 0
  have hSelected : |scalarSelected θ μ K (S.plug U)| ≤ compactTransition θ μ 0 q H 0 := by
    unfold scalarSelected
    rw [scalarSpineLift_plug θ μ K 0 S hS U 0]
    rw [← compactTransition_semigroup θ hθ μ 0 (S.cut 0) q
      (scalarSpineOrdered_le_cut 0 S hS) hcut hHm hHb] at hLift
    exact hLift
  have hRoot := scalarTransition_root_expectation θ hθ μ q hHm hHb
  rw [hRoot] at hSelected
  have hStateMeas : Measurable (fun ω : Paper.BrownianSample => optimalStateReal θ μ ω q) :=
    measurable_optimalStateReal_time θ hθ μ q.property
  have hHInt : Integrable (fun ω : Paper.BrownianSample => H (optimalStateReal θ μ ω q))
      canonicalBrownianMeasure := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (hHm.comp hStateMeas).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hHnonneg _)]
      exact hHone _
  have hFieldInt : Integrable (fun ω : Paper.BrownianSample =>
      (optimalStateReal θ μ ω q) ^ 2) canonicalBrownianMeasure := by
    simpa only [scalarField_eq_optimalStateReal θ hθ μ q] using
      (scalarField_secondMoment θ hθ μ q).1
  have hFieldIntScaled : Integrable (fun ω : Paper.BrownianSample =>
      T ^ 2 * (optimalStateReal θ μ ω q) ^ 2) canonicalBrownianMeasure :=
    hFieldInt.const_mul (T ^ 2)
  have hInt := integral_mono hHInt hFieldIntScaled (fun ω => by
    dsimp [H]
    exact min_le_right _ _)
  have hFieldMoment :
      (∫ ω, (optimalStateReal θ μ ω q) ^ 2 ∂canonicalBrownianMeasure) ≤
        scalarFieldSquareConstant θ * (q : ℝ) := by
    simpa only [scalarField_eq_optimalStateReal θ hθ μ q] using
      (scalarField_secondMoment θ hθ μ q).2
  have hThetaConst : scalarFieldSquareConstant θ ≤ scalarFieldSquareConstant β := by
    have h4 : θ ^ 4 ≤ β ^ 4 := by
      have h := mul_le_mul_of_nonneg_right hθβ (add_nonneg (sq_nonneg θ) (sq_nonneg β))
      nlinarith only [hθβ, h]
    have h8 : θ ^ 8 ≤ β ^ 8 := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ θ ^ 4) h4 2
      calc
        θ ^ 8 = (θ ^ 4) ^ 2 := by ring
        _ ≤ (β ^ 4) ^ 2 := h
        _ = β ^ 8 := by ring
    unfold scalarFieldSquareConstant
    apply Real.sqrt_le_sqrt
    nlinarith only [h4, h8]
  have hFinal : |scalarSelected θ μ K (S.plug U)| ≤
      T ^ 2 * (scalarFieldSquareConstant β * (q : ℝ)) := by
    calc
      _ ≤ ∫ ω, H (optimalStateReal θ μ ω q) ∂canonicalBrownianMeasure := hSelected
      _ ≤ T ^ 2 * ∫ ω, (optimalStateReal θ μ ω q) ^ 2 ∂canonicalBrownianMeasure := by
        simpa only [integral_const_mul] using hInt
      _ ≤ T ^ 2 * (scalarFieldSquareConstant θ * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hFieldMoment (sq_nonneg T)
      _ ≤ T ^ 2 * (scalarFieldSquareConstant β * (q : ℝ)) := by
        apply mul_le_mul_of_nonneg_left
        exact mul_le_mul_of_nonneg_right hThetaConst q.property.1
        exact sq_nonneg T
  change |scalarSelected θ μ K (S.plug (cubeFork q B C))| ≤ _
  simpa [T, U, cubeOddCap, mul_assoc] using hFinal

end SKSharp.EL

namespace SKSharp.EarlyLong.Proofs

open SKSharp.EL

public theorem CubicCut : SKSharp.EL.CubicCutStatement := by
  intro β hβ hBranch s hβD r σ hShape z S B C hFork b J hJ
  dsimp only
  intro hBodd hCodd
  let D := s.D
  let clock := WeakClock.of_upper s.clock
  let Q := s.Q
  let θ := Real.sqrt (scalarSpeed D)
  let ν := imageProfile D
  let φ := varianceMap D
  let U : CubicTree := r.tree σ
  have hRate : Q.scalarRate = scalarSpeed D :=
    CompactRow.ofTrial_scalarRate D s.hm s.size s.time clock
  have hClock : Q.levelClock = varianceMap D :=
    CompactRow.ofTrial_levelClock D s.hm s.time clock
  have hθpos : 0 < θ := Real.sqrt_pos.mpr clock.2.2.1
  have hDle : scalarSpeed D ≤ β ^ 2 := by
    have hCalc : scalarSpeed D = β ^ 2 - β ^ 2 * (1 - D.ρ) / (D.N : ℝ) := by
      rw [scalarSpeed, fieldSpeed, incidentVariance, oldTime, hβD, s.size]
      have hN : (↑(s.m + 1) : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hCalc]
    have hρ : 0 < 1 - D.ρ := sub_pos.mpr s.time.2
    have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
    have hβ0 : 0 ≤ β ^ 2 := sq_nonneg β
    linarith [div_nonneg (mul_nonneg hβ0 hρ.le) hN.le]
  have hθsq : θ ^ 2 ≤ β ^ 2 := by
    dsimp [θ]
    rw [Real.sq_sqrt clock.2.2.1.le]
    exact hDle
  have hθle : θ ≤ β := (Real.sqrt_le_iff).mpr ⟨(zero_lt_one.trans hβ).le, hDle⟩
  have hθIoc : θ ∈ Ioc 0 β := ⟨hθpos, hθle⟩
  have hφstrict : StrictMono φ := by
    exact (CompactRow.trialVarianceClock_properties D clock).2.1
  have hφ : Monotone φ := hφstrict.monotone
  have hUord : (U.retimeClocks φ).orderedForks := U.ordered_retime hφstrict hShape.order
  have hForward : U.forward 0 := Sites.forward 0 U (Deletion.from_strict hShape.order)
  have hLabels : U.labels = (active r.A).val := hShape.names
  have hne : cubeLeft ≠ cubeRight := by decide
  have hMoment := m_pair_selected Q D.profile.val cubeLeft cubeRight hne b hJ
    U hForward hLabels
  rw [hRate, hClock] at hMoment
  let S' := S.retimeClocks φ
  let B' := B.retimeClocks φ
  let C' := C.retimeClocks φ
  let q' := φ z
  have hFork' : U.retimeClocks φ = S'.plug (cubeFork q' B' C') := by
    calc
      U.retimeClocks φ = (S.plug (cubeFork z B C)).retimeClocks φ := by
        change (r.tree σ).retimeClocks φ = _
        rw [hFork]
      _ = (S.retimeClocks φ).plug ((cubeFork z B C).retimeClocks φ) := Spine.retime_plug φ S _
      _ = S'.plug (cubeFork q' B' C') := by rfl
  have hStrict : (S'.plug (cubeFork q' B' C')).orderedForks := by
    rw [← hFork']
    exact hUord
  have hOrdered := Deletion.from_strict hStrict
  obtain ⟨hSpine, hForkOrdered⟩ := S'.ordered_plug_split 0 (cubeFork q' B' C') hOrdered
  have hcut : S'.cut 0 ≤ q' := hForkOrdered.1
  have hBsize : B'.size ≤ 18 := by
    have hBsub : B.size ≤ (cubeFork z B C).size := by
      simp [cubeFork, CompactTree.size, CompactForest.size]
      omega
    have hBtree : B.size ≤ U.size := by
      rw [show U = S.plug (cubeFork z B C) by simpa [U] using hFork]
      exact hBsub.trans (S.size_le_plug _)
    simpa [B'] using hBtree.trans hShape.size
  have hCsize : C'.size ≤ 18 := by
    have hCsub : C.size ≤ (cubeFork z B C).size := by
      simp [cubeFork, CompactTree.size, CompactForest.size]
      omega
    have hCtree : C.size ≤ U.size := by
      rw [show U = S.plug (cubeFork z B C) by simpa [U] using hFork]
      exact hCsub.trans (S.size_le_plug _)
    simpa [C'] using hCtree.trans hShape.size
  have hBodd' : cubeOdd B' (siteMask cubeLeft cubeRight b J) := by
    unfold cubeOdd at hBodd ⊢
    simpa only [B', SKSharp.UpperFlank.selectTreeMarks_labels, CompactTree.retime_labels] using hBodd
  have hCodd' : cubeOdd C' (siteMask cubeLeft cubeRight b J) := by
    unfold cubeOdd at hCodd ⊢
    simpa only [C', SKSharp.UpperFlank.selectTreeMarks_labels, CompactTree.retime_labels] using hCodd
  have hBbranch : ∀ y, |maskedScalarTree θ ν q' (siteMask cubeLeft cubeRight b J) B' y| ≤
      scalarTreeSlopeCap β 18 * |y| := by
    intro y
    exact hBranch θ hθIoc ν q' (siteMask cubeLeft cubeRight b J) B' hBsize hBodd' y
  have hCbranch : ∀ y, |maskedScalarTree θ ν q' (siteMask cubeLeft cubeRight b J) C' y| ≤
      scalarTreeSlopeCap β 18 * |y| := by
    intro y
    exact hBranch θ hθIoc ν q' (siteMask cubeLeft cubeRight b J) C' hCsize hCodd' y
  have hOddBound := cubic_maskedFork_bound β θ hθpos.ne' hθsq ν S' hSpine q' hcut B' C'
    (siteMask cubeLeft cubeRight b J) hBbranch hCbranch
  have hMoment' : Q.m D.profile.val (pair cubeLeft cubeRight) b J U =
      scalarSelected θ ν (siteMask cubeLeft cubeRight b J) (U.retimeClocks φ) := by
    simpa [θ, ν, φ, imageProfile] using hMoment
  change |Q.m D.profile.val (pair cubeLeft cubeRight) b J U| ≤ _
  rw [hMoment']
  rw [hFork']
  calc
    |scalarSelected θ ν (siteMask cubeLeft cubeRight b J) (S'.plug (cubeFork q' B' C'))|
        ≤ cubeOddCap β * (q' : ℝ) := hOddBound
    _ = cubeOddCap β * (varianceMap D z : ℝ) := by rfl

end SKSharp.EarlyLong.Proofs
