module
public import SX.Long.Statements.SpineFresh
import ShortMixedAnchorStable
import ShortMixedForkMean
import ShortMixedPrefixTrim
import KCompactClockGate
import KSpineOutsideTrim
import PlacementSeparate
import SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.Main

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

namespace SKSharp.Long.Proofs
noncomputable section
open SKSharp.Long.Spine Heat Heat.CompactShape Heat.CompactTree Heat.MarkedNames
open Heat.Placement Thermal UpperFlank
open Heat.Sites (anchorPredictor anchorPredictor_bound anchorPredictor_measurable markedFluctuation atPair)

set_option maxHeartbeats 800000
set_option maxRecDepth 2500

private abbrev anchor : N := .inl left
private abbrev firstMark : N := mark 0 false
private abbrev secondMark : N := mark 0 true

private def pairTest (D : Trial) (y : Level) (a : Assignment (Configuration D.N) pairOnly) : ℝ :=
  centeredDrawOverlap D y (readAssignment a firstMark, readAssignment a secondMark)

private def nativeTest (d : Row) (b : Mode) (z : LongList)
    (ω : AnisotropicDisorderBrownianSample d.D.N) : ℝ :=
  test d b z (anchorPredictor d.D d.ht.1 z.2 ω) (anchorPredictor d.D d.ht.1 z.1 ω) -
    (if b then 0 else clipMeanAt d.D d.H z.2)

private def pathTest (d : Row) (b : Mode) (z : LongList) (ω : Sample d.D) : ℝ :=
  test d b z (centeredSelf d.D z.2 ω) (centeredSelf d.D z.1 ω)

private def testBound (d : Row) (z : LongList) : ℝ :=
  |d.H| * (4 + |d.B|) + 3 * |clipMeanAt d.D d.H z.2| + |d.H|

private theorem abs_clip_le_abs_bound (c x : ℝ) : |SKUpper.clip c x| ≤ |c| := by
  apply abs_le.mpr
  constructor
  · exact (neg_le_neg (le_abs_self c)).trans (le_max_left _ _)
  · exact max_le (neg_le_abs c) ((min_le_left _ _).trans (le_abs_self c))

private theorem test_eval_bound (d : Row) (b : Mode) (z : LongList) {x y : ℝ}
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    |test d b z x y| ≤ testBound d z - |clipMeanAt d.D d.H z.2| := by
  cases b
  · simp only [test, Bool.false_eq_true, ite_false, testBound]
    exact (abs_clip_le_abs_bound _ _).trans (by
      have h := mul_nonneg (abs_nonneg d.H) (show 0 ≤ 4 + |d.B| by positivity)
      linarith [abs_nonneg (clipMeanAt d.D d.H z.2)])
  · simp only [test, ite_true]
    have hxy : |2 * |x| + d.B| ≤ 4 + |d.B| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_abs]
      linarith
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ : |SKUpper.clip d.H x| * |SKUpper.clip (2 * |x| + d.B) y| ≤
        |d.H| * (4 + |d.B|) :=
      mul_le_mul (abs_clip_le_abs_bound _ _) ((abs_clip_le_abs_bound _ _).trans hxy)
        (abs_nonneg _) (abs_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_left hy (abs_nonneg (clipMeanAt d.D d.H z.2))
    refine (add_le_add h₁ h₂).trans ?_
    unfold testBound
    linarith [abs_nonneg (clipMeanAt d.D d.H z.2), abs_nonneg d.H]

private theorem nativeTest_bound (d : Row) (b : Mode) (z : LongList) (ω) :
    ‖nativeTest d b z ω‖ ≤ testBound d z := by
  have h₁ := anchorPredictor_bound d.D d.ht.1 z.2 ω
  have h₂ := anchorPredictor_bound d.D d.ht.1 z.1 ω
  rw [Real.norm_eq_abs] at h₁ h₂ ⊢
  unfold nativeTest
  refine (abs_sub _ _).trans ?_
  have h := test_eval_bound d b z h₁ h₂
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_zero] <;>
    linarith [abs_nonneg (clipMeanAt d.D d.H z.2)]

private theorem nativeTest_measurable (d : Row) (b : Mode) (z : LongList) :
    Measurable (nativeTest d b z) := by
  have h₁ := anchorPredictor_measurable d.D d.ht.1 z.2
  have h₂ := anchorPredictor_measurable d.D d.ht.1 z.1
  unfold nativeTest test
  cases b <;> simp only [ Bool.false_eq_true, ite_false, ite_true, SKUpper.clip]
  · exact (measurable_const.max (measurable_const.min h₁)).sub_const _
  · have hR := (h₁.abs.const_mul (2 : ℝ)).add_const d.B
    exact (((measurable_const.max (measurable_const.min h₁)).mul
      (hR.neg.max (hR.min h₂))).sub (h₂.const_mul _)).sub_const _

private theorem pathTest_measurable (d : Row) (b : Mode) (z : LongList) :
    Measurable (pathTest d b z) := by
  let D := d.D
  have hm (p : Level) : Measurable (fun ω : Sample D => centeredSelf D p ω) :=
    (measurable_vectorSelfOverlap _ _ _ _ p).sub_const _
  unfold pathTest test
  cases b <;> simp only [ Bool.false_eq_true, ite_false, ite_true, SKUpper.clip]
  · exact measurable_const.max (measurable_const.min (hm z.2))
  · have hR := ((hm z.2).abs.const_mul (2 : ℝ)).add_const d.B
    exact ((measurable_const.max (measurable_const.min (hm z.2))).mul
      (hR.neg.max (hR.min (hm z.1)))).sub ((hm z.1).const_mul _)

private theorem pathTest_memLp (d : Row) (b : Mode) (z : LongList) :
    MemLp (fun ω : Path.Point d.D => pathTest d b z ω) 2 (Path.law d.D) := by
  let D := d.D
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hm : Measurable (fun ω : Path.Point D => pathTest d b z ω) :=
    (pathTest_measurable d b z).comp (Path.measurable_sample D)
  apply MemLp.of_bound hm.aestronglyMeasurable (testBound d z)
  exact .of_forall fun ω => (Real.norm_eq_abs _).trans_le <|
    (test_eval_bound d b z ((Path.centeredSelf_bound D z.2 ω).trans (by norm_num))
      ((Path.centeredSelf_bound D z.1 ω).trans (by norm_num))).trans (sub_le_self _ (abs_nonneg _))

private theorem projection_pair {Ω : Type} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {F B : Ω → ℝ}
    (hF : MemLp F 2 μ) (hB : MemLp B 2 μ) :
    (∫ ω, F ω * μ[B | m] ω ∂μ) = ∫ ω, μ[F | m] ω * B ω ∂μ := by
  have hFi := hF.integrable (by norm_num)
  have hBi := hB.integrable (by norm_num)
  have h₁ : (∫ ω, F ω * μ[B | m] ω ∂μ) = ∫ ω, μ[F | m] ω * μ[B | m] ω ∂μ := by
    exact (integral_condExp hm (f := F * μ[B | m])).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
        (hF.integrable_mul (hB.condExp (by norm_num))) hFi))
  have h₂ : (∫ ω, μ[F | m] ω * B ω ∂μ) = ∫ ω, μ[F | m] ω * μ[B | m] ω ∂μ := by
    exact (integral_condExp hm (f := μ[F | m] * B)).symm.trans
      (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        ((hF.condExp (by norm_num)).integrable_mul hB) hBi))
  exact h₁.trans h₂.symm

private theorem mean_centered (D : Trial) (y : Level) :
    (∫ ω : Path.Point D, centeredSelf D y ω ∂Path.law D) = 0 := by
  exact (Energy.integral_measure_completion (physicalLaw D) (centeredSelf D y)
    ((measurable_vectorSelfOverlap _ _ _ _ y).sub_const _)).trans
    (SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.c_mean D y)

private theorem covariance_projection (d : Row) (b : Mode) (z : LongList) (p y : Level) :
    let μ := Path.law d.D
    let c := if b then 0 else clipMeanAt d.D d.H z.2
    let B := fun ω : Path.Point d.D => centeredSelf d.D y ω
    (∫ ω : Path.Point d.D, (pathTest d b z ω - c) * μ[B | Path.past d.D p] ω ∂μ) =
      ∫ ω, μ[longCenteredTest d.D (test d b) z | Path.past d.D p] ω * B ω ∂μ := by
  intro μ c B
  let D := d.D
  let m := Path.past D p
  let F := fun ω : Path.Point D => pathTest d b z ω
  have hN : 2 ≤ D.N := by rw [show D.N = d.m + 1 from d.size]; have := d.hm; omega
  have hm := Path.pastLe hN d.ht.1 p
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (physicalLaw D).completion)
  have hF : MemLp F 2 μ := pathTest_memLp d b z
  have hB : MemLp B 2 μ := centeredSelf_memLp D y 2
  have hZ : MemLp (μ[B | m]) 2 μ := hB.condExp (by norm_num)
  have hB₀ : (∫ ω, μ[B | m] ω ∂μ) = 0 := (integral_condExp hm).trans (mean_centered D y)
  have he (k : ℝ) :
      (∫ ω, (F ω - k) * μ[B | m] ω ∂μ) = ∫ ω, F ω * μ[B | m] ω ∂μ := by
    let K : Path.Point D → ℝ := μ[B | m]
    change (∫ ω, (F ω - k) * K ω ∂μ) = ∫ ω, F ω * K ω ∂μ
    simp only [sub_mul]
    have hFK : Integrable (fun ω => F ω * K ω) μ := hF.integrable_mul hZ
    have hkK : Integrable (fun ω => k * K ω) μ := (hZ.integrable (by norm_num)).const_mul k
    rw [integral_sub hFK hkK, integral_const_mul, show (∫ ω, K ω ∂μ) = 0 from hB₀,
      mul_zero, sub_zero]
  change (∫ ω, (F ω - c) * μ[B | m] ω ∂μ) =
    ∫ ω, μ[F - fun _ => ∫ u, F u ∂μ | m] ω * B ω ∂μ
  rw [he c, ← he (∫ u, F u ∂μ)]
  let G : Path.Point D → ℝ := F - fun _ => ∫ u, F u ∂μ
  have hG : MemLp G 2 μ := hF.sub (memLp_const _)
  exact @projection_pair (Path.Point d.D)
    (@NullMeasurableSpace.instMeasurableSpace (Sample d.D) inferInstance (physicalLaw d.D))
    μ inferInstance m hm G B hG hB

private theorem covariance_unprojected (d : Row) (z : LongList) {p : Level} (hp : z.2 ≤ p) (y : Level) :
    (∫ ω : Path.Point d.D,
      (Path.law d.D)[longCenteredTest d.D (test d false) z | Path.past d.D p] ω *
        centeredSelf d.D y ω ∂Path.law d.D) =
      ∫ ω : Path.Point d.D, longCenteredTest d.D (test d false) z ω *
        centeredSelf d.D y ω ∂Path.law d.D := by
  let D := d.D
  let F := longCenteredTest D (test d false) z
  have hN : 2 ≤ D.N := by rw [show D.N = d.m + 1 from d.size]; have := d.hm; omega
  let _ : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hM := ((centeredSelf_adapted hN d.ht.1 z.2).measurable.mono (Path.pastMono D hp) le_rfl)
  have hF : StronglyMeasurable[Path.past D p] F := by
    unfold F longCenteredTest test SKUpper.clip
    simp only [Bool.false_eq_true, ite_false]
    exact ((measurable_const.max (measurable_const.min hM)).sub_const _).stronglyMeasurable
  have hFi : MemLp F 2 (Path.law D) := (pathTest_memLp d false z).sub (memLp_const _)
  rw [condExp_of_stronglyMeasurable (Path.pastLe hN d.ht.1 p) hF (hFi.integrable (by norm_num))]

private theorem native_covariance (d : Row) (b : Mode) (z : LongList) {p y : Level} (hpy : p ≤ y) :
    (∫ ω, nativeTest d b z ω.1 *
      nativePairFuture d.D d.ht.1 p y (centeredDrawOverlap d.D y) (trialState d.D d.ht.1 p ω)
      ∂trialNativeLaw d.D d.ht.1) =
    ∫ ω : Path.Point d.D,
      (Path.law d.D)[longCenteredTest d.D (test d b) z | Path.past d.D p] ω *
        centeredSelf d.D y ω ∂Path.law d.D := by
  let D := d.D
  let ν := trialNativeLaw D d.ht.1
  let μ := physicalLaw D
  let C := standardSKMarkedCompression (n := D.N)
  have hC : MeasurePreserving C ν μ :=
    ⟨measurable_standardSKMarkedCompression, trialNativeLaw_compression D d.ht.1⟩
  let F := fun ω : Sample D => pathTest d b z ω - (if b then 0 else clipMeanAt D d.H z.2)
  let B := fun ω : Path.Point D => centeredSelf D y ω
  let Z := (Path.law D)[B | Path.past D p]
  have hN : 2 ≤ D.N := by rw [show D.N = d.m + 1 from d.size]; have := d.hm; omega
  have hZ : Measurable Z :=
    stronglyMeasurable_condExp.measurable.mono (Path.pastLe hN d.ht.1 p) le_rfl
  have hG : NullMeasurable (fun ω : Sample D => F ω * Z ω) μ :=
    (((pathTest_measurable d b z).sub_const _).comp (Path.measurable_sample D) |>.mul hZ)
  have ha : AEStronglyMeasurable (fun ω : Sample D => F ω * Z ω) μ :=
    aestronglyMeasurable_iff_nullMeasurable_separable.mpr
      ⟨hG, univ, .of_separableSpace univ, .of_forall (fun _ => mem_univ _)⟩
  obtain ⟨G, hGm, hGe⟩ := ha
  have hP := nativePairFuture_projection D hN d.ht.1 hpy (centeredDrawOverlap D y)
  have hEq : (Path.law D)[pathPairRead D y (centeredDrawOverlap D y) | Path.past D p] =ᵐ[Path.law D] Z :=
    condExp_congr_ae (pathPairRead_centered D d.ht.1 y)
  have hEq' : ∀ᵐ ω ∂ν, (Path.law D)[pathPairRead D y (centeredDrawOverlap D y) | Path.past D p]
      (C ω) = Z (C ω) := hC.quasiMeasurePreserving.ae
      (show ∀ᵐ ω : Sample D ∂μ, _ from hEq)
  calc
    _ = ∫ ω : Sample D, G ω ∂μ := by
      rw [← hC.map_eq, integral_map hC.measurable.aemeasurable hGm.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [hP, hEq', hC.quasiMeasurePreserving.ae hGe,
        nativeForkPredictor_ae D d.ht.1 z.2, nativeForkPredictor_ae D d.ht.1 z.1] with ω hp he hg h₂ h₁
      change nativeTest d b z ω.1 * nativePairFuture D d.ht.1 p y (centeredDrawOverlap D y)
        (trialState D d.ht.1 p ω) = G (C ω)
      rw [hp, he, ← hg]
      change anchorPredictor d.D d.ht.1 z.2 ω.1 = centeredSelf d.D z.2 (C ω) at h₂
      change anchorPredictor d.D d.ht.1 z.1 ω.1 = centeredSelf d.D z.1 (C ω) at h₁
      simp only [nativeTest, h₂, h₁, F, pathTest]
      rfl
    _ = ∫ ω : Path.Point D, F ω * Z ω ∂Path.law D := by
      refine (Energy.integral_measure_completion μ G hGm.measurable).symm.trans ?_
      exact integral_congr_ae (show ∀ᵐ ω : Path.Point D ∂Path.law D, _ from hGe.symm)
    _ = _ := covariance_projection d b z p y

open Multiset

private def pairTree (y : Level) : Tree := Heat.Spine.pairSlot y firstMark secondMark
private def anchorStem (p y : Level) : Heat.Spine N :=
  .fork p (.cons (pairTree y) .nil) .hole .nil
private def sideTree (p y : Level) : Tree := (anchorStem p y).plug (twig anchor)

private theorem marked_names_distinct :
    firstMark ≠ secondMark ∧ firstMark ≠ anchor ∧ secondMark ≠ anchor := by
  simp [firstMark, secondMark, anchor, mark]

private theorem sideTree_labels (p y : Level) :
    (sideTree p y).labels = firstMark ::ₘ secondMark ::ₘ anchor ::ₘ 0 := by
  simp [sideTree, anchorStem, pairTree, Heat.Spine.two, Heat.Spine.plug, twig, labels,
    forestLabels, CompactForest.append, cons_add]

section
local instance : DecidableEq N := fun _ _ => Classical.propDecidable _

private theorem side_anchored_read (d : Row) (b : Mode) (z : LongList) (p y : Level) :
    (sideTree p y).anchoredNamed (trialCompleted d.D d.ht.1) d.D.profile.val d.D.s
      anchor pairOnly (pairTest d.D y) (nativeTest d b z) =
    ∫ ω, nativeTest d b z ω.1 *
      nativePairFuture d.D d.ht.1 p y (centeredDrawOverlap d.D y) (trialState d.D d.ht.1 p ω)
      ∂trialNativeLaw d.D d.ht.1 := by
  classical
  let D := d.D
  let A := trialCompleted D d.ht.1
  let μ := D.profile.val
  let ν := trialNativeLaw D d.ht.1
  let S := anchorStem p y
  let W := nativeTest d b z
  let J := pairTest D y
  let I := (shapeOf (pairTree y)).1
  let q := (shapeOf (pairTree y)).2
  let H (a : Assignment (Configuration D.N) pairOnly) := indicatorObs (fun _ _ => 1) pairOnly a
  let state := trialState D d.ht.1 p
  let K := kernel A μ p I q
  have hxy := marked_names_distinct.1
  have hxa := marked_names_distinct.2.1
  have hya := marked_names_distinct.2.2
  have hA : anchor ∈ (anchor ::ₘ (0 : Multiset N)) := mem_cons_self _ _
  have hn : (sideTree p y).labels.Nodup := by
    rw [sideTree_labels]
    simp [hxy, hxa, hya]
  have hFocus := S.focus_plug anchor (anchor ::ₘ 0) hA
    (S.omitsOutside_of_plug_nodup (.leaf (anchor ::ₘ 0)) hn hA)
  have hW := nativeTest_measurable d b z
  let _ : IsMarkovKernel K := kernel_markov A μ p I q
  let _ := outcomeSingleton (S := Configuration D.N) I
  have hf (a : Assignment (Configuration D.N) pairOnly) :
      (S.anchoredTensor A μ D.s (anchor ::ₘ 0) (H a) W) =
        ∫ ω, W ω.1 * conditionalTensor A μ (H a) p (pairTree y) (state ω) ∂ν := by
    have ha : anchor ∉ pairOnly := by simp [pairOnly, hxa.symm, hya.symm]
    have hHa : ∀ v, H a anchor v = 1 := by intro v; simp [H, indicatorObs, ha]
    unfold Heat.Spine.anchoredTensor
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [S, anchorStem, Heat.Spine.nativeWeight, conditionalForestTensor, map_cons, map_zero,
      prod_cons, Multiset.prod_zero, hHa, one_mul, mul_one]
    rfl
  have hi (a : Assignment (Configuration D.N) pairOnly) :
      Integrable (fun ω : NativeMarkedSample D =>
        J a * (W ω.1 * conditionalTensor A μ (H a) p (pairTree y) (state ω))) ν := by
    obtain ⟨hM, B, hB, hBound⟩ := conditionalTensor_data A μ (H a) p (pairTree y)
    apply Integrable.of_bound (((hW.comp measurable_fst).mul
      (hM.comp (trialState_measurable D d.ht.1 p))).const_mul (J a)).aestronglyMeasurable
      (‖J a‖ * (testBound d z * B))
    exact .of_forall fun ω => by
      change ‖J a * (W ω.1 * conditionalTensor A μ (H a) p (pairTree y) (state ω))‖ ≤ _
      simp only [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (nativeTest_bound d b z ω.1) (hBound (state ω)) (norm_nonneg _)
          ((norm_nonneg _).trans (nativeTest_bound d b z ω.1))) (norm_nonneg _)
  have hI : shapeLabels I = firstMark ::ₘ secondMark ::ₘ 0 := rfl
  have hx : firstMark ∈ pairOnly := by simp [pairOnly]
  have hy : secondMark ∈ pairOnly := by simp [pairOnly]
  have hCount (x : N) (hx : x ∈ pairOnly) : (shapeLabels I).count x = 1 := by
    simp only [pairOnly, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hI, hxy, hxy.symm]
  have hCond (a : Assignment (Configuration D.N) pairOnly) (v) :
      conditionalTensor A μ (H a) p (pairTree y) v = ∫ σ, tensor (H a) I σ ∂K v := by
    have he := conditionalTensor_eq A μ (H a) p I q v
    simpa only [I, q, realize_shapeOf] using he
  have hInner (v) : (∫ σ, J (readNames pairOnly I σ) ∂K v) =
      nativePairFuture D d.ht.1 p y (centeredDrawOverlap D y) v := by
    let P : CompactForestShape N :=
      .cons (.leaf (firstMark ::ₘ 0)) (.cons (.leaf (secondMark ::ₘ 0)) .nil)
    let c : forestClocks P := ((), ((), ()))
    let L := forestKernel A μ y P c
    let _ : IsMarkovKernel L := forestKernel_markov A μ y P c
    have hR (σ : ForestOutcome (Configuration D.N) P) :
        J (readNames pairOnly (.fork P) σ) = forkPairTest D y P firstMark secondMark σ := by
      unfold J pairTest forkPairTest
      rw [read_mem _ hx, read_mem _ hy]
    change (∫ σ : ForestOutcome (Configuration D.N) P, J (readNames pairOnly (.fork P) σ)
      ∂(L ∘ₖ nativeAdvance D d.ht.1 p y) v) = _
    simp_rw [hR]
    rw [Kernel.integral_comp Integrable.of_finite]
    refine integral_congr_ae (.of_forall fun v' => ?_)
    have hSep : separatesPair firstMark secondMark P := by
      simp [P, separatesPair, shapeLabels, hxy, hxy.symm]
    exact forkPairTest_integral D d.ht.1 y P c (by trivial) firstMark secondMark hSep
      (by simp [P, forestShapeLabels, shapeLabels, hxy])
      (by simp [P, forestShapeLabels, shapeLabels, hxy.symm]) v'
  change (S.plug (.leaf (anchor ::ₘ 0))).anchoredNamed A μ D.s anchor pairOnly J W = _
  rw [CompactTree.anchoredNamed, hFocus, Option.elim_some, Heat.Spine.anchoredNamed]
  simp_rw [show indicatorObs (fun (_ : N) (_ : Configuration D.N) => 1) pairOnly = H from rfl, hf,
    ← integral_const_mul]
  rw [← integral_finsetSum _ (fun a _ => hi a)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  change (∑ a, J a * (W ω.1 * conditionalTensor A μ (H a) p (pairTree y) (state ω))) =
    W ω.1 * nativePairFuture D d.ht.1 p y (centeredDrawOverlap D y) (state ω)
  simp_rw [mul_left_comm (J _) (W _), hCond]
  rw [← Finset.mul_sum, joint_integral pairOnly J I (K (state ω)) hCount, hInner]

end

mutual
  private theorem trimmed_reduced {X : Type} (keep : X → Prop) (T : CompactTree X) :
      (T.trimKeep keep).elim True Reduced := by
    cases T with
    | leaf A =>
      simp only [CompactTree.trimKeep]
      split
      · trivial
      · exact ‹A.filter keep ≠ 0›
    | fork p P =>
      have h := trimmed_forest_reduced keep P
      rw [CompactTree.trimKeep]
      cases he : P.trimKeep keep with
      | nil => trivial
      | cons U V =>
        rw [he] at h
        cases V with
        | nil => exact h.1
        | cons V R => exact ⟨by simp only [CompactForest.length]; omega, h⟩
  termination_by structural T

  private theorem trimmed_forest_reduced {X : Type} (keep : X → Prop) (P : CompactForest X) :
      ReducedForest (P.trimKeep keep) := by
    cases P with
    | nil => trivial
    | cons U P =>
      have h := trimmed_reduced keep U
      rw [CompactForest.trimKeep]
      cases he : U.trimKeep keep with
      | none => exact trimmed_forest_reduced keep P
      | some V =>
        rw [he] at h
        exact ⟨h, trimmed_forest_reduced keep P⟩
  termination_by structural P
end

private theorem reduced_forest_eq_nil {X : Type} (P : CompactForest X)
    (hP : ReducedForest P) (h : forestLabels P = 0) : P = .nil := by
  cases P with
  | nil => rfl
  | cons T P =>
    have hc := congrArg Multiset.card h
    simp only [forestLabels, Multiset.card_add, Multiset.card_zero] at hc
    exact False.elim (reduced_labels_ne_zero hP.1 (Multiset.card_eq_zero.mp (by omega)))

private theorem trimmed_child_mem {X : Type} (keep : X → Prop) (P : CompactForest X)
    {U V : CompactTree X} (hU : U ∈ P.trees) (hV : U.trimKeep keep = some V) :
    V ∈ (P.trimKeep keep).trees := by
  induction P using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => exact False.elim (List.not_mem_nil hU)
  | cons T P _ ih =>
    rw [CompactForest.trees, List.mem_cons] at hU
    rcases hU with rfl | hU
    · simp [CompactForest.trimKeep, hV, CompactForest.trees]
    · have h := ih hU
      rw [CompactForest.trimKeep]
      cases T.trimKeep keep with
      | none => exact h
      | some W => exact List.mem_cons_of_mem _ h

private theorem forest_two_of_mem {X : Type} {U V : CompactTree X} (P : CompactForest X)
    (h : P.length ≤ 2) (hu : U ∈ P.trees) (hv : V ∈ P.trees) (hne : U ≠ V) :
    P = .cons U (.cons V .nil) ∨ P = .cons V (.cons U .nil) := by
  cases P with
  | nil => exact False.elim (List.not_mem_nil hu)
  | cons T P =>
    cases P with
    | nil =>
      simp only [CompactForest.trees, List.mem_singleton] at hu hv
      exact False.elim (hne (hu.trans hv.symm))
    | cons S P =>
      have he : P = .nil := by
        cases P with
        | nil => rfl
        | cons W R => simp only [CompactForest.length] at h; omega
      subst P
      simp only [CompactForest.trees, List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl
      · exact .inl (by rw [hv.resolve_left hne.symm])
      · exact .inr (by rw [hv.resolve_right hne.symm])

private theorem trimmed_stem {X : Type} (keep : X → Prop) (S : Heat.Spine X)
    (h : ((S.trimSide keep).labels).card ≤ 1) :
    S.trimSide keep = .hole ∨
      ∃ w x, w ∈ stem S ∧
        (S.trimSide keep = .fork w (.cons (twig x) .nil) .hole .nil ∨
          S.trimSide keep = .fork w .nil .hole (.cons (twig x) .nil)) := by
  induction S with
  | hole => exact .inl rfl
  | fork w L S R ih =>
    let U := L.trimKeep keep
    let V := R.trimKeep keep
    have hU : ReducedForest U := trimmed_forest_reduced keep L
    have hV : ReducedForest V := trimmed_forest_reduced keep R
    by_cases he : U = .nil ∧ V = .nil
    · have he' : (Heat.Spine.fork w L S R).trimSide keep = S.trimSide keep := by
        rw [Heat.Spine.trimSide, ite_eq_left he]
      rw [he'] at h ⊢
      rcases ih h with hs | ⟨t, x, ht, hx⟩
      · exact .inl hs
      · exact .inr ⟨t, x, Set.mem_insert_of_mem _ ht, hx⟩
    · have he' : (Heat.Spine.fork w L S R).trimSide keep = .fork w U (S.trimSide keep) V := by
        rw [Heat.Spine.trimSide, ite_eq_right he]
      rw [he'] at h ⊢
      simp only [Heat.Spine.labels, Multiset.card_add] at h
      have hToo : ¬(forestLabels U).card = 0 ∨ ¬(forestLabels V).card = 0 := by
        apply not_and_or.mp
        exact fun h₀ => he ⟨reduced_forest_eq_nil U hU (Multiset.card_eq_zero.mp h₀.1),
          reduced_forest_eq_nil V hV (Multiset.card_eq_zero.mp h₀.2)⟩
      have hSZ : ((S.trimSide keep).labels).card = 0 := by omega
      have hS : S.trimSide keep = .hole := by
        rcases ih (by omega) with hs | ⟨t, x, ht, hs | hs⟩
        · exact hs
        · simp [hs, Heat.Spine.labels, twig, forestLabels, labels] at hSZ
        · simp [hs, Heat.Spine.labels, twig, forestLabels, labels] at hSZ
      rcases hToo with hl | hr
      · have hl' : (forestLabels U).card = 1 := by omega
        have hr' : (forestLabels V).card = 0 := by omega
        obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hl'
        rw [hS, Heat.Spine.forest_one U hU hx, reduced_forest_eq_nil V hV (Multiset.card_eq_zero.mp hr')]
        exact .inr ⟨w, x, Set.mem_insert .., .inl rfl⟩
      · have hl' : (forestLabels U).card = 0 := by omega
        have hr' : (forestLabels V).card = 1 := by omega
        obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp hr'
        rw [hS, Heat.Spine.forest_one V hV hx, reduced_forest_eq_nil U hU (Multiset.card_eq_zero.mp hl')]
        exact .inr ⟨w, x, Set.mem_insert .., .inr rfl⟩

private def retain (x : N) : Prop := x = firstMark ∨ x = secondMark ∨ x = anchor

private theorem pairOnly_retained (x : N) (hx : x ∈ pairOnly) : retain x := by
  simp only [pairOnly, Finset.mem_insert, Finset.mem_singleton] at hx
  exact hx.elim Or.inl (Or.inr ∘ Or.inl)

private theorem trim_to_one {X : Type} (keep : X → Prop) (T : CompactTree X) (hn : T.labels.Nodup)
    (x : X) (hx : x ∈ T.labels) (hk : keep x) (h : ∀ z ∈ T.labels, keep z → z = x) :
    T.trimKeep keep = some (twig x) := by
  obtain ⟨U, hU⟩ := Heat.Spine.trim_some_of_mem T keep hx hk
  have hd := trimmed_reduced keep T
  rw [hU] at hd
  have hl := T.trimKeep_labels keep
  rw [hU, Option.elim_some] at hl
  have he : U.labels = {x} := by
    rw [hl]
    apply (Multiset.Nodup.ext (hn.filter _) (Multiset.nodup_singleton x)).mpr
    intro v
    simp only [Multiset.mem_filter, Multiset.mem_singleton]
    exact ⟨fun hv => h v hv.1 hv.2, fun hv => hv.symm ▸ ⟨hx, hk⟩⟩
  rw [hU, reduced_singleton hd x he]

private theorem stem_mem_outer_slots {X : Type} (S : Heat.Spine X) {w : Level}
    (hw : w ∈ stem S) : w ∈ Heat.Placement.outerSlots S := by
  induction S with
  | hole => exact False.elim hw
  | fork p L S R ih =>
    rcases Set.mem_insert_iff.mp hw with rfl | h
    · exact mem_cons_self _ _
    · exact mem_cons_of_mem (mem_add.mpr (.inr (mem_add.mpr (.inl (ih h)))))

private theorem trim_off_path (T : Tree) (hn : T.labels.Nodup)
    (hclocks : (T.windowForks univ).Nodup)
    (hx : firstMark ∈ T.labels) (hy : secondMark ∈ T.labels) (ha : anchor ∈ T.labels)
    (hs : ¬T.shareLeaf firstMark secondMark)
    (hoff : ∀ b : Bool, T.sharedLevel (mark 0 b) anchor ≠ T.sharedLevel firstMark secondMark) :
    ∃ (w : Level) (U : Tree), T.trimKeep retain = some U ∧
      Rearranged U (sideTree w (T.sharedLevel firstMark secondMark)) ∧
      w ∈ T.forkNodes ∧ w ≠ T.sharedLevel firstMark secondMark ∧
      (∀ σ : Times, (U.retimeClocks σ).forward 0 → σ w ≤ σ (T.sharedLevel firstMark secondMark)) := by
  obtain ⟨S, p, P, A, B, hT, hA, hB, hAB, hxA, hyB, hSplit⟩ := T.splitPair_fork hn hx hy hs
  let V : Tree := .fork p P
  have hT' : T = S.plug V := hT
  have hSn : (S.labels + V.labels).Nodup := by rw [← S.plug_labels, ← hT']; exact hn
  obtain ⟨hnS, hnV, hdis⟩ := Multiset.nodup_add.mp hSn
  have hxV : firstMark ∈ V.labels := (CompactForest.label_mem_trees P _).mpr ⟨A, hA, hxA⟩
  have hyV : secondMark ∈ V.labels := (CompactForest.label_mem_trees P _).mpr ⟨B, hB, hyB⟩
  have haV : anchor ∉ V.labels := by
    intro haV
    obtain ⟨C, hC, haC⟩ := (CompactForest.label_mem_trees P anchor).mp haV
    have hn' : (S.plug V).labels.Nodup := hT' ▸ hn
    by_cases hAC : A = C
    · have hBC : B ≠ C := fun h => hAB (hAC.trans h.symm)
      apply hoff true
      rw [hSplit, hT', S.level_in_plug V hn' hyV haV]
      exact CompactForest.distinctChildren_level hnV p hB hC hBC hyB haC
    · apply hoff false
      rw [hSplit, hT', S.level_in_plug V hn' hxV haV]
      exact CompactForest.distinctChildren_level hnV p hA hC hAC hxA haC
  have haS : anchor ∈ S.labels := by
    rw [hT', S.plug_labels] at ha
    exact (mem_add.mp ha).resolve_right haV
  have hSideLabels : (S.trimSide retain).labels = {anchor} := by
    rw [S.trimSide_labels]
    apply (Multiset.Nodup.ext (hnS.filter _) (Multiset.nodup_singleton _)).mpr
    intro x
    simp only [Multiset.mem_filter, Multiset.mem_singleton]
    refine ⟨fun h => ?_, fun e => e.symm ▸ ⟨haS, Or.inr (Or.inr rfl)⟩⟩
    rcases h.2 with rfl | rfl | rfl
    · exact False.elim (Multiset.disjoint_left.mp hdis h.1 hxV)
    · exact False.elim (Multiset.disjoint_left.mp hdis h.1 hyV)
    · rfl
  have hSmall : ((S.trimSide retain).labels).card ≤ 1 := by rw [hSideLabels]; simp
  have hS :
      ∃ w, w ∈ stem S ∧
        (S.trimSide retain = .fork w (.cons (twig anchor) .nil) .hole .nil ∨
          S.trimSide retain = .fork w .nil .hole (.cons (twig anchor) .nil)) := by
    rcases trimmed_stem retain S hSmall with h | ⟨w, x, hw, h | h⟩
    · simp [h, Heat.Spine.labels] at hSideLabels
    · have he : x = anchor := by simpa [h, Heat.Spine.labels, twig, labels, forestLabels] using hSideLabels
      exact ⟨w, hw, .inl (he ▸ h)⟩
    · have he : x = anchor := by simpa [h, Heat.Spine.labels, twig, labels, forestLabels] using hSideLabels
      exact ⟨w, hw, .inr (he ▸ h)⟩
  have hCut (C : Tree) (hC : C ∈ P.trees) (x : N) (h : x ∈ C.labels) :
      x ∈ V.labels := (CompactForest.label_mem_trees P x).mpr ⟨C, hC, h⟩
  have hN (C : Tree) (hC : C ∈ P.trees) : C.labels.Nodup := by
    obtain ⟨L, R, hLR⟩ := CompactForest.locate_tree C P hC
    have hh : (forestLabels P).Nodup := hnV
    rw [hLR, Heat.Spine.append_labels, forestLabels] at hh
    exact (Multiset.nodup_add.mp (Multiset.nodup_add.mp hh).2.1).1
  have ha' (C : Tree) (hC : C ∈ P.trees) : anchor ∉ C.labels := fun h => haV (hCut C hC anchor h)
  have hyA : secondMark ∉ A.labels := fun h =>
    hAB (CompactForest.unique_label_child hnV hA hB h hyB)
  have hxB : firstMark ∉ B.labels := fun h =>
    hAB (CompactForest.unique_label_child hnV hA hB hxA h)
  have hTA := trim_to_one retain A (hN A hA) firstMark hxA (Or.inl rfl) (by
    intro x hx hk
    rcases hk with rfl | rfl | rfl
    · rfl
    · exact (hyA hx).elim
    · exact (ha' A hA hx).elim)
  have hTB := trim_to_one retain B (hN B hB) secondMark hyB (Or.inr (Or.inl rfl)) (by
    intro x hx hk
    rcases hk with rfl | rfl | rfl
    · exact (hxB hx).elim
    · rfl
    · exact (ha' B hB hx).elim)
  have hPL : forestLabels (P.trimKeep retain) = firstMark ::ₘ secondMark ::ₘ 0 := by
    rw [CompactForest.trimKeep_labels]
    have hxy := marked_names_distinct.1
    apply (Multiset.Nodup.ext (hnV.filter _) (by simp [hxy])).mpr
    intro x
    simp only [Multiset.mem_filter, mem_cons, notMem_zero, or_false]
    constructor
    · rintro ⟨hx, rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (haV hx)
    · rintro (rfl | rfl)
      · exact ⟨hxV, Or.inl rfl⟩
      · exact ⟨hyV, Or.inr (Or.inl rfl)⟩
  have hLen := reducedForest_length_le_card (trimmed_forest_reduced retain P)
  rw [hPL] at hLen
  simp only [card_cons, card_zero] at hLen
  have hTwigs : twig firstMark ≠ twig secondMark := by
    intro h
    exact marked_names_distinct.1 (by simpa [twig, labels] using congrArg labels h)
  obtain ⟨w, hw, hS⟩ := hS
  have hwF := stem_slot S V hw
  have hwP : w ≠ p := by
    rw [hT', plug_slots, Multiset.nodup_add] at hclocks
    intro he
    exact Multiset.disjoint_left.mp hclocks.2.2 (stem_mem_outer_slots S hw)
      ((V.mem_windowForks univ w).mpr ⟨mem_univ _, he.symm ▸ Finset.mem_insert_self ..⟩)
  have hPair := forest_two_of_mem (P.trimKeep retain) hLen
    (trimmed_child_mem retain P hA hTA) (trimmed_child_mem retain P hB hTB) hTwigs
  let U₀ := twig anchor
  have hRel (Q : Tree) (hQ : Rearranged Q (pairTree p)) :
      Rearranged ((S.trimSide retain).plug Q) (sideTree w p) := by
    refine (hQ.spine (S.trimSide retain)).trans ?_
    rcases hS with hS | hS
    · rw [hS]
      exact Rearranged.swap w .nil (.cons U₀ .nil) (.cons (pairTree p) .nil) .nil
    · rw [hS]; exact .refl _
  have hOrder (K : CompactForest N) (σ : Times)
      (h : (((S.trimSide retain).plug (.fork p K)).retimeClocks σ).forward 0) :
      σ w ≤ σ p := by
    rcases hS with hs | hs
    · rw [hs] at h
      exact h.2.2.1.1
    · rw [hs] at h
      exact h.2.1.1
  rw [hSplit, hT']
  rcases hPair with e | e
  · have he : V.trimKeep retain = some (pairTree p) := by
      change (.fork p P : Tree).trimKeep retain = _
      rw [CompactTree.trimKeep, e]
      rfl
    exact ⟨w, _, S.trim_side_plug retain V (pairTree p) he, hRel _ (.refl _), hwF, hwP, hOrder _⟩
  · let Q := Heat.Spine.pairSlot p secondMark firstMark
    have he : V.trimKeep retain = some Q := by
      change (.fork p P : Tree).trimKeep retain = _
      rw [CompactTree.trimKeep, e]
      rfl
    have hQ : Rearranged Q (pairTree p) :=
      Rearranged.swap p .nil (.cons (twig secondMark) .nil) (.cons (twig firstMark) .nil) .nil
    exact ⟨w, _, S.trim_side_plug retain V Q he, hRel _ hQ, hwF, hwP, hOrder _⟩

private theorem stamp_inj {i j : Fin 6} : stamp i = stamp j ↔ i = j := by
  constructor
  · intro h
    have h₁ : ((i.val : ℝ) + 1) / 8 = ((j.val : ℝ) + 1) / 8 := congrArg Subtype.val h
    have h₂ : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h₂)
  · rintro rfl
    rfl

private theorem stamp_ne_zero (j : Fin 6) : stamp j ≠ 0 := by
  intro h
  have h' : ((j.val : ℝ) + 1) / 8 = 0 := congrArg Subtype.val h
  have hp : (0 : ℝ) < (j.val : ℝ) + 1 := by positivity
  linarith

private theorem stamp_ne_one (j : Fin 6) : stamp j ≠ 1 := by
  intro h
  have h' : ((j.val : ℝ) + 1) / 8 = 1 := congrArg Subtype.val h
  have hj : (j.val : ℝ) < 6 := by exact_mod_cast j.isLt
  linarith

private theorem stamp1_ne_stamp0 : stamp 1 ≠ stamp 0 := by simp [stamp_inj]

private theorem initial_eq :
    SKSharp.Long.Spine.initial =
      .fork (stamp 0) (.cons (twig (.inl (some 0, false))) (.cons (twig (.inl (some 0, true)))
        (.cons (Heat.Spine.pairSlot (stamp 1) anchor (.inl right)) .nil))) := rfl

private theorem initial_clocks :
    SKSharp.Long.Spine.initial.windowForks univ = stamp 0 ::ₘ stamp 1 ::ₘ 0 := by
  simp [initial_eq, windowForks, CompactForest.windowForks, Heat.Spine.two, twig]

private theorem initial_nodes (q : Level) (hq : q ∈ SKSharp.Long.Spine.initial.forkNodes) :
    q = stamp 0 ∨ q = stamp 1 := by
  simpa [initial_clocks] using (SKSharp.Long.Spine.initial.mem_windowForks univ q).mpr ⟨mem_univ _, hq⟩

private theorem unused_initial : Unused 0 SKSharp.Long.Spine.initial insertions := by
  refine ⟨by simp [insertions, stamp_inj], ?_⟩
  intro x hx
  simp only [insertions, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    refine ⟨stamp_ne_zero _, fun h => ?_⟩ <;>
    rcases initial_nodes _ h with h | h <;>
    exact absurd (stamp_inj.mp h) (by decide)

private theorem panel_route {r : Rte} (hr : r ∈ panels) :
    r ∈ routes 0 insertions SKSharp.Long.Spine.initial ∧ live r := by
  simpa [panels] using hr

private theorem route_fork_ne_one {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial)
    {q : Level} (hq : q ∈ r.tree.forkNodes) : q ≠ 1 := by
  rcases (route_has_slot hr q).mp hq with hs | hi
  · have he := (freeSlots_sub hr).subset hs
    simp only [insertions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact stamp_ne_one _
  · rcases initial_nodes q hi with rfl | rfl <;> exact stamp_ne_one _

private theorem route_marked_labels {r : Rte} (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) :
    r.tree.labels.Nodup ∧ firstMark ∈ r.tree.labels ∧ secondMark ∈ r.tree.labels ∧ anchor ∈ r.tree.labels := by
  rw [route_names hr]
  simp [insertions, initial_eq, Heat.Spine.two, twig, labels, forestLabels,
    ← Multiset.cons_coe, Multiset.cons_add, mark, left, right, anchor]

private theorem live_split_ne_current {r : Rte} (hr : live r) : split r ≠ stamp 1 := by
  intro he
  have hc := hr.2
  change r.tree.sharedLevel firstMark secondMark = stamp 1 at he
  simp [Sites.mixedSplitGates, clockGateProduct, clockGateFactor, hardClockGate, hr.1, he] at hc

private theorem clockAt_ge_earlier (d : Row) {z : LongList} (hz : z.2 ≤ z.1)
    (b : Mode) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) : z.2 ≤ clockAt d b h z := by
  cases b
  · let e := trialClockEquiv d.D d.hc
    have hE (x : Level) : e x = varianceMap d.D x := congrFun (trialClockEquiv_eq d.D d.hc) x
    let a : ℝ := varianceMap d.D z.2
    let c : ℝ := varianceMap d.D z.1
    let m : ℝ := (1 - h) * a + h * c
    have hac : a ≤ c := by
      have he := (trialClockEquiv_strictMono d.D d.hc).monotone hz
      rw [hE, hE] at he
      exact he
    have h₀ : a ≤ m := by dsimp only [m]; nlinarith [mul_nonneg hh.1 (sub_nonneg.mpr hac)]
    have h₁ : m ≤ c := by dsimp only [m]; nlinarith [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hac)]
    have hm : m ∈ Icc (0 : ℝ) 1 :=
      ⟨(varianceMap d.D z.2).property.1.trans h₀, h₁.trans (varianceMap d.D z.1).property.2⟩
    change z.2 ≤ e.symm (Scalar.kernelLevel m)
    apply (trialClockEquiv_strictMono d.D d.hc).le_iff_le.mp
    change e z.2 ≤ e (e.symm (Scalar.kernelLevel m))
    rw [e.apply_symm_apply, hE]
    exact show a ≤ (Scalar.kernelLevel m : ℝ) from (congrArg Subtype.val (projIcc_of_mem zero_le_one hm)).symm ▸ h₀
  · exact hz

mutual
  private theorem forward_step {X : Type} (σ : Times) (x : X) (u a : Level)
      (T : CompactTree X) {s : Step (CompactTree X)} (hs : s ∈ steps x u a T)
      (hT : (T.retimeClocks σ).forward (σ a)) (h : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases T with
    | leaf A =>
      simp only [steps, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · trivial
      · have h' : σ u ∈ Ioc (σ a) 1 := h
        exact ⟨h'.1.le, trivial, trivial, trivial⟩
    | fork p P =>
      simp only [steps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨s, hs, rfl⟩ | rfl | rfl
      · exact ⟨hT.1, forward_forest_step σ x u p P hs hT.2 h⟩
      · exact ⟨hT.1, trivial, hT.2⟩
      · have h' : σ u ∈ Ioo (σ a) (σ p) := h
        exact ⟨h'.1.le, ⟨h'.2.le, hT.2⟩, trivial, trivial⟩
  termination_by structural T

  private theorem forward_forest_step {X : Type} (σ : Times) (x : X) (u a : Level)
      (T : CompactForest X) {s : Step (CompactForest X)} (hs : s ∈ forestSteps x u a T)
      (hT : (T.retimeClocks σ).forward (σ a)) (h : s.draw.Allows σ) :
      (s.result.retimeClocks σ).forward (σ a) := by
    cases T with
    | nil => exact False.elim (List.not_mem_nil hs)
    | cons U P =>
      simp only [forestSteps, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact ⟨forward_step σ x u a U hs hT.1 h, hT.2⟩
      · exact ⟨hT.1, forward_forest_step σ x u a P hs hT.2 h⟩
  termination_by structural T
end

private theorem forward_route {X : Type} (σ : Times) (a : Level)
    {l : List (X × Level)} {T : CompactTree X} {R : Route X}
    (hr : R ∈ routes a l T) (hT : (T.retimeClocks σ).forward (σ a)) (h : R.allowed σ) :
    (R.tree.retimeClocks σ).forward (σ a) := by
  induction l generalizing T R with
  | nil =>
    simp only [routes, List.mem_singleton] at hr
    subst R
    exact hT
  | cons v vs ih =>
    obtain ⟨x, u⟩ := v
    rw [routes] at hr
    obtain ⟨s, hs, hMem⟩ := List.mem_flatMap.mp hr
    obtain ⟨Q, hNext, hEq⟩ := List.mem_map.mp hMem
    subst R
    have hQ : Q.allowed σ := fun k hk => h k (List.mem_cons_of_mem _ hk)
    exact ih (R := Q) hNext (forward_step σ x u a T hs hT (h _ List.mem_cons_self)) hQ

private theorem nonzero_route_allowed (r : Rte) (σ : Times) (W : CompactWeights)
    (h : r.factor W σ ≠ 0) : r.allowed σ := by
  intro k hk
  by_contra hK
  have hz : k.gate W σ = 0 := by simp [Draw.gate, hK]
  exact h (List.prod_eq_zero (List.mem_map.mpr ⟨k, hk, hz⟩))

private theorem assign_order (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (y : Level) (hh : h ∈ Icc (0 : ℝ) 1) (hz : Good d z)
    (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) (hLive : live r) (hnz : SKSharp.Long.Spine.weight d b h r u z y ≠ 0) :
    (r.tree.retimeClocks (assign d b h r u z y)).forward 0 := by
  let σ := assign d b h r u z y
  have h01 : σ (stamp 0) ≤ σ (stamp 1) := by
    simpa [σ, assign, stamp1_ne_stamp0] using clockAt_ge_earlier d hz.2.1 b hh
  have hInit : (SKSharp.Long.Spine.initial.retimeClocks σ).forward (σ 0) := by
    have hFree : (0 : Level) ∉ r.freeSlots := by
      intro hMem
      obtain ⟨v, hv, he⟩ := List.mem_map.mp ((freeSlots_sub hr).subset hMem)
      exact (unused_initial.2 _ hv).1 he
    have hOuter : (0 : Level) ∉ SKSharp.Long.Spine.outerSlots r := fun hMem =>
      hFree (List.mem_toFinset.mp ((Finset.mem_erase.mp hMem).2))
    have hSplit : (0 : Level) ≠ split r := by
      intro e
      have hR := route_marked_labels hr
      have hs := r.tree.sharedLevel_mem hR.1 hR.2.1 hR.2.2.1 hLive.1
      have hm := (route_has_slot hr 0).mp (e.symm ▸ hs)
      rcases hm with hf | hi
      · exact hFree hf
      · rcases initial_nodes 0 hi with ht | ht
        · exact stamp_ne_zero 0 ht.symm
        · exact stamp_ne_zero 1 ht.symm
    have hZero : σ 0 = 0 := by
      simp [σ, assign, (stamp_ne_zero 0).symm, (stamp_ne_zero 1).symm, hSplit, hOuter]
    have hLo : σ 0 ≤ σ (stamp 0) := hZero.symm ▸ bot_le
    rw [initial_eq]
    exact ⟨hLo, trivial, trivial, ⟨h01, trivial, trivial, trivial⟩, trivial⟩
  have hf : r.factor (.ofFree d.D.s (freeMeasure d.D)) σ ≠ 0 := by
    intro h0
    change r.factor (.ofFree d.D.s (freeMeasure d.D)) (assign d b h r u z y) = 0 at h0
    exact hnz (by simp only [SKSharp.Long.Spine.weight, scalar, h0, mul_zero, zero_mul])
  exact (CompactTree.forward_mono bot_le (forward_route σ 0 hr hInit (nonzero_route_allowed r σ _ hf)))

private theorem assign_one (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (y : Level) (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) (hLive : live r) :
    assign d b h r u z y 1 = 1 := by
  have hR := route_marked_labels hr
  have hs := r.tree.sharedLevel_mem hR.1 hR.2.1 hR.2.2.1 hLive.1
  have h₁ : (1 : Level) ≠ split r := (route_fork_ne_one hr hs).symm
  have h₂ : (1 : Level) ∉ SKSharp.Long.Spine.outerSlots r := by
    intro h₂
    have hs : (1 : Level) ∈ r.freeSlots := List.mem_toFinset.mp (Finset.mem_erase.mp h₂).2
    exact route_fork_ne_one hr ((route_has_slot hr 1).mpr (.inl hs)) rfl
  simp [assign, (stamp_ne_one 0).symm, (stamp_ne_one 1).symm, h₁, h₂]

private def departureChoice (r : Rte) (u : Slots r) (b : Mode) (w : Level) : TimeChoice :=
  if w = stamp 0 then some Prod.snd
  else if w = stamp 1 then (if b then some Prod.fst else none)
  else some (fun _ => if hw : w ∈ SKSharp.Long.Spine.outerSlots r then u ⟨w, hw⟩ else w)

private theorem departure_permitted (r : Rte) (u : Slots r) (b : Mode) (w : Level) :
    permitted (departureChoice r u b w) := by
  unfold departureChoice
  split
  · exact Or.inr (Or.inr (Or.inl rfl))
  · split
    · cases b
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))

private theorem departure_projection (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (z : LongList) (y : Level) (w : Level) (hn : w ≠ split r)
    (hh : h ∈ Icc (0 : ℝ) 1) (hz : z.2 ≤ z.1) :
    (∫ ω : Path.Point d.D,
      (Path.law d.D)[longCenteredTest d.D (test d b) z | Path.past d.D (assign d b h r u z y w)] ω *
        centeredSelf d.D y ω ∂Path.law d.D) =
    ∫ ω : Path.Point d.D, longProjection d.D (test d b) (departureChoice r u b w) z ω *
      centeredSelf d.D y ω ∂Path.law d.D := by
  by_cases hw₀ : w = stamp 0
  · simp [departureChoice, assign, hw₀, longProjection]
  by_cases hw₁ : w = stamp 1
  · cases b
    · simpa [departureChoice, assign, stamp1_ne_stamp0, hw₁, longProjection] using
        covariance_unprojected d z (clockAt_ge_earlier d hz false hh) y
    · simp [departureChoice, assign, stamp1_ne_stamp0, hw₁, longProjection, clockAt]
  · simp [departureChoice, assign, hw₀, hw₁, hn, longProjection]

private theorem trimmed_payoff (d : Row) (b : Mode) (r : Rte) (z : LongList) (T U : Tree)
    (hOld : ¬old r) (hT : T.forward 0) (hn : T.labels.Nodup) (ha : anchor ∈ T.labels)
    (hTrim : T.trimKeep retain = some U)
    {p y : Level} (hpy : p ≤ y) (hUV : Rearranged U (sideTree p y))
    (hs : ¬T.shareLeaf firstMark secondMark) (hSplit : T.sharedLevel firstMark secondMark = y) :
    prefixPayoff d b z (old r) T =
      ∫ ω : Path.Point d.D, (Path.law d.D)[longCenteredTest d.D (test d b) z | Path.past d.D p] ω *
        centeredSelf d.D y ω ∂Path.law d.D := by
  let D := d.D
  let A := trialCompleted D d.ht.1
  let W := nativeTest d b z
  let J := pairTest D y
  have hJ : (fun a : Assignment (Configuration D.N) pairOnly =>
      markedFluctuation D 0 T (readAssignment a)) = J := by
    funext a
    simp [markedFluctuation, hs, hSplit, J, pairTest, centeredDrawOverlap, atPair]
  have hU : U.labels.Nodup := by
    rw [hUV.labels, sideTree_labels]
    have h := marked_names_distinct
    simp [h.1, h.2.1, h.2.2]
  simp only [prefixPayoff, ite_eq_right hOld]
  change clippedAnchorNamed A D.profile.val D.s anchor T pairOnly
    (fun a => markedFluctuation D 0 T (readAssignment a)) W = _
  rw [hJ, clippedAnchorNamed_eq A D.profile.val D.s anchor T hT pairOnly J W hn ha,
    T.anchoredNamed_onTrim A D.profile.val D.s anchor U hT hn ha pairOnly J W retain
      (Or.inr (Or.inr rfl)) pairOnly_retained hTrim,
    U.anchoredNamed_rearranged A D.profile.val D.s (sideTree p y) hUV hU anchor pairOnly J W,
    side_anchored_read d b z p y]
  exact native_covariance d b z hpy

private theorem payoff_on_valid_draw (d : Row) (b : Mode) (h : ℝ) (r : Rte) (u : Slots r)
    (hr : r ∈ routes 0 insertions SKSharp.Long.Spine.initial) (hLive : live r) (hOld : ¬old r)
    {w : Level} {U : Tree} (hTrim : r.tree.trimKeep retain = some U)
    (hUV : Rearranged U (sideTree w (split r))) (hwn : w ≠ split r)
    (hOrder : ∀ σ : Times, (U.retimeClocks σ).forward 0 → σ w ≤ σ (split r))
    (hh : h ∈ Icc (0 : ℝ) 1) (z : LongList) (hz : Good d z) (y : Level)
    (hWeight : SKSharp.Long.Spine.weight d b h r u z y ≠ 0) :
    prefixPayoff d b z (old r) (r.tree.retimeClocks (assign d b h r u z y)) =
      ∫ ω : Path.Point d.D, longProjection d.D (test d b) (departureChoice r u b w) z ω *
        centeredSelf d.D y ω ∂Path.law d.D := by
  let σ := assign d b h r u z y
  let T := r.tree.retimeClocks σ
  let U' := U.retimeClocks σ
  have hσy : σ (split r) = y := by
    have ho : split r ≠ stamp 0 := hOld
    simp [σ, assign, ho, live_split_ne_current hLive]
  have h₁ : σ 1 = 1 := assign_one d b h r u z y hr hLive
  have hT : T.forward 0 := assign_order d b h r u z y hh hz hr hLive hWeight
  have hN := route_marked_labels hr
  have hn : T.labels.Nodup := by simpa only [T, CompactTree.retime_labels] using hN.1
  have ha : anchor ∈ T.labels := by simpa only [T, CompactTree.retime_labels] using hN.2.2.2
  have hs : ¬T.shareLeaf firstMark secondMark :=
    fun hs => hLive.1 ((r.tree.retime_shareLeaf σ firstMark secondMark).mp hs)
  have ht : T.trimKeep retain = some U' := by
    simp only [T, r.tree.retime_trim, hTrim, Option.map_some, U']
  have hpy : σ w ≤ y := by
    rw [← hσy]
    exact hOrder σ (T.trimKeep_forward retain 0 hT ht)
  have hup : Rearranged U' (sideTree (σ w) y) := by
    rw [← hσy]
    exact hUV.retime σ
  have hS : T.sharedLevel firstMark secondMark = y :=
    (r.tree.retime_sharedLevel σ h₁ firstMark secondMark).trans hσy
  exact (trimmed_payoff d b r z T U' hOld hT hn ha ht hpy hup hs hS).trans
    (departure_projection d b h r u z y w hwn hh hz.2.1)

public theorem SpineOffPath : SKSharp.Long.Spine.OffPathStatement := by
  intro _ _ d hd b h hh r hr hOld hOff s
  obtain ⟨hr, hLive⟩ := panel_route hr
  have hN := route_marked_labels hr
  have hClocks := route_unique_clocks unused_initial hr (by rw [initial_clocks]; simp [stamp_inj])
  have hOff' (c : Bool) : r.tree.sharedLevel (mark 0 c) anchor ≠ split r := fun he => hOff ⟨c, he⟩
  obtain ⟨w, U, hTrim, hUV, _, hW, hOrd⟩ :=
    trim_off_path r.tree hN.1 hClocks hN.2.1 hN.2.2.1 hN.2.2.2 hLive.1 hOff'
  refine .of_forall fun u => ⟨departureChoice r u b w, none, 0,
    departure_permitted r u b w, Or.inl rfl, Or.inl rfl, ?_⟩
  intro P Q hP _
  filter_upwards [(hd.bounds s).2.2.2.2.2, hP.2.2] with z hz hPz
  refine .of_forall fun y => ?_
  rw [zero_mul, add_zero]
  change SKSharp.Long.Spine.weight d b h r u z y *
    prefixPayoff d b z (old r) (r.tree.retimeClocks (assign d b h r u z y)) =
      SKSharp.Long.Spine.weight d b h r u z y * response d P false z y
  by_cases hWeight : SKSharp.Long.Spine.weight d b h r u z y = 0
  · rw [hWeight, zero_mul, zero_mul]
  · congr 1
    rw [payoff_on_valid_draw d b h r u hr hLive hOld hTrim hUV hW hOrd hh z hz y hWeight]
    exact integral_congr_ae (hPz.symm.mono fun ω he =>
      congrArg (fun x => x * centeredSelf d.D y ω) he)

end
end SKSharp.Long.Proofs
