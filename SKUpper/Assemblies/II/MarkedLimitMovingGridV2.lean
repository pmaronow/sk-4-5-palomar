module
public import SKUpper.Statements.II.MarkedLimitParts
public import SKUpper.Marked.Mesh
public import FourPapersCommon.ParisiNestedGrid
public import FRSB.ParisiMeasureTopology
public import QuantitativePaper.VectorConditionalMomentProfileDensity

@[expose] public section
noncomputable section

open MeasureTheory Set Filter QuantitativeFollowup QuantitativePaper
open scoped ENNReal Topology

namespace SKUpper

private def dyadicGridIndex (n : ℕ) : ℕ := 2 ^ n - 1

private theorem dyadicGridIndex_add_one (n : ℕ) : dyadicGridIndex n + 1 = 2 ^ n := by
  exact Nat.sub_add_cancel (show 0 < (2 : ℕ) ^ n by positivity)

private theorem upperRound_mem_or_grid (marks : List Level) (n : ℕ) (q : Level) :
    Marked.upperRound marks n q ∈ marks ∨
      Marked.upperRound marks n q = Paper.parisiGridRound n q := by
  induction marks with
  | nil => exact Or.inr rfl
  | cons a marks ih =>
    have htail := ih.imp (List.mem_cons_of_mem a) id
    simp only [Marked.upperRound]
    split_ifs
    · rcases le_total a (Marked.upperRound marks n q) with h | h
      · exact Or.inl (by simp [min_eq_left h])
      · simpa only [min_eq_right h] using htail
    · exact htail

private theorem upperRound_fixed (marks : List Level) (n : ℕ) (q : Level)
    (h : Paper.parisiGridRound n q = q) : Marked.upperRound marks n q = q := by
  obtain ⟨lo, hi⟩ := (Marked.upperRound_spec marks n).2.1 q
  exact le_antisymm (hi.trans_eq h) lo

private theorem upperRound_refines (marks : List Level) (n m : ℕ) (q : Level)
    (h : Paper.parisiGridRound m (Paper.parisiGridRound n q) = Paper.parisiGridRound n q) :
    Marked.upperRound marks m (Marked.upperRound marks n q) = Marked.upperRound marks n q := by
  rcases upperRound_mem_or_grid marks n q with hmark | hgrid
  · exact (Marked.upperRound_spec marks m).2.2.1 _ hmark
  · rw [hgrid]
    exact upperRound_fixed marks m _ h

theorem exists_nestedRightRounding (fixed : Set Level) (hfixed : fixed.Finite) :
    ∃ M : RetainedMesh fixed, NestedRightRounding M := by
  classical
  let U := Marked.upperMesh fixed hfixed
  have hindex : Tendsto dyadicGridIndex atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_sub_one_of_lt n.lt_two_pow_self) tendsto_id
  let M : RetainedMesh fixed :=
    { round := fun n => U.round (dyadicGridIndex n)
      measurable := fun n => U.measurable (dyadicGridIndex n)
      monotone := fun n => U.monotone (dyadicGridIndex n)
      finite := fun n => U.finite (dyadicGridIndex n)
      zero := fun n => U.zero (dyadicGridIndex n)
      one := fun n => U.one (dyadicGridIndex n)
      retain := fun n => U.retain (dyadicGridIndex n)
      uniform := fun ε hε => hindex.eventually (U.uniform ε hε) }
  refine ⟨M, ?_, ?_, ?_⟩
  · intro n q
    exact ((Marked.upperRound_spec _ _).2.1 q).1
  · intro n q
    exact upperRound_refines _ _ _ q (FourPapersCommon.parisiGridRound_idempotent _ q)
  · intro n q
    apply upperRound_refines _ _ _ q
    apply FourPapersCommon.parisiGridRound_refines _ _ 2 (by norm_num)
    simp only [dyadicGridIndex_add_one, pow_succ, Nat.mul_comm]

theorem freeMeasure_pinRoundedTrial (D : Trial) {fixed : Set Level}
    (M : RetainedMesh fixed) (n : ℕ) :
    freeMeasure (pinRoundedTrial D M n) = (freeMeasure D).map (M.round n) := by
  let R : Measure Level := ENNReal.ofReal D.s • Measure.dirac zeroOverlap
  have : IsFiniteMeasure R := by
    constructor
    simp [R, Measure.smul_apply, ENNReal.ofReal_lt_top]
  have hs : D.s ∈ Icc (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hm : R.map (M.round n) = R := by
    dsimp only [R]
    rw [Measure.map_smul, Measure.map_dirac]
    · exact congrArg (fun q : Level => ENNReal.ofReal D.s • Measure.dirac q) (M.zero n)
    · exact (M.measurable n).aemeasurable
  have hsum : R + (freeMeasure D).map (M.round n) =
      ((pinRoundedTrial D M n).profile.val : Measure Level) := by
    rw [← hm, ← Measure.map_add _ _ (M.measurable n)]
    change (ENNReal.ofReal D.s • Measure.dirac zeroOverlap +
      parisiFreeMeasure D.profile.val D.s).map (M.round n) = _
    rw [root_add_parisiFreeMeasure D.profile.val D.s hs D.profile.property]
    exact (ProbabilityMeasure.toMeasure_map D.profile.val).symm
  change parisiFreeMeasure (pinRoundedTrial D M n).profile.val D.s = _
  rw [parisiFreeMeasure_eq_sub _ _ hs (pinRoundedTrial D M n).profile.property,
    ← hsum, add_comm, Measure.add_sub_cancel]

theorem cdf_pinRoundedTrial_atRound (D : Trial) {fixed : Set Level}
    (M : RetainedMesh fixed) (hM : NestedRightRounding M) (n : ℕ) (q : Level) :
    cdf (pinRoundedTrial D M n) (M.round n q) = cdf D (M.round n q) := by
  change Paper.parisiCDF (D.profile.val.map (M.round n)) (M.round n q : ℝ) =
    Paper.parisiCDF D.profile.val (M.round n q : ℝ)
  unfold Paper.parisiCDF
  congr 1
  rw [ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (M.measurable n) (measurableSet_le measurable_subtype_coe measurable_const)]
  congr 1
  ext x
  change M.round n x ≤ M.round n q ↔ x ≤ M.round n q
  refine ⟨fun h => (hM.1 n x).trans h, fun h => ?_⟩
  exact (M.monotone n h).trans_eq (hM.2.1 n q)

theorem tendsto_pinRoundedTrial_profile (D : Trial) {fixed : Set Level}
    (M : RetainedMesh fixed) :
    Tendsto (fun n => (pinRoundedTrial D M n).profile.val) atTop (𝓝 D.profile.val) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have heq (n : ℕ) :
      (∫ q, f q ∂((pinRoundedTrial D M n).profile.val : Measure Level)) =
        ∫ q, f (M.round n q) ∂(D.profile.val : Measure Level) := by
    change (∫ q, f q ∂(D.profile.val.map (M.round n) : Measure Level)) = _
    rw [ProbabilityMeasure.toMeasure_map]
    exact integral_map_of_stronglyMeasurable (M.measurable n)
      f.continuous.measurable.stronglyMeasurable
  simp_rw [heq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact .of_forall fun n => (f.continuous.measurable.comp (M.measurable n)).aestronglyMeasurable
  · exact .of_forall fun n => .of_forall fun q => f.norm_coe_le_norm (M.round n q)
  · exact integrable_const _
  · refine .of_forall fun q => f.continuous.continuousAt.tendsto.comp ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [M.uniform (ε / 2) (by positivity)] with n hn
    change |(M.round n q : ℝ) - (q : ℝ)| < ε
    exact (hn q).trans_lt (half_lt_self hε)

theorem tendsto_pinRoundedTrial_oldDensity (D : Trial) (hρ : 0 < D.ρ)
    {fixed : Set Level} (M : RetainedMesh fixed) :
    Tendsto (fun n => ∫ w, |pinOldDensity (pinRoundedTrial D M n) w - pinOldDensity D w|
      ∂pinReferenceLaw D.N) atTop (𝓝 0) := by
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hν := tendsto_pinRoundedTrial_profile D M
  obtain ⟨G, hG, hGn, hG0⟩ :=
    vectorBaseOuterWeight_profile_local_domination (n := D.N) D.β (oldTime D) D.s ht hν
  let U : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure U := by
    dsimp only [U]
    exact isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  have hG' : Integrable (fun w : PinReference D.N => G w.1) (pinReferenceLaw D.N) :=
    (hG.integrable (by norm_num)).comp_fst U
  have hmeas (Q : Trial) : Measurable (pinOldDensity Q) :=
    (measurable_vectorMeasureOuterWeight Q.profile.val Q.β (oldTime Q) Q.s
      (oldTimeBound Q)).comp (measurable_fst.comp measurable_fst)
  rw [← integral_zero (α := PinReference D.N) (μ := pinReferenceLaw D.N) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun w : PinReference D.N => 2 * G w.1)
  · exact .of_forall fun n =>
      (((hmeas (pinRoundedTrial D M n)).sub (hmeas D)).abs).aestronglyMeasurable
  · filter_upwards [hGn] with n hn
    refine .of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_abs]
    change |vectorBaseOuterWeight (pinRoundedTrial D M n).profile.val D.β (oldTime D) D.s w.1 -
      vectorBaseOuterWeight D.profile.val D.β (oldTime D) D.s w.1| ≤ 2 * G w.1
    exact (abs_sub _ _).trans (by
      simpa only [two_mul, Real.norm_eq_abs] using add_le_add (hn w.1) (hG0 w.1))
  · exact hG'.const_mul 2
  · exact .of_forall fun w => by
      have hw := tendsto_vectorMeasureOuterWeight_of_weak D.β (oldTime D) D.s ht hν w.1.1
      have hconst : Tendsto (fun _ : ℕ => pinOldDensity D w) atTop
          (𝓝 (pinOldDensity D w)) := tendsto_const_nhds
      change Tendsto (fun n => |vectorMeasureOuterWeight (pinRoundedTrial D M n).profile.val
        D.β (oldTime D) D.s w.1.1 - pinOldDensity D w|) atTop (𝓝 0)
      simpa only [pinOldDensity, sub_self, abs_zero] using (hw.sub hconst).abs

def MarkedLimitMovingGridObservablesStatementV2 : Prop :=
  ∀ (D : Trial), 2 ≤ D.N → 0 < D.ρ →
    ∀ (fixed : Set Level) (M : RetainedMesh fixed), NestedRightRounding M →
      ∀ δ : ℝ, 0 < δ →
        Tendsto (fun n => pinReferenceLaw D.N {w | ∃ q : Level,
          δ < dist (pinObservables (pinRoundedTrial D M n) q w.1) (pinObservables D q w.1)})
          atTop (𝓝 0) ∧
        Tendsto (fun n => pinReferenceLaw D.N {w | ∃ q : Level,
          δ < dist (pinObservables (pinRoundedTrial D M n) (M.round n q) w.1)
            (pinObservables D q w.1)}) atTop (𝓝 0)

theorem markedLimitMovingMarkedGridV2_of_deps :
    MarkedLimitMovingGridObservablesStatementV2 → MarkedLimitMovingMarkedGridStatement := by
  intro hobs
  refine ⟨exists_nestedRightRounding, ?_⟩
  intro D hN hρ fixed M hM
  refine ⟨freeMeasure_pinRoundedTrial D M, cdf_pinRoundedTrial_atRound D M hM, ?_,
    tendsto_pinRoundedTrial_oldDensity D hρ M, hobs D hN hρ fixed M hM⟩
  exact FRSB.tendsto_parisiCDFDistance_of_tendsto (tendsto_pinRoundedTrial_profile D M)

end SKUpper
