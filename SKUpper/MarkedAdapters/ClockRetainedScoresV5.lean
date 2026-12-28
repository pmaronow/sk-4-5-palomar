module
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4
import SKUpper.Marked.ComparisonJetMass
import SKUpper.Marked.ComparisonJetPair
import SKUpper.Marked.RetainedRecord
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace SKUpper.Marked.ClockRetained

open Filter MeasureTheory Set Marked QuantitativePaper FourPapersCommon
open scoped Topology BigOperators Classical NNReal

open private rowCascade rowStep rowVariance dyadicLevel rowNoise rowFieldEnergy
  continuous_rowNoise rowCascade_lipschitz gridMass gridPotential_eq_rowCascade
  gridPotential_limit_bound rowClockBound rowPotential_abs_bound rowPotentialConst
  rowBondLinear rowPotentialConst_nonneg integrable_exp_couplingNorm rowPathSize
  rowPathSize_nonneg canonicalBrownian_le_pathSize edgeLogWeight measurable_edgePotential
  rowGibbsWeight rowPartition_pos rowTreeWeight oldWeight measurable_oldWeight
  measurable_rowTreeWeight oldWeight_nonneg rowTreeWeight_nonneg rawLaw_eq_density
  from SKUpper.W.K_III_1_9_12556cecc4cc.Main

public abbrev clock := PartialVarianceDirection.clock

private theorem retained_zero_variance (D : Trial) (hzero : incidentVariance D = 0)
    (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D)
    (A : AddressedSource D X.history) :
    profileSlopeLimit (clock.profile D ζ color X) (clock.score D ζ color X A) := by
  have row_eq (x : ℝ) : clock.row D ζ color x = twoProbeRow D ζ := by
    simp only [PartialVarianceDirection.row, compensatingOnlyRow, twoProbeRow,
      hzero, mul_zero, zero_mul, add_zero, ite_self]
  have profile_eq (j : ℕ) :
      clock.profile D ζ color X j = fun _ => clock.profile D ζ color X j 0 := by
    funext x
    change rowTestValue _ ((sourceMesh _).row (clock.row D ζ color x) j) _ _ = _
    unfold PartialVarianceDirection.profile
    rw [row_eq x, row_eq 0]
  have score_eq : clock.score D ζ color X A = fun _ => 0 := by
    funext _
    simp only [PartialVarianceDirection.score, hzero, zero_div, neg_zero, zero_mul]
  rw [score_eq]
  refine ⟨fun x _ => ?_, continuousOn_const⟩
  have slope_zero (j : ℕ) : profileSlope (clock.profile D ζ color X) j x = 0 := by
    unfold profileSlope
    rw [profile_eq j]
    exact congrFun (derivWithin_const (s := Icc (0 : ℝ) 1)
      (c := clock.profile D ζ color X j 0)) x
  simp only [slope_zero, tendsto_const_nhds]

private theorem tendsto_retained_level {fixed : Set Level}
    (M : RetainedMesh fixed) (q : Level) :
    Tendsto (fun j => M.round j q) atTop (𝓝 q) := by
  apply tendsto_subtype_rng.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [M.uniform (ε / 2) (by positivity)] with j hj
  rw [Real.dist_eq]
  exact (hj q).trans_lt (by linarith)

private theorem tendsto_retained_cdf {fixed : Set Level}
    (M : RetainedMesh fixed) (hupper : ∀ j q, q ≤ M.round j q)
    (μ : Paper.ParisiMeasure) (q : Level) :
    Tendsto (fun j => Paper.parisiCDF (μ.map (M.round j)) (M.round j q))
      atTop (𝓝 (Paper.parisiCDF μ q)) := by
  have hlevel : Tendsto (fun j => ((M.round j q : Level) : ℝ)) atTop (𝓝[Ici (q : ℝ)] (q : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_subtype_val.tendsto q).comp
      (tendsto_retained_level M q), .of_forall fun j => hupper j q⟩
  have hbound (j : ℕ) :
      Paper.parisiCDF μ q ≤ Paper.parisiCDF (μ.map (M.round j)) (M.round j q) ∧
      Paper.parisiCDF (μ.map (M.round j)) (M.round j q) ≤ Paper.parisiCDF μ (M.round j q) := by
    have hm : MeasurableSet {t : Level | (t : ℝ) ≤ (M.round j q : ℝ)} :=
      measurable_subtype_coe measurableSet_Iic
    unfold Paper.parisiCDF
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable j) hm]
    exact ⟨ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun _ hu => M.monotone j hu),
      ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono fun z hz => (hupper j z).trans hz)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((FourPapersCommon.parisiCDF_right_continuous μ q).tendsto.comp hlevel)
    (fun j => (hbound j).1) (fun j => (hbound j).2)

private theorem eventually_retained_lt_iff {fixed : Set Level} (M : RetainedMesh fixed)
    (q r : Level) : ∀ᶠ j in atTop, M.round j q < M.round j r ↔ q < r := by
  by_cases h : q < r
  · filter_upwards [Filter.Tendsto.eventually_lt (tendsto_retained_level M q)
      (tendsto_retained_level M r) h] with j hj
    simp [hj, h]
  · exact .of_forall fun j => iff_of_false (not_lt_of_ge (M.monotone j (le_of_not_gt h))) h

private theorem continuous_extendedMean_of_nonzero (D : Trial) (K : Constants D.β)
    (tag : TrialClass) (domain : sourceTestDomain D K tag) (hzero : incidentVariance D ≠ 0) :
    Continuous (extendedMean D) := by
  let ζ : SourceParameters := fun _ => 0
  let i := probeSite D 0
  have hclock := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 ζ
  obtain ⟨C, hC⟩ := (hclock.2.2.2 i).2.2
  have hf : extendedMean D =
      fun q : Level => ((twoProbeRow D ζ).clock i q - fieldSpeed D.β D.ρ * (q : ℝ)) /
        incidentVariance D := by
    funext q
    simp only [twoProbeRow, i, probeSite, ζ, Fin.val_zero, add_zero, lt_self_iff_false,
      ite_false, ite_self, show ((0 : Level) : ℝ) = 0 from rfl, sub_zero, one_mul]
    field_simp; ring
  rw [hf]
  exact (hC.continuous.sub (continuous_const.mul continuous_subtype_val)).div_const _

private abbrev value {D : Trial} (R : CascadeRow ((D.N - 1) + 2)) (Y : RawTreeTest D) : ℝ :=
  rowTestValue D R Y.history.original Y.test

public abbrev roundedValue {D : Trial} (R : CascadeRow ((D.N - 1) + 2))
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (Y : RawTreeTest D) : ℝ :=
  rowTestValue D (M.row R j) (M.tree Y.history.original j) Y.test

public abbrev pairSpins (D : Trial) (color : Fin 2) :=
  sourcePairTest D color (fun _ _ _ => 1)

public abbrev pairWeight {k : ℕ} (G : OriginalTree k) (i j : Fin k) (w : Level → ℝ) : ℝ :=
  w (meetLevel G.level (G.labels i) (G.labels j))

@[expose] public def clockSlots {D : Trial} (X : RawTreeTest D) (A : AddressedSource D X.history)
    (color : Fin 2) (w : Level → ℝ) (receive : RawTreeTest D → ℝ) :
    RankedSourceTests X.history.vertices X.arity :=
  let F := pairSpins D color
  let insert := fun B : AddressedAppend X.history =>
    pairWeight B.after.original B.first B.second w * receive (X.insert B F)
  { oldPair := fun i j => if h : i ≠ j then insert (A.oldPair i j h) else 0
    oldFresh := fun i b => insert (A.oldFresh i b)
    separate := fun a b => insert (A.separate a b)
    same := fun a => insert (A.same a)
    branch := fun a r => insert (A.branch a r)
    independent := fun r =>
      receive X * (pairWeight (A.independent r).original 0 1 w *
        receive (rawIndependentTest D (A.independent r) F)) }

private theorem clock_score_eq {D : Trial} (X : RawTreeTest D) (A : AddressedSource D X.history)
    (ζ : SourceParameters) (color : Fin 2) (x : ℝ) :
    clock.score D ζ color X A x =
      -(incidentVariance D / 2) * rankedSourceEvaluation D X.history.skeleton
        (clockSlots X A color (extendedMean D) (value (clock.row D ζ color x))) := by
  let R := clock.row D ζ color x
  let F := sourcePairTest D color (fun q _ _ => extendedMean D q)
  let G := pairSpins D color
  have hins (B : AddressedAppend X.history) : value R (X.insert B F) =
      pairWeight B.after.original B.first B.second (extendedMean D) * value R (X.insert B G) := by
    unfold value rowTestValue
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun z => by
      dsimp only [RawTreeTest.insert, insertedTest, F, G, pairSpins, pairWeight, sourcePairTest]
      ac_rfl
  have hind (r : ℝ) : value R (rawIndependentTest D (A.independent r) F) =
      pairWeight (A.independent r).original 0 1 (extendedMean D) *
        value R (rawIndependentTest D (A.independent r) G) := by
    unfold value rowTestValue
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun z => by
      dsimp only [rawIndependentTest, F, G, pairSpins, pairWeight, sourcePairTest]
      ac_rfl
  change _ * sourceEvaluationFor X A F (fun ys => (ys.map (value R)).prod) =
    _ * rankedSourceEvaluation D X.history.skeleton (clockSlots X A color (extendedMean D) (value R))
  simp only [sourceEvaluationFor, clockSlots, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, hins, hind, G]

private theorem clockSlots_limit {D : Trial} (X : RawTreeTest D)
    (A : AddressedSource D X.history) (color : Fin 2) (R : CascadeRow ((D.N - 1) + 2))
    (hR : AdmissibleRow R) {fixed : Set Level} (M : RetainedMesh fixed)
    {w : ℕ → Level → ℝ} {u : Level → ℝ}
    (hw : ∀ q, Tendsto (fun j => w j q) atTop (𝓝 (u q))) :
    let F := fun j => clockSlots X A color (w j) (roundedValue R M j)
    let L := clockSlots X A color u (value R)
    (∀ i l, Tendsto (fun j => (F j).oldPair i l) atTop (𝓝 (L.oldPair i l))) ∧
    (∀ i a, Tendsto (fun j => (F j).oldFresh i a) atTop (𝓝 (L.oldFresh i a))) ∧
    (∀ a b, Tendsto (fun j => (F j).separate a b) atTop (𝓝 (L.separate a b))) ∧
    (∀ a, Tendsto (fun j => (F j).same a) atTop (𝓝 (L.same a))) ∧
    (∀ a r, Tendsto (fun j => (F j).branch a r) atTop (𝓝 (L.branch a r))) ∧
    (∀ r, Tendsto (fun j => (F j).independent r) atTop (𝓝 (L.independent r))) := by
  intro F L
  have hv (Y : RawTreeTest D) : Tendsto (fun j => roundedValue R M j Y) atTop (𝓝 (value R Y)) :=
    rounded_spin_test_value D Y.history.original Y.test R hR M
  have hins (B : AddressedAppend X.history) : Tendsto
      (fun j => pairWeight B.after.original B.first B.second (w j) *
        roundedValue R M j (X.insert B (pairSpins D color))) atTop
      (𝓝 (pairWeight B.after.original B.first B.second u *
        value R (X.insert B (pairSpins D color)))) :=
    (hw _).mul (hv _)
  refine ⟨?_, fun i a => hins _, fun a b => hins _, fun a => hins _, fun a r => hins _, ?_⟩
  · intro i l
    by_cases h : i ≠ l
    · simpa only [F, L, clockSlots, dite_eq_left h] using hins (A.oldPair i l h)
    · simpa only [F, L, clockSlots, dite_eq_right h] using (tendsto_const_nhds (x := (0 : ℝ)))
  · intro r
    exact (hv X).mul ((hw _).mul (hv _))

private theorem rounded_admissible {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) :
    AdmissibleRow (M.row R j) := by
  refine ⟨hR.1, ?_, hR.2.2⟩
  change ENNReal.ofReal R.s ≤ (R.μ.map (M.round j) : Measure Level) {0}
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (M.measurable j)
    (measurableSet_singleton (0 : Level))]
  exact hR.2.1.trans (measure_mono (singleton_subset_iff.mpr (M.zero j)))

@[expose] public def clockRankEvaluation {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (p : Level → ℝ) (f : Level → Level) (F : RankedSourceTests v k) : ℝ :=
  let ω := addressRankMeasure D T
  (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else F.oldPair i j) -
  2 * (∑ i : Fin k, ∫ a, F.oldFresh i a ∂ω) +
  (∫ a, (∫ b, F.separate a b ∂ω) ∂ω) +
  (∫ a, p (choiceAddress D T a).2 * F.same a ∂ω) +
  (∫ a, (∫ r in {r | f (choiceAddress D T a).2 < f (freeQuantile D r)},
    F.branch a r ∂freeRanks D.s) ∂ω) +
  D.s * ∫ r, F.independent r ∂freeRanks D.s

@[expose] public def clockBranch {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (f : Level → Level) (F : RankedSourceTests v k) (z : AddressChoice v × ℝ) : ℝ :=
  if f (choiceAddress D T z.1).2 < f (freeQuantile D z.2) then F.branch z.1 z.2 else 0

@[expose] public def ClockSections {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (p : Level → ℝ) (f : Level → Level) (F : RankedSourceTests v k) : Prop :=
  let ω := addressRankMeasure D T
  (∀ i, AEStronglyMeasurable (F.oldFresh i) ω) ∧
  AEStronglyMeasurable (Function.uncurry F.separate) (ω.prod ω) ∧
  AEStronglyMeasurable (fun a => p (choiceAddress D T a).2 * F.same a) ω ∧
  AEStronglyMeasurable (clockBranch D T f F) (ω.prod (freeRanks D.s)) ∧
  AEStronglyMeasurable F.independent (freeRanks D.s)

@[expose] public def roundedClockScoreV5 {D : Trial}
    (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D)
    (A : AddressedSource D X.history) (j : ℕ) (x : ℝ) : ℝ :=
  let M := sourceMesh X.history.original
  let p := fun q : Level => Paper.parisiCDF (D.profile.val.map (M.round j)) (M.round j q)
  let F := clockSlots X A color (extendedMean D ∘ M.round j)
    (roundedValue (clock.row D ζ color x) M j)
  let scale := -(incidentVariance D / 2)
  scale * clockRankEvaluation D X.history.skeleton p (M.round j) F

@[expose] public def RoundedClockSectionsV5 {D : Trial}
    (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D)
    (A : AddressedSource D X.history) (j : ℕ) (x : ℝ) : Prop :=
  let M := sourceMesh X.history.original
  let p := fun q : Level => Paper.parisiCDF (D.profile.val.map (M.round j)) (M.round j q)
  let F := clockSlots X A color (extendedMean D ∘ M.round j)
    (roundedValue (clock.row D ζ color x) M j)
  ClockSections D X.history.skeleton p (M.round j) F

private theorem normalized_value_bound (D : Trial) {k : ℕ}
    (R : CascadeRow ((D.N - 1) + 2)) (hR : AdmissibleRow R) (G : OriginalTree k)
    (P : SourceTest D k) (b : ℝ) (hb : ∀ σ, ‖P σ‖ ≤ b) :
    ‖rowTestValue D R G P‖ ≤ b := by
  have laws := normalizedRowLawsV3.1 _ _ hR
  let _ : IsProbabilityMeasure (rawLaw R G.level G.tree) :=
    laws.2.2.2.2.2.2.2 _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  unfold rowTestValue
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := rawLaw R G.level G.tree)
      (C := b) (.of_forall fun z => hb (fun i => spinAt (G.labels i) z.2))

private theorem clockSlots_bound {ι : Type} {D : Trial} (X : RawTreeTest D)
    (A : AddressedSource D X.history) (color : Fin 2) (receive : ι → RawTreeTest D → ℝ)
    (hval : ∀ j (Y : RawTreeTest D) b, (∀ σ, ‖Y.test σ‖ ≤ b) → ‖receive j Y‖ ≤ b)
    {w : ι → Level → ℝ} (hw : ∀ j q, ‖w j q‖ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      let F := clockSlots X A color (w j) (receive j)
      (∀ i a, ‖F.oldFresh i a‖ ≤ B) ∧ (∀ a b, ‖F.separate a b‖ ≤ B) ∧
      (∀ a, ‖F.same a‖ ≤ B) ∧ (∀ a r, ‖F.branch a r‖ ≤ B) ∧
      ∀ r, ‖F.independent r‖ ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun σ => ‖X.test σ‖)).bddAbove
  have htest σ : ‖X.test σ‖ ≤ B := hB ⟨σ, rfl⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (htest (fun _ _ => false))
  have hp (q : Level) (σ τ : SourceSpin D) : ‖pairSpins D color q σ τ‖ = 1 := by
    simp [pairSpins, sourcePairTest, sourceProbeFeature, Real.norm_eq_abs,
      Paper.abs_spinSign]
  have hins (j : ι) (B' : AddressedAppend X.history) :
      ‖pairWeight B'.after.original B'.first B'.second (w j) *
        receive j (X.insert B' (pairSpins D color))‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hw j _) (norm_nonneg _)).trans
      (by
        rw [one_mul]
        apply hval
        intro σ
        simp only [RawTreeTest.insert, insertedTest, norm_mul, hp, mul_one]
        exact htest _)
  refine ⟨B, hB0, fun j => ⟨fun i a => hins j _, fun a b => hins j _, fun a => hins j _,
    fun a r => hins j _, ?_⟩⟩
  intro r
  let G := (A.independent r).original
  let q := meetLevel G.level (G.labels 0) (G.labels 1)
  have hpval : ‖receive j (rawIndependentTest D (A.independent r) (pairSpins D color))‖ ≤ 1 := by
    apply hval
    change ∀ σ : Fin 2 → SourceSpin D, ‖pairSpins D color q (σ 0) (σ 1)‖ ≤ 1
    exact fun σ => (hp q (σ 0) (σ 1)).le
  change ‖receive j X * (pairWeight (A.independent r).original 0 1 (w j) *
    receive j (rawIndependentTest D (A.independent r) (pairSpins D color)))‖ ≤ B
  simp only [norm_mul]
  have hpair := (mul_le_mul_of_nonneg_right (hw j q) (norm_nonneg _)).trans
    ((one_mul _).trans_le hpval)
  exact (mul_le_mul (hval j X B htest) hpair
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB0).trans_eq (mul_one B)

private theorem tendsto_bounded_integrals {Ω : Type} [MeasurableSpace Ω]
    {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : ι → Ω → ℝ} {L : Ω → ℝ} (B : ℝ)
    (hm : ∀ j, AEStronglyMeasurable (F j) μ) (hb : ∀ j z, ‖F j z‖ ≤ B)
    (ht : ∀ z, Tendsto (fun j => F j z) l (𝓝 (L z))) :
    Tendsto (fun j => ∫ z, F j z ∂μ) l (𝓝 (∫ z, L z ∂μ)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => B) (.of_forall hm)
    (.of_forall fun j => .of_forall (hb j)) (integrable_const B) (.of_forall ht)

private theorem clockBranch_integral {v k : ℕ} (D : Trial) (T : MarkedSkeleton v k)
    (f : Level → Level) (hf : Measurable f) (F : RankedSourceTests v k)
    (hF : Integrable (clockBranch D T f F) ((addressRankMeasure D T).prod (freeRanks D.s))) :
    (∫ a, (∫ r in {r | f (choiceAddress D T a).2 < f (freeQuantile D r)},
      F.branch a r ∂freeRanks D.s) ∂addressRankMeasure D T) =
    ∫ z, clockBranch D T f F z ∂(addressRankMeasure D T).prod (freeRanks D.s) := by
  let _ := finite_addressRankMeasure D T
  let _ := Marked.freeRanks_finite D
  rw [integral_prod _ hF]
  apply integral_congr_ae
  exact .of_forall fun a => by
    have hs : MeasurableSet {r | f (choiceAddress D T a).2 < f (freeQuantile D r)} :=
      measurableSet_lt measurable_const
        (hf.comp (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s))
    dsimp only
    rw [← integral_indicator hs]
    rfl

private theorem rounded_clock_score_limit
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (hzero : incidentVariance D ≠ 0) (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D)
    (A : AddressedSource D X.history) (x : ℝ)
    (hm : ∀ j, RoundedClockSectionsV5 ζ color X A j x) :
    Tendsto (fun j => roundedClockScoreV5 ζ color X A j x)
        atTop (𝓝 (clock.score D ζ color X A x)) ∧
      ClockSections D X.history.skeleton (fun q => cdf D q) id
        (clockSlots X A color (extendedMean D) (value (clock.row D ζ color x))) := by
  let T := X.history.skeleton
  let R := clock.row D ζ color x
  let M := sourceMesh X.history.original
  let p := fun j (q : Level) => Paper.parisiCDF (D.profile.val.map (M.round j)) (M.round j q)
  let F := fun j => clockSlots X A color (extendedMean D ∘ M.round j) (roundedValue R M j)
  let L := clockSlots X A color (extendedMean D) (value R)
  change ∀ j, ClockSections D T (p j) (M.round j) (F j) at hm
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D T
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  have hR := clock.admissible D K tag domain ζ color x
  have hweight (q : Level) : Tendsto (fun j => (extendedMean D ∘ M.round j) q)
      atTop (𝓝 (extendedMean D q)) :=
    ((continuous_extendedMean_of_nonzero D K tag domain hzero).tendsto q).comp
      (tendsto_retained_level M q)
  have hupper (j : ℕ) (q : Level) : q ≤ M.round j q :=
    ((upperRound_spec _ j).2.1 q).1
  have hp (q : Level) : Tendsto (fun j => p j q) atTop (𝓝 (cdf D q)) :=
    tendsto_retained_cdf M hupper D.profile.val q
  obtain ⟨hold, hfresh, hsep, hsame, hbranch, hind⟩ :=
    clockSlots_limit X A color R hR M (w := fun j => extendedMean D ∘ M.round j) hweight
  have hw (j : ℕ) (q : Level) : ‖(extendedMean D ∘ M.round j) q‖ ≤ 1 := by
    obtain ⟨ha, hb⟩ := extendedMean_mem_unit D (M.round j q)
    simpa only [Function.comp_apply, Real.norm_of_nonneg ha] using hb
  obtain ⟨B, hB, hb⟩ := clockSlots_bound X A color (roundedValue R M)
    (fun j Y b => normalized_value_bound D _ (rounded_admissible R hR M j)
      (M.tree Y.history.original j) Y.test b) hw
  have hOld : Tendsto
      (fun j => ∑ i : Fin X.arity, ∑ l : Fin X.arity, if i = l then 0 else (F j).oldPair i l)
      atTop (𝓝 (∑ i : Fin X.arity, ∑ l : Fin X.arity, if i = l then 0 else L.oldPair i l)) := by
    apply tendsto_finsetSum
    intro i _
    apply tendsto_finsetSum
    intro l _
    by_cases hil : i = l
    · simpa only [hil, ite_true] using (tendsto_const_nhds (x := (0 : ℝ)))
    · simpa only [hil, ite_false] using hold i l
  have hFresh : Tendsto (fun j => ∑ i : Fin X.arity, ∫ a, (F j).oldFresh i a ∂ω)
      atTop (𝓝 (∑ i : Fin X.arity, ∫ a, L.oldFresh i a ∂ω)) := by
    apply tendsto_finsetSum
    intro i _
    exact tendsto_bounded_integrals B (fun j => (hm j).1 i)
      (fun j => (hb j).1 i) (hfresh i)
  have hSep : Tendsto (fun j => ∫ a, (∫ b, (F j).separate a b ∂ω) ∂ω)
      atTop (𝓝 (∫ a, (∫ b, L.separate a b ∂ω) ∂ω)) := by
    have hlimit (a b) : ‖L.separate a b‖ ≤ B :=
      le_of_tendsto (hsep a b).norm (.of_forall fun j => (hb j).2.1 a b)
    have hi (j : ℕ) : Integrable (Function.uncurry (F j).separate) (ω.prod ω) :=
      Integrable.of_bound (hm j).2.1 B (.of_forall fun z => (hb j).2.1 z.1 z.2)
    have hiL : Integrable (Function.uncurry L.separate) (ω.prod ω) :=
      Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).2.1)
        (.of_forall fun z => hsep z.1 z.2)) B (.of_forall fun z => hlimit z.1 z.2)
    simp_rw [integral_integral hiL, integral_integral (hi _)]
    exact tendsto_bounded_integrals B (fun j => (hm j).2.1)
      (fun j z => (hb j).2.1 z.1 z.2) (fun z => hsep z.1 z.2)
  have hSame : Tendsto (fun j => ∫ a, p j (choiceAddress D T a).2 * (F j).same a ∂ω)
      atTop (𝓝 (∫ a, cdf D (choiceAddress D T a).2 * L.same a ∂ω)) := by
    apply tendsto_bounded_integrals B (fun j => (hm j).2.2.1) ?_
      (fun a => (hp (choiceAddress D T a).2).mul (hsame a))
    intro j a
    rw [norm_mul, Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_right (Paper.parisiCDF_le_one _ _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using (hb j).2.2.1 a)
  have ht (z : AddressChoice X.history.vertices × ℝ) :
      Tendsto (fun j => clockBranch D T (M.round j) (F j) z) atTop
        (𝓝 (clockBranch D T id L z)) := by
    have he := eventually_retained_lt_iff M (choiceAddress D T z.1).2 (freeQuantile D z.2)
    by_cases hz : (choiceAddress D T z.1).2 < freeQuantile D z.2
    · simp only [clockBranch, id_eq, ite_eq_left hz]
      apply (hbranch z.1 z.2).congr'
      filter_upwards [he] with j hj
      simp only [ite_eq_left (hj.mpr hz), F]
    · simp only [clockBranch, id_eq, ite_eq_right hz]
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with j hj
      simp only [ite_eq_right (fun hj' => hz (hj.mp hj'))]
  have hBranch : Tendsto
      (fun j => ∫ a, (∫ r in {r | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D r)},
        (F j).branch a r ∂ν) ∂ω)
      atTop (𝓝 (∫ a, (∫ r in {r | (choiceAddress D T a).2 < freeQuantile D r}, L.branch a r ∂ν) ∂ω)) := by
    have hBrB (j : ℕ) (z : AddressChoice X.history.vertices × ℝ) :
        ‖clockBranch D T (M.round j) (F j) z‖ ≤ B := by
      unfold clockBranch
      split
      · exact (hb j).2.2.2.1 z.1 z.2
      · simpa only [norm_zero] using hB
    have hBrL z : ‖clockBranch D T id L z‖ ≤ B :=
      le_of_tendsto (ht z).norm (.of_forall fun j => hBrB j z)
    have hi (j : ℕ) := Integrable.of_bound (hm j).2.2.2.1 B (.of_forall (hBrB j))
    have hiL : Integrable (clockBranch D T id L) (ω.prod ν) :=
      Integrable.of_bound (aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).2.2.2.1)
        (.of_forall ht)) B (.of_forall hBrL)
    have heq (j : ℕ) := clockBranch_integral D T (M.round j) (M.measurable j) (F j) (hi j)
    have heqL := clockBranch_integral D T id measurable_id L hiL
    simpa only [← heq, ← heqL, id_eq] using
      tendsto_bounded_integrals B (fun j => (hm j).2.2.2.1) hBrB ht
  have hInd : Tendsto (fun j => ∫ r, (F j).independent r ∂ν)
      atTop (𝓝 (∫ r, L.independent r ∂ν)) :=
    tendsto_bounded_integrals B (fun j => (hm j).2.2.2.2) (fun j => (hb j).2.2.2.2) hind
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [clock_score_eq]
    exact (((((hOld.sub (hFresh.const_mul 2)).add hSep).add hSame).add hBranch).add
      (hInd.const_mul D.s)).const_mul _
  · intro i
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).1 i) (.of_forall (hfresh i))
  · exact aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).2.1)
      (.of_forall fun z => hsep z.1 z.2)
  · exact aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).2.2.1)
      (.of_forall fun a => (hp (choiceAddress D T a).2).mul (hsame a))
  · exact aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).2.2.2.1) (.of_forall ht)
  · exact aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hm j).2.2.2.2) (.of_forall hind)

private theorem clock_affine (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (x : ℝ) (i : Fin ((D.N - 1) + 2)) (q : Level) :
    let R := clock.row D ζ color
    let t : ℝ := sourceParameter x
    (R x).clock i q = (1 - t) * (R 0).clock i q + t * (R 1).clock i q := by
  intro R t
  have ht : t ∈ Icc (0 : ℝ) 1 := (sourceParameter x).property
  have hclip : sourceAxis ζ color t = sourceAxis ζ color x := by
    unfold sourceAxis
    congr 1
    exact projIcc_of_mem _ ht
  have h0 := NumeratorCovariance.axis_clock_sub D ζ color
    (x := 0) (by simp) i q
  have h1 := NumeratorCovariance.axis_clock_sub D ζ color
    (x := 1) (by simp) i q
  have hx := NumeratorCovariance.axis_clock_sub D ζ color ht i q
  rw [hclip] at hx
  change (R 0).clock i q - _ = _ at h0
  change (R 1).clock i q - _ = _ at h1
  change (R x).clock i q - _ = _ at hx
  by_cases hi : i = probeSite D color
  · simp only [ite_eq_left hi] at h0 h1 hx
    linear_combination hx - (1 - t) * h0 - t * h1
  · simp only [ite_eq_right hi] at h0 h1 hx
    linear_combination hx - (1 - t) * h0 - t * h1

private theorem continuous_clock_coordinate (D : Trial) (ζ : SourceParameters)
    (color : Fin 2) (i : Fin ((D.N - 1) + 2)) (q : Level) :
    Continuous (fun r => (clock.row D ζ color r).clock i q) := by
  let R := clock.row D ζ color
  have he : (fun r => (R r).clock i q) = fun r =>
      (1 - (sourceParameter r : ℝ)) * (R 0).clock i q +
        (sourceParameter r : ℝ) * (R 1).clock i q :=
    funext fun r => clock_affine D ζ color r i q
  change Continuous (fun r => (R r).clock i q)
  rw [he]
  have ht : Continuous (fun x => (sourceParameter x : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc (h := (by norm_num : (0 : ℝ) ≤ 1)))
  exact ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)

private theorem uniform_clock_lipschitz
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) :
    ∃ C : Fin ((D.N - 1) + 2) → ℝ≥0, ∀ x i,
      LipschitzWith (C i) ((clock.row D ζ color x).clock i) := by
  let R := clock.row D ζ color
  have hR (x : ℝ) := clock.admissible D K tag domain ζ color x
  choose C₀ h₀ using fun i => ((hR 0).2.2.2 i).2.2
  choose C₁ h₁ using fun i => ((hR 1).2.2.2 i).2.2
  refine ⟨fun i => C₀ i + C₁ i, fun x i => ?_⟩
  let t : ℝ := sourceParameter x
  have ht : t ∈ Icc (0 : ℝ) 1 := (sourceParameter x).property
  have e : (R x).clock i = fun q => (1 - t) * (R 0).clock i q + t * (R 1).clock i q :=
    funext (clock_affine D ζ color x i)
  rw [e]
  apply (((lipschitzWith_smul (β := ℝ) (1 - t)).comp (h₀ i)).add
    ((lipschitzWith_smul (β := ℝ) t).comp (h₁ i))).weaken
  have left : ‖(1 - t)‖₊ ≤ 1 := by
    exact_mod_cast (show ‖(1 - t)‖ ≤ (1 : ℝ) by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1])
  have right : ‖t‖₊ ≤ 1 := by
    exact_mod_cast (show ‖t‖ ≤ (1 : ℝ) by simpa only [Real.norm_of_nonneg ht.1] using ht.2)
  exact add_le_add (by simpa using mul_le_mul_of_nonneg_right left (zero_le : 0 ≤ C₀ i))
    (by simpa using mul_le_mul_of_nonneg_right right (zero_le : 0 ≤ C₁ i))

private theorem continuous_cascade_family {m : ℕ} (R : ℝ → CascadeRow m)
    (g : Couplings m) (henergy : ∀ r, rowEnergy (R r) g 0 = rowEnergy (R 0) g 0)
    (hclock : ∀ i q, Continuous (fun r => (R r).clock i q))
    (a : Level) (n : ℕ) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (j : ℕ) :
    Continuous (fun z : ℝ × FiniteStateField (Configuration m) =>
      rowCascade (R z.1) g a n c j z.2) := by
  induction j with
  | zero =>
    simp only [rowCascade, henergy]
    exact (SpinGlass.AT.contDiff_gtStateLogPartition _).continuous.comp continuous_snd
  | succ j ih =>
    let v : ℝ → Fin m → ℝ≥0 := fun u => rowVariance (R u) (dyadicLevel a n (j + 1)) (dyadicLevel a n j)
    let L : ℝ → Field m →L[ℝ] FiniteStateField (Configuration m) :=
      fun u => (rowFieldEnergy m).comp (rowNoise (v u))
    have hv : Continuous v := by
      apply continuous_pi
      intro i
      change Continuous (fun u =>
        ((R u).clock i (dyadicLevel a n j) - (R u).clock i (dyadicLevel a n (j + 1))).toNNReal)
      exact continuous_real_toNNReal.comp ((hclock i _).sub (hclock i _))
    have hl : Continuous L := continuous_const.clm_comp (continuous_rowNoise.comp hv)
    change Continuous (fun z : ℝ × FiniteStateField (Configuration m) =>
      finiteStateGaussianStep (c j) (L z.1) (rowCascade (R z.1) g a n c j) z.2)
    exact continuous_finiteStateGaussianStep_family (c j)
      (fun z : ℝ × FiniteStateField (Configuration m) => rowCascade (R z.1) g a n c j)
      (ih.comp (continuous_fst.fst.prodMk continuous_snd))
      1 (fun z => rowCascade_lipschitz (R z.1) g a n c hc j)
      (fun z => L z.1) (hl.comp continuous_fst) Prod.snd continuous_snd

private theorem continuous_grid_family {m : ℕ} (R : ℝ → CascadeRow m)
    (g : Couplings m) (henergy : ∀ r, rowEnergy (R r) g 0 = rowEnergy (R 0) g 0)
    (hclock : ∀ i q, Continuous (fun r => (R r).clock i q))
    (hμ : ∀ r, (R r).μ = (R 0).μ) (a : Level) (n j : ℕ) :
    Continuous (fun z : ℝ × (Fin m → ℝ) => gridPotential (R z.1) g a n j z.2) := by
  let c := gridMass (R 0) a n
  have hc (j : ℕ) : 0 ≤ c j := Paper.parisiCDF_nonneg _ _
  have he := continuous_cascade_family R g henergy hclock a n c hc j
  have heq (r : ℝ) (y : Fin m → ℝ) : gridPotential (R r) g a n j y =
      rowCascade (R r) g a n c j (rowFieldEnergy m y) := by
    rw [gridPotential_eq_rowCascade]
    have hm : gridMass (R r) a n = c := by
      funext l
      change Paper.parisiCDF (R r).μ (dyadicLevel a n (l + 1)) =
        Paper.parisiCDF (R 0).μ (dyadicLevel a n (l + 1))
      rw [hμ r]
    rw [hm]
  simp_rw [heq]
  exact he.comp (continuous_fst.prodMk ((rowFieldEnergy m).continuous.comp continuous_snd))

private theorem continuous_clock_grid (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (g : Couplings ((D.N - 1) + 2)) (a : Level) (n j : ℕ) :
    Continuous (fun z : ℝ × (Fin ((D.N - 1) + 2) → ℝ) =>
      gridPotential (clock.row D ζ color z.1) g a n j z.2) := by
  exact continuous_grid_family (clock.row D ζ color) g (fun _ => rfl)
    (continuous_clock_coordinate D ζ color) (fun _ => rfl) a n j

private theorem continuous_clock_potential
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (g : Couplings ((D.N - 1) + 2)) (a : Level) :
    Continuous (fun z : ℝ × (Fin ((D.N - 1) + 2) → ℝ) =>
      rowPotential (clock.row D ζ color z.1) g a z.2) := by
  obtain ⟨C, hC⟩ := uniform_clock_lipschitz D K tag domain ζ color
  let U := fun j (z : ℝ × (Fin ((D.N - 1) + 2) → ℝ)) =>
    gridPotential (clock.row D ζ color z.1) g a (2 ^ j) (2 ^ j) z.2
  have hU : TendstoUniformly U
      (fun z => rowPotential (clock.row D ζ color z.1) g a z.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hlim : Tendsto (fun j : ℕ => (2 * rowClockBound C) * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one
        (show |(1 / 2 : ℝ)| < 1 by norm_num)).const_mul (2 * rowClockBound C)
    filter_upwards [hlim.eventually_lt_const hε] with j hj z
    have hr := clock.admissible D K tag domain ζ color z.1
    have hb := gridPotential_limit_bound _ hr C (hC z.1) g a z.2 j
    rw [Real.dist_eq, abs_sub_comm]
    exact hb.trans_lt hj
  exact hU.continuous (.of_forall fun j => continuous_clock_grid D ζ color g a (2 ^ j) (2 ^ j))

private theorem continuous_clock_field (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (a b : Level) (w : VectorBrownianSample ((D.N - 1) + 2))
    {y : ℝ → Fin ((D.N - 1) + 2) → ℝ} (hy : Continuous y) :
    Continuous (fun r => edgeField (clock.row D ζ color r) a (y r) w b) := by
  apply continuous_pi
  intro i
  exact (continuous_apply i |>.comp hy).add ((Paper.continuous_canonicalBrownian (w i)).comp
    (continuous_real_toNNReal.comp
      ((continuous_clock_coordinate D ζ color i b).sub (continuous_clock_coordinate D ζ color i a))))

private theorem clock_field_bound
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2)
    (C : Fin ((D.N - 1) + 2) → ℝ≥0)
    (hC : ∀ r i, LipschitzWith (C i) ((clock.row D ζ color r).clock i))
    (a : Level) (w : VectorBrownianSample ((D.N - 1) + 2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r q y, ‖edgeField (clock.row D ζ color r) a y w q‖ ≤ ‖y‖ + B := by
  let T : ℝ≥0 := 1 + ∑ i, C i
  let B := ∑ i, rowPathSize T (w i)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => rowPathSize_nonneg T (w i)
  refine ⟨B, hB, fun r q y => ?_⟩
  let R := clock.row D ζ color r
  have hR := clock.admissible D K tag domain ζ color r
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hB)]
  intro i
  have ha : 0 ≤ R.clock i a := by
    have h := (hR.2.2.2 i).2.1 (show (0 : Level) ≤ a from a.2.1)
    rwa [(hR.2.2.2 i).1] at h
  have hd : dist q (0 : Level) ≤ 1 := by
    change |(q : ℝ) - (0 : ℝ)| ≤ 1
    simpa only [sub_zero, abs_of_nonneg q.2.1] using q.2.2
  have hq : R.clock i q ≤ (C i : ℝ) := by
    have h := (hC r i).dist_le_mul q (0 : Level)
    change |R.clock i q - R.clock i 0| ≤ (C i : ℝ) * dist q (0 : Level) at h
    rw [(hR.2.2.2 i).1, sub_zero] at h
    exact (le_abs_self _).trans (h.trans (mul_le_of_le_one_right (C i).coe_nonneg hd))
  have htime : (R.clock i q - R.clock i a).toNNReal ≤ T := by
    have h := Real.toNNReal_mono ((sub_le_self (R.clock i q) ha).trans hq)
    rw [Real.toNNReal_coe] at h
    exact h.trans ((Finset.single_le_sum (fun j _ => show 0 ≤ C j from zero_le)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le))
  exact (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm y i)
    ((canonicalBrownian_le_pathSize T hT htime (w i)).trans
      (Finset.single_le_sum (fun j _ => rowPathSize_nonneg T (w j)) (Finset.mem_univ i))))

set_option maxHeartbeats 700000 in
private theorem continuous_clock_edge_weight
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (g : Couplings ((D.N - 1) + 2))
    (a b : Level) (w : VectorBrownianSample ((D.N - 1) + 2))
    {y : ℝ → Fin ((D.N - 1) + 2) → ℝ} (hy : Continuous y) :
    Continuous (fun r => edgeLogWeight (clock.row D ζ color r) g a b (y r) w) := by
  let R := clock.row D ζ color
  let m := (D.N - 1) + 2
  let ν := (freeMeasure D).restrict (Ioo a b)
  let U := fun r q => rowPotential (R r) g q (edgeField (R r) a (y r) w q)
  have hU (q : Level) : Continuous (fun r => U r q) := by
    let input : ℝ → ℝ × (Fin m → ℝ) := fun r => (r, edgeField (R r) a (y r) w q)
    have hin : Continuous input := continuous_id.prodMk (continuous_clock_field D ζ color a q w hy)
    change Continuous ((fun z : ℝ × (Fin m → ℝ) => rowPotential (R z.1) g q z.2) ∘ input)
    exact (continuous_clock_potential D K tag domain ζ color g q).comp hin
  have hR (r : ℝ) := clock.admissible D K tag domain ζ color r
  by_cases hab : a = b
  · have h0 (r : ℝ) : edgeLogWeight (R r) g a b (y r) w = 0 := by
      unfold edgeLogWeight
      exact ite_eq_left hab
    change Continuous (fun r => edgeLogWeight (R r) g a b (y r) w)
    simp only [h0]
    exact continuous_const
  obtain ⟨C, hC⟩ := uniform_clock_lipschitz D K tag domain ζ color
  obtain ⟨B, _, hB⟩ := clock_field_bound D K tag domain ζ color C hC a w
  have hInt : Continuous (fun r => ∫ q, U r q ∂ν) := by
    rw [continuous_iff_continuousAt]
    intro x
    let _ : IsFiniteMeasure (freeMeasure D) :=
      inferInstanceAs (IsFiniteMeasure (QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s))
    let _ : IsFiniteMeasure ν := inferInstance
    apply continuousAt_of_dominated
      (bound := fun _ => rowPotentialConst (R 0) C + ‖rowBondLinear (R 0)‖ * ‖g‖ +
        ‖rowFieldEnergy m‖ * (‖y x‖ + 1 + B))
    · exact .of_forall fun r => (measurable_edgePotential (R r) (hR r) a
        (g := fun _ => g) (x := fun _ => y r) (w := fun _ => w)
        measurable_const measurable_const measurable_const measurable_id).aestronglyMeasurable
    · filter_upwards [hy.continuousAt.norm.tendsto.eventually_lt_const
        (show ‖y x‖ < ‖y x‖ + 1 by linarith)] with r hr
      exact .of_forall fun q => by
        rw [Real.norm_eq_abs]
        exact (rowPotential_abs_bound (R r) (hR r) C (hC r) g q _).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            ((hB r q (y r)).trans (by linarith only [hr.le])) (norm_nonneg _)))
    · exact integrable_const _
    · exact .of_forall fun q => (hU q).continuousAt
  have hstart : Continuous (fun r => rowPotential (R r) g a (y r)) := by
    let input : ℝ → ℝ × (Fin m → ℝ) := fun r => (r, y r)
    have hin : Continuous input := continuous_id.prodMk hy
    change Continuous ((fun z : ℝ × (Fin m → ℝ) => rowPotential (R z.1) g a z.2) ∘ input)
    exact (continuous_clock_potential D K tag domain ζ color g a).comp hin
  change Continuous (fun r => edgeLogWeight (R r) g a b (y r) w)
  have he (r : ℝ) : edgeLogWeight (R r) g a b (y r) w =
      ((D.profile.val : Measure Level).real (Iio b)) * U r b -
        cdf D a * rowPotential (R r) g a (y r) - ∫ q, U r q ∂ν := by
    unfold edgeLogWeight
    rw [ite_eq_right hab]
    rfl
  simp_rw [he]
  exact (((hU b).const_mul ((D.profile.val : Measure Level).real (Iio b))).sub
    (hstart.const_mul (cdf D a))).sub hInt

set_option maxHeartbeats 700000 in
private theorem continuous_clock_normalizer
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) :
    Continuous (fun r => rootNormalizer (clock.row D ζ color r)) := by
  let R := clock.row D ζ color
  let m := (D.N - 1) + 2
  let U := fun r (g : Couplings m) => rowPotential (R r) g 0 0
  have hR (r : ℝ) := clock.admissible D K tag domain ζ color r
  obtain ⟨C, hC⟩ := uniform_clock_lipschitz D K tag domain ζ color
  change Continuous (fun r => ∫ g, Real.exp (D.s * U r g) ∂couplingLaw m)
  rw [continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound := fun g =>
    Real.exp (D.s * rowPotentialConst (R 0) C) *
      Real.exp ((D.s * ‖rowBondLinear (R 0)‖) * ‖g‖))
  · exact .of_forall fun r => (((Marked.measurable_rowPotential (R r)
      (fun i => ((hR r).2.2.2 i).2.1.measurable)).comp
        (measurable_id.prodMk (measurable_const (a := ((0 : Level), (0 : Fin m → ℝ)))))).const_mul
          D.s).exp.aestronglyMeasurable
  · exact .of_forall fun r => .of_forall fun g => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add, Real.exp_le_exp]
      have h := rowPotential_abs_bound (R r) (hR r) C (hC r) g 0 0
      simp only [norm_zero, mul_zero, add_zero] at h
      change |U r g| ≤ rowPotentialConst (R 0) C + ‖rowBondLinear (R 0)‖ * ‖g‖ at h
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) D.floorRange.1.le).trans_eq (by ring)
  · exact (integrable_exp_couplingNorm m (mul_nonneg D.floorRange.1.le
      (norm_nonneg (rowBondLinear (R 0))))).const_mul _
  · exact .of_forall fun g => (((continuous_clock_potential D K tag domain ζ color g 0).comp
      (continuous_id.prodMk continuous_const)).const_mul D.s).rexp.continuousAt

set_option maxHeartbeats 700000 in
private theorem continuous_clock_tree_weight
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (g : Couplings ((D.N - 1) + 2))
    (q : ℕ → Level) {d : ℕ} (T : FiniteTerminalGenealogy d)
    (z : FiniteTerminalGenealogy.Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) T)
    {y : ℝ → Fin ((D.N - 1) + 2) → ℝ} (hy : Continuous y) :
    Continuous (fun r => rowTreeWeight (clock.row D ζ color r) g q T (y r) z) := by
  let R := clock.row D ζ color
  induction T generalizing y with
  | leaf =>
    have hE (σ : SourceSpin D) : Continuous (fun r => rowEnergy (R r) g (y r) σ) := by
      change Continuous (fun r => rowEnergy (R 0) g (y r) σ)
      unfold rowEnergy
      exact (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hy).mul
        continuous_const).add continuous_const
    unfold rowTreeWeight rowGibbsWeight
    exact (hE z).rexp.div (continuous_finsetSum _ fun σ _ => (hE σ).rexp)
      (fun r => (rowPartition_pos (R r) g (y r)).ne')
  | fork S U ihS ihU =>
    simp only [rowTreeWeight]
    exact (ihS z.1 hy).mul (ihU z.2 hy)
  | @advance d U ih =>
    simp only [rowTreeWeight]
    exact (continuous_clock_edge_weight D K tag domain ζ color g (q (d + 1)) (q d) z.1 hy).rexp.mul
      (ih z.2 (continuous_clock_field D ζ color (q (d + 1)) (q d) z.1 hy))

private theorem continuous_weighted_probability_test {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℝ → Ω → ℝ) (P : Ω → ℝ) (B : ℝ)
    (hm : ∀ r, Measurable (W r)) (hw : ∀ r z, 0 ≤ W r z)
    (hc : ∀ z, Continuous (fun r => W r z)) (hprob : ∀ r, (∫ z, W r z ∂μ) = 1)
    (hP : Measurable P) (hB : ∀ z, ‖P z‖ ≤ B) :
    Continuous (fun r => ∫ z, W r z * P z ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let V := fun r z => min (W r z) (W x z)
  have hi (r : ℝ) := integrable_of_integral_eq_one (hprob r)
  have hmV r : Measurable (V r) := (hm r).min (hm x)
  have hBV r z : ‖V r z‖ ≤ W x z := by
    rw [Real.norm_of_nonneg (le_min (hw r z) (hw x z))]
    exact min_le_right _ _
  have hiV r : Integrable (V r) μ := (hi x).mono' (hmV r).aestronglyMeasurable (.of_forall (hBV r))
  have hV : ContinuousAt (fun r => ∫ z, V r z ∂μ) x :=
    continuousAt_of_dominated (.of_forall fun r => (hmV r).aestronglyMeasurable)
      (.of_forall fun r => .of_forall (hBV r)) (hi x)
      (.of_forall fun z => ((hc z).min continuous_const).continuousAt)
  have hVx : (∫ z, V x z ∂μ) = 1 := by simpa only [V, min_self] using hprob x
  have hdist (r : ℝ) : (∫ z, ‖W r z - W x z‖ ∂μ) = 1 + 1 - 2 * (∫ z, V r z ∂μ) := by
    have he (z : Ω) : ‖W r z - W x z‖ = (W r z + W x z) - 2 * V r z := by
      rw [Real.norm_eq_abs]
      rcases le_total (W r z) (W x z) with h | h
      · simp only [V, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · simp only [V, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    simp_rw [he]
    have hsum : Integrable (fun z => W r z + W x z) μ := (hi r).add (hi x)
    rw [integral_sub hsum ((hiV r).const_mul 2), integral_add (hi r) (hi x), integral_const_mul,
      hprob r, hprob x]
  have hlim : Tendsto (fun r => B * (∫ z, ‖W r z - W x z‖ ∂μ)) (𝓝 x) (𝓝 0) := by
    simp_rw [hdist]
    have h := (hV.tendsto.const_mul 2).const_sub (1 + 1 : ℝ)
    rw [hVx] at h
    convert h.const_mul B using 1
    norm_num
  change Tendsto (fun r => ∫ z, W r z * P z ∂μ) (𝓝 x) (𝓝 (∫ z, W x z * P z ∂μ))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun r => norm_nonneg _) (fun r => ?_) hlim
  have hiP (r : ℝ) := (hi r).mul_bdd hP.aestronglyMeasurable (.of_forall hB)
  rw [← integral_sub (hiP r) (hiP x)]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  apply integral_mono ((hiP r).sub (hiP x)).norm (((hi r).sub (hi x)).norm.const_mul B)
  intro z
  change ‖W r z * P z - W x z * P z‖ ≤ B * ‖W r z - W x z‖
  rw [← sub_mul, norm_mul, mul_comm B]
  exact mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _)

set_option maxHeartbeats 900000 in

private theorem continuous_clock_value
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (Y : RawTreeTest D) :
    Continuous (fun r => value (clock.row D ζ color r) Y) := by
  let R := clock.row D ζ color
  let G := Y.history.original
  let m := (D.N - 1) + 2
  let μ := referenceTreeLaw m Y.arity Y.history
  let W := fun r (z : RowRecord m Y.arity Y.history) =>
    oldWeight (R r) z.1 * rowTreeWeight (R r) z.1 G.level G.tree 0 z.2
  let P := fun z : RowRecord m Y.arity Y.history =>
    Y.test (fun i => spinAt (G.labels i) z.2)
  have hr (r : ℝ) := clock.admissible D K tag domain ζ color r
  have hm (r : ℝ) : Measurable (W r) := ((measurable_oldWeight (R r) (hr r)).comp
    measurable_fst).mul (measurable_rowTreeWeight (R r) (hr r) G.level G.tree measurable_fst
      measurable_const measurable_snd)
  have hw (r z) : 0 ≤ W r z :=
    mul_nonneg (oldWeight_nonneg (R r) (hr r) z.1)
      (rowTreeWeight_nonneg (R r) z.1 G.level G.tree 0 z.2)
  have hn (r : ℝ) := (normalizedRowLawsV3.1 _ _ (hr r)).2.2.2.2.2.2.1
  have hc (z) : Continuous (fun r => W r z) := by
    have ho : Continuous (fun r => oldWeight (R r) z.1) := by
      unfold oldWeight
      exact (((continuous_clock_potential D K tag domain ζ color z.1 0).comp
        (continuous_id.prodMk continuous_const)).const_mul D.s).rexp.div
          (continuous_clock_normalizer D K tag domain ζ color) (fun r => (hn r).ne')
    exact ho.mul (continuous_clock_tree_weight D K tag domain ζ color z.1 G.level G.tree z.2
      continuous_const)
  have he (r : ℝ) (f : RowRecord m Y.arity Y.history → ℝ) :
      (∫ z, f z ∂rawLaw (R r) G.level G.tree) = ∫ z, W r z * f z ∂μ := by
    rw [rawLaw_eq_density _ (hr r),
      integral_withDensity_eq_integral_toReal_smul (hm r).ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top) f]
    exact integral_congr_ae (.of_forall fun z => by
      dsimp only
      rw [ENNReal.toReal_ofReal (hw r z), smul_eq_mul])
  have hmass (r : ℝ) : (∫ z, W r z ∂μ) = 1 := by
    let _ : IsProbabilityMeasure (rawLaw (R r) G.level G.tree) :=
      (normalizedRowLawsV3.1 _ _ (hr r)).2.2.2.2.2.2.2 _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
    simpa only [mul_one, integral_const, probReal_univ, one_smul] using (he r (fun _ => 1)).symm
  have hmP : Measurable P := (measurable_of_finite Y.test).comp
    (Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd)
  obtain ⟨B, hB⟩ := (Set.finite_range (fun σ => ‖Y.test σ‖)).bddAbove
  change Continuous (fun r => ∫ z, P z ∂rawLaw (R r) G.level G.tree)
  simp_rw [he]
  exact continuous_weighted_probability_test μ W P B hm hw hc hmass hmP
    (fun z => hB ⟨_, rfl⟩)

private theorem continuous_bounded_integral {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Level → Ω → ℝ} (B : ℝ)
    (hm : ∀ r, AEStronglyMeasurable (F r) μ) (hb : ∀ r z, ‖F r z‖ ≤ B)
    (hc : ∀ z, Continuous (fun r => F r z)) :
    Continuous (fun r => ∫ z, F r z ∂μ) :=
  continuous_iff_continuousAt.mpr fun r =>
    tendsto_bounded_integrals B hm hb (fun z => (hc z).tendsto r)

set_option maxHeartbeats 900000 in

private theorem continuous_clock_score_of_sections
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D)
    (A : AddressedSource D X.history)
    (sections : ∀ j x, x ∈ Icc (0 : ℝ) 1 → RoundedClockSectionsV5 ζ color X A j x) :
    ContinuousOn (clock.score D ζ color X A) (Icc 0 1) := by
  by_cases hz : incidentVariance D = 0
  · exact (retained_zero_variance D hz ζ color X A).2
  let T := X.history.skeleton
  let R := clock.row D ζ color
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D T
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  let L := fun (x : Level) => clockSlots X A color (extendedMean D) (value (R (x : ℝ)))
  have hm (x : Level) : ClockSections D T (fun q => cdf D q) id (L x) :=
    (rounded_clock_score_limit D K tag domain hz ζ color X A x
      (fun j => sections j x x.property)).2
  have hv (Y : RawTreeTest D) : Continuous (fun x : Level => value (R (x : ℝ)) Y) :=
    (continuous_clock_value D K tag domain ζ color Y).comp continuous_subtype_val
  have hi (S : AddressedAppend X.history) : Continuous (fun x : Level =>
      pairWeight S.after.original S.first S.second (extendedMean D) *
        value (R (x : ℝ)) (X.insert S (pairSpins D color))) :=
    (hv _).const_mul _
  have hval (x : Level) (Y : RawTreeTest D) (b : ℝ) (hb : ∀ σ, ‖Y.test σ‖ ≤ b) :
      ‖value (R (x : ℝ)) Y‖ ≤ b :=
    normalized_value_bound D _ (clock.admissible D K tag domain ζ color x)
      Y.history.original Y.test b hb
  have hw (_ : Level) (q : Level) : ‖extendedMean D q‖ ≤ 1 := by
    obtain ⟨ha, hb⟩ := extendedMean_mem_unit D q
    simpa only [Real.norm_of_nonneg ha] using hb
  obtain ⟨B, hB, hb⟩ := clockSlots_bound X A color (fun (x : Level) => value (R (x : ℝ))) hval hw
  have hOld : Continuous (fun x : Level =>
      ∑ i : Fin X.arity, ∑ l : Fin X.arity, if i = l then 0 else (L x).oldPair i l) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro l _
    by_cases h : i = l
    · simp only [h, ite_true]
      exact continuous_const
    · simpa only [L, clockSlots, ite_eq_right h, dite_eq_left h] using hi (A.oldPair i l h)
  have hFresh : Continuous (fun x : Level => ∑ i : Fin X.arity, ∫ a, (L x).oldFresh i a ∂ω) :=
    continuous_finsetSum _ fun i _ => continuous_bounded_integral B (fun x => (hm x).1 i)
      (fun x => (hb x).1 i) (fun a => hi (A.oldFresh i a))
  have hSep : Continuous (fun x : Level => ∫ a, (∫ b, (L x).separate a b ∂ω) ∂ω) := by
    have hInt (x : Level) : Integrable (Function.uncurry (L x).separate) (ω.prod ω) :=
      Integrable.of_bound (hm x).2.1 B (.of_forall fun z => (hb x).2.1 z.1 z.2)
    simp_rw [integral_integral (hInt _)]
    exact continuous_bounded_integral B (fun x => (hm x).2.1)
      (fun x z => (hb x).2.1 z.1 z.2) (fun z => hi (A.separate z.1 z.2))
  have hSame : Continuous (fun x : Level => ∫ a, cdf D (choiceAddress D T a).2 * (L x).same a ∂ω) := by
    apply continuous_bounded_integral B (fun x => (hm x).2.2.1) ?_
      (fun a => (hi (A.same a)).const_mul (cdf D (choiceAddress D T a).2))
    intro x a
    change ‖cdf D (choiceAddress D T a).2 * (L x).same a‖ ≤ B
    unfold cdf
    rw [norm_mul, Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_right (Paper.parisiCDF_le_one _ _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using (hb x).2.2.1 a)
  have hBranch : Continuous (fun x : Level =>
      ∫ a, (∫ r in {r | (choiceAddress D T a).2 < freeQuantile D r}, (L x).branch a r ∂ν) ∂ω) := by
    have hBrB (x : Level) (z : AddressChoice X.history.vertices × ℝ) :
        ‖clockBranch D T id (L x) z‖ ≤ B := by
      unfold clockBranch
      split
      · exact (hb x).2.2.2.1 z.1 z.2
      · simpa only [norm_zero] using hB
    have hInt (x : Level) := Integrable.of_bound (hm x).2.2.2.1 B (.of_forall (hBrB x))
    have he (x : Level) := clockBranch_integral D T id measurable_id (L x) (hInt x)
    have hc (z : AddressChoice X.history.vertices × ℝ) :
        Continuous (fun x : Level => clockBranch D T id (L x) z) := by
      by_cases h : (choiceAddress D T z.1).2 < freeQuantile D z.2
      · simpa only [clockBranch, id_eq, ite_eq_left h, L, clockSlots] using hi (A.branch z.1 z.2)
      · simp only [clockBranch, id_eq, ite_eq_right h]
        exact continuous_const
    simpa only [← he, id_eq] using continuous_bounded_integral B
      (fun x => (hm x).2.2.2.1) hBrB hc
  have hInd : Continuous (fun x : Level => ∫ r, (L x).independent r ∂ν) :=
    continuous_bounded_integral B (fun x => (hm x).2.2.2.2) (fun x => (hb x).2.2.2.2)
      (fun r => (hv X).mul ((hv (rawIndependentTest D (A.independent r) (pairSpins D color))).const_mul _))
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : Level => clock.score D ζ color X A x)
  simp_rw [clock_score_eq X A ζ color]
  exact (((((hOld.sub (hFresh.const_mul 2)).add hSep).add hSame).add hBranch).add
    (hInd.const_mul D.s)).const_mul _

@[expose] public def ClockRoundedRankSectionsV5 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  incidentVariance D ≠ 0 → ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D),
  0 < X.arity → ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A →
  ∀ j x, x ∈ Icc (0 : ℝ) 1 → RoundedClockSectionsV5 ζ color X A j x

@[expose] public def ClockRoundedSlopeRemainderV5 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
  incidentVariance D ≠ 0 → ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D),
  0 < X.arity → ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A →
  ∀ x ∈ Icc (0 : ℝ) 1,
    Tendsto (fun j => profileSlope (PartialVarianceDirection.clock.profile D ζ color X) j x -
      roundedClockScoreV5 ζ color X A j x) atTop (𝓝 0)

public theorem clockRoundedSlopeRemainder_of_finiteV5
    (D : Trial) (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D)
    (A : AddressedSource D X.history) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1)
    (finite : ∀ j, HasDerivWithinAt (PartialVarianceDirection.clock.profile D ζ color X j)
      (roundedClockScoreV5 ζ color X A j x) (Icc 0 1) x) :
    Tendsto (fun j => profileSlope (PartialVarianceDirection.clock.profile D ζ color X) j x -
      roundedClockScoreV5 ζ color X A j x) atTop (𝓝 0) := by
  have h (j : ℕ) : profileSlope (PartialVarianceDirection.clock.profile D ζ color X) j x =
      roundedClockScoreV5 ζ color X A j x :=
    (finite j).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  simp only [h, sub_self, tendsto_const_nhds]

public theorem clockRetainedScores_of_roundedV5
    (sections : ClockRoundedRankSectionsV5) (remainder : ClockRoundedSlopeRemainderV5) :
    ClockNormalizedRetainedScoresV4 := by
  intro D K tag domain ζ color X hk A hA
  by_cases hz : incidentVariance D = 0
  · exact retained_zero_variance D hz ζ color X A
  have hs := sections D K tag domain hz ζ color X hk A hA
  refine ⟨?_, continuous_clock_score_of_sections D K tag domain ζ color X A hs⟩
  intro x hx
  have hRank := (rounded_clock_score_limit D K tag domain hz ζ color X A x (fun j => hs j x hx)).1
  have hError := remainder D K tag domain hz ζ color X hk A hA x hx
  simpa only [Pi.add_apply, sub_add_cancel, zero_add] using hError.add hRank

end SKUpper.Marked.ClockRetained
