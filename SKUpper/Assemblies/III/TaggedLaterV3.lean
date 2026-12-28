module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Statements.III.PhysicalColumnScalarFlow
public import SKUpper.Definitions.Tree
public import SKUpper.Definitions.Restarts
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Statements.III.TaggedTransportV2
public import SKUpper.Marked.ContinuationProtected
public import SKUpper.Marked.ContinuationAnalytic
import SKUpper.Marked.ActualRow
import SKUpper.Marked.ClusterInternalPaths
import SKUpper.Marked.Potential
import SKUpper.Marked.SourceChargeFuture
import FourPapersCommon.WeakTimeLipschitz
import FRSB.FiniteTimeHierarchy
import QuantitativeFollowup.ParisiContinuousTime
import QuantitativeFollowup.ScalarFiniteMarkedDensity

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open scoped BigOperators Classical NNReal ENNReal Topology ContDiff

namespace SKUpper.TaggedLaterV3

private theorem taggedClock {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (variance : VarianceMapTransportStatement) (htag : tag ≠ .ordinary)
    (hD : SectionFive D K tag) : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
  have h := variance D K tag hD
  cases tag with
  | ordinary => exact (htag rfl).elim
  | hard => exact h
  | middle => exact h

private theorem responseScalarRow_admissible (D : Trial)
    (hD : VarianceClockGeometry D ∧ VarianceClockMassTransport D) :
    AdmissibleRow (responseScalarRow D) := by
  let d := scalarSpeed D
  have hd : 0 ≤ d := hD.1.2.2.1.le
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩,
    hD.2.2.1, fun _ => le_rfl, fun _ => ?_⟩
  change d * ((0 : Level) : ℝ) = 0 ∧ Monotone (fun q : Level => d * (q : ℝ)) ∧
    ∃ C : ℝ≥0, LipschitzWith C (fun q : Level => d * (q : ℝ))
  refine ⟨mul_zero _, fun _ _ hab => mul_le_mul_of_nonneg_left hab hd, ⟨‖d‖₊, ?_⟩⟩
  apply LipschitzWith.of_dist_le_mul
  intro p q
  change dist (d * (p : ℝ)) (d * (q : ℝ)) ≤ ‖d‖ * dist (p : ℝ) (q : ℝ)
  rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.norm_eq_abs]

private theorem responseScalarLaw_probability (rows : RowKernelStatement) {D : Trial}
    (hD : VarianceClockGeometry D ∧ VarianceClockMassTransport D) {k : ℕ}
    (G : OriginalTree k) :
    IsProbabilityMeasure (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree) := by
  have hg := hD.1.2.2.2.2.1
  have h0 := hD.1.2.2.2.2.2.1
  have h1 := hD.1.2.2.2.2.2.2.1
  exact (rows 1 _ (responseScalarRow_admissible D hD)).2.2.2.2.2.2.2 _ _ _
    (by simp [G.schedule.2.1, h1])
    (fun _ _ h => hg.monotone (G.schedule.1 h))
    (by simp [G.schedule.2.2, h0])

private theorem retimedProtectedSchedule (D : Trial)
    (hD : VarianceClockGeometry D) (p q : Level) :
    varianceMap D ∘ protectedSchedule p q =
      protectedSchedule (varianceMap D p) (varianceMap D q) := by
  have h0 := hD.2.2.2.2.2.1
  have h1 := hD.2.2.2.2.2.2.1
  funext n
  rcases n with _ | _ | _ | n <;> simp [protectedSchedule, h0, h1]

private theorem retimedSingleForkSchedule (D : Trial)
    (hD : VarianceClockGeometry D) (p : Level) :
    varianceMap D ∘ singleForkSchedule p = singleForkSchedule (varianceMap D p) := by
  have h0 := hD.2.2.2.2.2.1
  have h1 := hD.2.2.2.2.2.2.1
  funext n
  rcases n with _ | _ | n <;> simp [singleForkSchedule, h0, h1]

private theorem freeMeasure_atomless (source : CompensatedSourceMarkedLimitWithAtomsStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (hD : SectionFive D K tag) (p : Level) : freeMeasure D {p} = 0 := by
  have hp := (source.2.2.2 D K tag ⟨hD.1, hD.2.1, hD⟩ htag).1 p
  rw [freeMeasure, ← parisiFreeQuantile_printed_open_map,
    Measure.map_apply (parisiFreeQuantile_measurable D.profile.val D.s) (measurableSet_singleton p)]
  change (freeRanks D.s) (freeQuantile D ⁻¹' {p}) = 0
  simpa only [preimage, mem_singleton_iff, not_ne_iff] using ae_iff.1 hp

private theorem rankTailMass (D : Trial) (p : Level) :
    (freeRanks D.s).real {w | p < freeQuantile D w} = 1 - cdf D p := by
  have h := Marked.cdf_add_strictFuture_mass D p
  suffices htail : (freeMeasure D).real (Ioi p) = (freeRanks D.s).real {w | p < freeQuantile D w} by
    linarith
  unfold Measure.real freeMeasure
  rw [← parisiFreeQuantile_printed_open_map,
    Measure.map_apply (parisiFreeQuantile_measurable D.profile.val D.s) measurableSet_Ioi]
  rfl

public theorem unusedChildRankContribution (flow : PhysicalColumnScalarFlowProductStatement)
    {D : Trial} (hN : 2 ≤ D.N) (geometry : VarianceClockGeometry D) (p : Level) (x : ℝ) :
    let a := (varianceMap D p : ℝ)
    let u := scalarColumnGradient D
    u a x - (∫ w in {w | p < freeQuantile D w},
      scalarColumnTransition D a (varianceMap D (freeQuantile D w))
        (u (varianceMap D (freeQuantile D w))) x ∂freeRanks D.s) = cdf D p * u a x := by
  dsimp only
  let a := varianceMap D p
  let u := scalarColumnGradient D
  let S := {w | p < freeQuantile D w}
  have hS : MeasurableSet S :=
    (parisiFreeQuantile_measurable D.profile.val D.s) measurableSet_Ioi
  have hmono := geometry.2.2.2.2.1.monotone
  have he (w : ℝ) (hw : w ∈ S) :
      scalarColumnTransition D a (varianceMap D (freeQuantile D w))
        (u (varianceMap D (freeQuantile D w))) x = u a x := by
    let b := varianceMap D (freeQuantile D w)
    exact ((flow.2.2 D hN).2 a b x a.property.1
      (hmono (show p < freeQuantile D w from hw).le) b.property.2).2.1
  change u a x - (∫ w in S, _ ∂freeRanks D.s) = _
  rw [setIntegral_congr_fun hS he, setIntegral_const, smul_eq_mul, rankTailMass D p]
  ring

private theorem scalarPairMoment_integrable (rows : RowKernelStatement) {D : Trial}
    (hD : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (a b : Fin k) (B : Finset (Fin 3)) :
    let G := X.history.original
    let P := rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree
    Integrable (fun z => ∏ n ∈ B,
      let ij := X.pair a b n
      let ε := fun i => spinAt (T := G.tree) (E := VectorBrownianSample 1)
        (S := Configuration 1) (G.labels i) z.2
      Paper.spinSign (ε ij.1 0) * Paper.spinSign (ε ij.2 0)) P := by
  dsimp only
  let G := X.history.original
  let P := rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree
  let _ : IsProbabilityMeasure P := responseScalarLaw_probability rows hD G
  let spin (i : Fin X.arity) (z : RowRecord 1 X.arity X.history) : ℝ :=
    Paper.spinSign (spinAt (T := G.tree) (E := VectorBrownianSample 1)
      (S := Configuration 1) (G.labels i) z.2 0)
  have hspin (i : Fin X.arity) : Measurable (spin i) :=
    (measurable_of_finite Paper.spinSign).comp ((measurable_pi_apply 0).comp
      ((measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd))
  have hnorm (i : Fin X.arity) (z : RowRecord 1 X.arity X.history) : ‖spin i z‖ = 1 := by
    unfold spin
    cases spinAt (T := G.tree) (E := VectorBrownianSample 1)
      (S := Configuration 1) (G.labels i) z.2 0 <;> norm_num [Paper.spinSign]
  apply (integrable_const (μ := P) (1 : ℝ)).mono'
  · exact (Finset.measurable_prod _ fun n _ =>
      (hspin (X.pair a b n).1).mul (hspin (X.pair a b n).2)).aestronglyMeasurable
  · exact .of_forall fun z => by
      change ‖∏ n ∈ B, spin (X.pair a b n).1 z * spin (X.pair a b n).2 z‖ ≤ 1
      simp only [norm_prod, norm_mul, hnorm, mul_one, Finset.prod_const_one, le_refl]

private theorem normalizedScheduleKernels (rows : RowKernelStatement) {m : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (Q : ℕ → Level) (hQ : Antitone Q) :
    (∀ d, IsMarkovKernel (rowScheduleKernel R Q d)) ∧
    ∀ d (z : RowEntrance m), rowScheduleKernel R Q d z = freshEdge R z.1 (Q (d + 1)) (Q d) z.2 := by
  have hc (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
  have hU := Marked.measurable_rowPotential R hc
  exact ⟨rowScheduleKernel_markov R Q hc hU (rows m R hR).2.2.2.2.1 hQ,
    rowScheduleKernel_apply R Q hc hU⟩

public theorem responseProtectedSpinLaw (rows : RowKernelStatement) {D : Trial}
    (hD : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (p q : Level) (hqp : q ≤ p) :
    let R := responseScalarRow D
    let a := varianceMap D p
    let b := varianceMap D q
    let edge := rowScheduleKernel R (protectedSchedule a b)
    (rawLaw R (varianceMap D ∘ protectedSchedule p q) protectedTree).map
      (fun z => ((z.1, z.2.1), spins protectedTree z.2)) =
      (rowRoot R ⊗ₘ rowPrefixKernel (edge 2)) ⊗ₘ
        (protectedSpinKernel R a b edge).comap (rowPrefixEntrance R 0 b)
          (measurable_rowPrefixEntrance R 0 b) := by
  dsimp only
  rw [retimedProtectedSchedule D hD.1]
  let _ := (rows 1 _ (responseScalarRow_admissible D hD)).1
  have hmono := hD.1.2.2.2.2.1.monotone
  have hQ := (Marked.protectedSchedule_antitone_iff _ _).2 (hmono hqp)
  obtain ⟨he, ha⟩ := normalizedScheduleKernels rows _ (responseScalarRow_admissible D hD) _ hQ
  exact rawLaw_protected_spins _ _ _ _ he ha

public theorem responseProtectedTieSpinLaw (rows : RowKernelStatement) {D : Trial}
    (hD : VarianceClockGeometry D ∧ VarianceClockMassTransport D) (p : Level) :
    let R := responseScalarRow D
    let a := varianceMap D p
    let edge := rowScheduleKernel R (protectedSchedule a a)
    let pair := rowLeafFrom R a (edge 0) ×ₖ rowLeafFrom R a (edge 0)
    (rawLaw R (varianceMap D ∘ protectedSchedule p p) protectedTree).map
      (fun z => ((z.1, z.2.1), spins protectedTree z.2)) =
      (rowRoot R ⊗ₘ rowPrefixKernel (edge 2)) ⊗ₘ
        (pair ×ₖ pair).comap (rowPrefixEntrance R 0 a) (measurable_rowPrefixEntrance R 0 a) := by
  dsimp only
  rw [retimedProtectedSchedule D hD.1]
  let _ := (rows 1 _ (responseScalarRow_admissible D hD)).1
  have hQ := (Marked.protectedSchedule_antitone_iff (varianceMap D p) _).2 le_rfl
  obtain ⟨he, ha⟩ := normalizedScheduleKernels rows _ (responseScalarRow_admissible D hD) _ hQ
  exact rawLaw_protected_spins_tie _ _ _ he ha

private theorem singleFork_namedMark {D : Trial} {p : Level} (A : singleForkAppendsChoice D p) :
    let H := A.val.base
    ∃ M ∈ H.marks, M.rank = none ∧ H.skeleton.level M.vertex = p ∧
      ∀ J ∈ H.marks, J = M := by
  dsimp only
  let H := A.val.base
  obtain ⟨⟨hs, hG⟩, ⟨M, hM, hn, hr, hpoint⟩, hnext⟩ := A.property
  have hpath : fieldNodeDepth H.original.tree [.advance] = some 1 := by
    rw [hG]
    rfl
  have hp : H.skeleton.level M.vertex = p := by
    have hloc := (H.contraction.location _ _ hpath).2
    rw [hpoint, hG] at hloc
    exact hloc
  refine ⟨M, hM, hr, hp, fun J hJ => H.marksNamed J hJ M hM ?_⟩
  have hj := H.marksBelow J hJ
  change H.nextMark = 1 at hnext
  omega

private theorem protected_laterMark {D : Trial} {p q : Level} (A : protectedAppendsChoice D p q) :
    let H := A.val.base
    ∃ M ∈ H.marks, M.rank = none ∧ H.skeleton.level M.vertex = p ∧
      ∀ J ∈ H.marks, H.skeleton.level J.vertex = p → J.vertex = M.vertex := by
  dsimp only
  let H := A.val.base
  obtain ⟨⟨hs, hG⟩, ⟨E, hE, hEn, _, hEpoint⟩,
    ⟨M, hM, hMn, hr, hMpoint⟩, hnext⟩ := A.property
  have hearly : fieldNodeDepth H.original.tree [.advance] = some 2 := by
    rw [hG]
    rfl
  have hlate : fieldNodeDepth H.original.tree [.advance, .left, .advance] = some 1 := by
    rw [hG]
    rfl
  have hp : H.skeleton.level M.vertex = p := by
    have hloc := (H.contraction.location _ _ hlate).2
    rw [hMpoint, hG] at hloc
    exact hloc
  have hq : H.skeleton.level E.vertex = q := by
    have hloc := (H.contraction.location _ _ hearly).2
    rw [hEpoint, hG] at hloc
    exact hloc
  refine ⟨M, hM, hr, hp, fun J hJ hJp => ?_⟩
  have hj := H.marksBelow J hJ
  change H.nextMark = 2 at hnext
  have hname : J.name = M.name ∨ J.name = E.name := by omega
  rcases hname with hm | he
  · rw [H.marksNamed J hJ M hM hm]
  · have hJE := H.marksNamed J hJ E hE he
    rw [hJE, hq] at hJp
    have ht : H.original.level 2 = H.original.level 1 := by
      rw [hG]
      exact hJp
    have h := Marked.prefix_sameLevel_samePoint H.contraction [.advance] [.left, .advance]
      hearly hlate ht
    change H.contraction.point [.advance, .left, .advance] = H.contraction.point [.advance] at h
    rw [hMpoint, hEpoint] at h
    exact (congrArg HistoryMark.vertex hJE).trans (congrArg Prod.fst h).symm

private def originalMarkAt {k : ℕ} (H : HistoryTree k) (v : Fin (H.vertices + 1)) : Prop :=
  ∃ M, H.marks.find? (fun M => decide (M.vertex = v)) = some M ∧ M.rank = none

private theorem originalMarkAt_after_append {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {extra : List (HistoryMark B.after.vertices)} (h : AppendMarks B extra)
    (hr : ∀ M ∈ extra, M.rank ≠ none) (v : Fin (B.after.vertices + 1)) :
    originalMarkAt B.after v ↔ ∃ u, B.keep.vertex u = v ∧ originalMarkAt H u := by
  let lift : HistoryMark H.vertices → HistoryMark B.after.vertices :=
    fun M => ⟨M.name, M.rank, B.keep.vertex M.vertex⟩
  let find := fun M : HistoryMark B.after.vertices => decide (M.vertex = v)
  have hfind : B.after.marks.find? find =
      ((H.marks.find? (find ∘ lift)).map lift).or (extra.find? find) := by
    rw [h.2, List.find?_append, List.find?_map]
  have hx : ∀ M, extra.find? find = some M → M.rank ≠ none :=
    fun M hM => hr M (List.mem_of_find?_eq_some hM)
  have hinj : Function.Injective B.keep.vertex := by
    intro a b hab
    apply H.vertexKeyInjective
    rw [← B.keep.vertex_key a, ← B.keep.vertex_key b, hab]
  by_cases hv : ∃ u, B.keep.vertex u = v
  · obtain ⟨u, hu⟩ := hv
    have hf : find ∘ lift = (fun M => decide (M.vertex = u)) := by
      funext M
      simp [find, lift, ← hu, hinj.eq_iff]
    have ht : (∃ u', B.keep.vertex u' = v ∧ originalMarkAt H u') ↔ originalMarkAt H u := by
      refine ⟨?_, fun hm => ⟨u, hu, hm⟩⟩
      rintro ⟨u', hu', hm⟩
      exact (hinj (hu'.trans hu.symm)) ▸ hm
    rw [ht, originalMarkAt, originalMarkAt,
      show (fun M => decide (M.vertex = v)) = find from rfl, hfind, hf]
    cases hf' : H.marks.find? (fun M => decide (M.vertex = u)) with
    | none =>
      simp only [Option.map_none, Option.none_or, reduceCtorEq, false_and, exists_false, iff_false]
      rintro ⟨M, hM, hMr⟩
      exact hx M hM hMr
    | some M => simp [lift]
  · have hf : H.marks.find? (find ∘ lift) = none := by
      apply List.find?_eq_none.2
      intro M _
      simpa [find, lift] using fun hm => hv ⟨M.vertex, hm⟩
    refine iff_of_false ?_ (fun ⟨u, hu, _⟩ => hv ⟨u, hu⟩)
    rintro ⟨M, hM, hMr⟩
    change B.after.marks.find? find = some M at hM
    rw [hfind, hf] at hM
    exact hx M hM hMr

private theorem splitState_eq_optimal (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (p : Level) (sample : Paper.BrownianSample) :
    parisiPhysicalSplitState β 0 μ p sample = FRSB.optimalStateReal β μ sample p := by
  rw [parisiPhysicalSplitState_eq_selected β hβ,
    Paper.selectedParisiItoState_eq β 0 hβ μ
      (by simpa only [Real.coe_toNNReal _ p.property.1] using p.property.2),
    Real.coe_toNNReal _ p.property.1, ← FRSB.optimalStateReal_eq_selected β hβ μ]

private theorem scalarTransition_at_levels (D : Trial) (a b : Level)
    (hab : (a : ℝ) ≤ b) (f : ℝ → ℝ) (x : ℝ) :
    scalarColumnTransition D a b f x =
      scalarTransitionExpectation (Real.sqrt (scalarSpeed D)) (imageProfile D) a b hab f x := by
  unfold scalarColumnTransition
  simp only [projIcc_val, dite_eq_left hab]

public theorem taggedCurvature_eq_transition (D : Trial) (hd : 0 < scalarSpeed D) (p : Level) :
    let w := (varianceMap D p : ℝ)
    let u := scalarColumnGradient D w
    taggedScalarCurvatureIntegral D p =
      4 * scalarColumnTransition D 0 w
        (fun x => deriv (deriv u) x ^ 2 - 2 * cdf D p * deriv u x ^ 3) 0 := by
  dsimp only
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let w := varianceMap D p
  let C := FRSB.parisiSpatialJet β μ 2 w
  let D₃ := FRSB.parisiSpatialJet β μ 3 w
  let f := fun x => D₃ x ^ 2 - 2 * cdf D p * C x ^ 3
  have hβ : β ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hm (j : ℕ) : Continuous (fun x => FRSB.parisiSpatialJet β μ (j + 1) w x) :=
    (FRSB.continuous_parisiSpatialJet_succ β μ j).comp (continuous_const.prodMk continuous_id)
  have hf : Measurable f := ((hm 2).measurable.pow_const 2).sub
    (((hm 1).measurable.pow_const 3).const_mul _)
  let K := fun j => ‖Paper.bcfSpatialDerivative (Paper.parisiGradientBCF β μ) j‖
  have hn (x : ℝ) : ‖f x‖ ≤ K 2 ^ 2 + ‖2 * cdf D p‖ * K 1 ^ 3 := by
    have hC : ‖C x‖ ≤ K 1 := FRSB.norm_parisiSpatialJet_succ_le β μ 1 w x
    have hD : ‖D₃ x‖ ≤ K 2 := FRSB.norm_parisiSpatialJet_succ_le β μ 2 w x
    calc
      _ ≤ ‖D₃ x ^ 2‖ + ‖(2 * cdf D p) * C x ^ 3‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_mul, norm_pow, norm_pow]
        gcongr
  have h := scalarTransition_weighted_expectation β 0 hβ μ (0 : Level) w w.property.1
    f hf _ hn (fun _ => 1) measurable_const 1 (fun _ => by simp)
  have hstart (sample : Paper.BrownianSample) : parisiPhysicalSplitState β 0 μ 0 sample = 0 := by
    rw [splitState_eq_optimal β hβ μ]
    exact FRSB.optimalState_initial β μ sample
  simp only [one_mul, hstart, integral_const, probReal_univ, one_smul] at h
  have hC (x : ℝ) : C x = deriv (scalarColumnGradient D w) x := by
    change FRSB.parisiSpatialJet β μ (1 + 1) w x =
      deriv (fun y => Paper.parisiGradient β μ (w, y)) x
    rw [FRSB.parisiSpatialJet_succ_eq_gradient_derivative, iteratedDeriv_succ, iteratedDeriv_zero]
  have hD (x : ℝ) : D₃ x = deriv (deriv (scalarColumnGradient D w)) x := by
    change FRSB.parisiSpatialJet β μ (2 + 1) w x =
      deriv (deriv (fun y => Paper.parisiGradient β μ (w, y))) x
    rw [FRSB.parisiSpatialJet_succ_eq_gradient_derivative, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hf' : f = fun x => deriv (deriv (scalarColumnGradient D w)) x ^ 2 -
      2 * cdf D p * deriv (scalarColumnGradient D w) x ^ 3 := by
    funext x
    exact congrArg₂ (fun d c : ℝ => d ^ 2 - 2 * cdf D p * c ^ 3) (hD x) (hC x)
  change 4 * (∫ sample, f (FRSB.optimalStateReal β μ sample w) ∂Paper.canonicalBrownianMeasure) =
    4 * scalarColumnTransition D 0 w _ 0
  simp_rw [splitState_eq_optimal β hβ μ] at h
  rw [h, ← hf']
  exact congrArg (fun t : ℝ => 4 * t)
    (scalarTransition_at_levels D 0 w w.property.1 f 0).symm

@[expose] public def childProductCoefficients : List (ℝ × ℝ) → ℝ × ℝ × ℝ
  | [] => (1, 0, 0)
  | (a, da) :: tail =>
      let (b, db, cross) := childProductCoefficients tail
      (a * b, da * b + a * db, 2 * da * db + a * cross)

@[expose] public def childPairCoefficient (jets : List (ℝ × ℝ)) : ℝ :=
  (childProductCoefficients jets).2.2

private theorem twoChildCoefficients (m u v w : ℝ) :
    let active := (u, v)
    let inserted := (v + m * u ^ 2, w + 2 * m * u * v)
    2 * childPairCoefficient [inserted, inserted] -
        4 * m * childPairCoefficient [inserted, active, active] +
        2 * m ^ 2 * childPairCoefficient [active, active, active, active] =
      4 * (w ^ 2 - 2 * m * v ^ 3) := by
  dsimp [childPairCoefficient, childProductCoefficients]
  ring

private theorem fourChildCoefficients (m u v w : ℝ) :
    let active := (u, v)
    let unused : ℝ × ℝ := (1, 0)
    let inserted := (v + m * u ^ 2, w + 2 * m * u * v)
    let insertedUnused := (m * u, m * v)
    2 * childPairCoefficient [inserted, inserted, unused, unused] +
        8 * childPairCoefficient [inserted, active, insertedUnused, unused] +
        2 * childPairCoefficient [active, active, insertedUnused, insertedUnused] -
        12 * m * (childPairCoefficient [inserted, active, unused, unused, active] +
          childPairCoefficient [active, active, insertedUnused, unused, active]) +
        12 * m ^ 2 * childPairCoefficient [active, active, unused, unused, active, active] =
      4 * (w ^ 2 - 2 * m * v ^ 3) := by
  dsimp [childPairCoefficient, childProductCoefficients]
  ring

private theorem hessian_timeTest (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ScalarColumnTimeTest (fun w x => Paper.parisiSpatialField β μ 2 (w, x))
      (fun w x => Paper.parisiTimeField β μ 2 (w, x)) a b := by
  let C := fun w x => Paper.parisiSpatialField β μ 2 (w, x)
  let dC := fun w x => Paper.parisiTimeField β μ 2 (w, x)
  have hj (j : ℕ) (w x : ℝ) : iteratedDeriv j (C w) x =
      Paper.parisiSpatialField β μ (j + 1 + 1) (w, x) := by
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [iteratedDeriv_succ, funext ih]
      exact (FRSB.hasDerivAt_parisiSpatialJet_succ β μ (j + 1) w x).deriv
  have hm := Paper.measurable_parisiTimeField β μ 2
  obtain ⟨M, hM⟩ := Paper.parisiTimeField_bounded β μ 2
  have hC (x : ℝ) : AbsolutelyContinuousOnInterval (fun w => C w x) 0 1 := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := M.toNNReal)
    rw [uIcc_of_le zero_le_one]
    exact lipschitzOnWith_weakTime_section _ _ (Paper.continuous_parisiSpatialField β μ 2)
      (Paper.isParisiWeakTimeDerivative_spatialField β hβ μ 2) hm M hM x
  refine ⟨?_, hm, ?_, ⟨M, (norm_nonneg _).trans (hM (0, 0)), fun w _ x => hM (w, x)⟩, ?_⟩
  · intro j
    obtain ⟨B, hB⟩ := Paper.parisiSpatialField_bounded β μ (j + 1)
    refine ⟨B, (norm_nonneg _).trans (hB (0, 0)), fun w _ => ⟨?_, fun x => ?_⟩, ?_⟩
    · exact (FRSB.contDiff_parisiSpatialJet_succ β μ 1 w).of_le (by simp)
    · rw [hj]
      exact hB (w, x)
    · change ContinuousOn (fun z : ℝ × ℝ => iteratedDeriv j (C z.1) z.2) _
      simp_rw [hj]
      exact (Paper.continuous_parisiSpatialField β μ _).continuousOn
  · intro w hw
    exact continuous_iff_continuousAt.mpr fun x =>
      (Paper.hasDerivAt_parisiTimeField_spatial β μ 2 w x ⟨ha.trans hw.1, hw.2.trans hb⟩).continuousAt
  · intro l r hl hlr hr x
    have hsub : uIcc l r ⊆ uIcc (0 : ℝ) 1 := by
      simpa only [uIcc_of_le hlr, uIcc_of_le zero_le_one] using
        Icc_subset_Icc (ha.trans hl) (hr.trans hb)
    have hp := ((hC x).mono hsub).integral_deriv_eq_sub
    have hm' := hm.comp (measurable_id.prodMk (measurable_const (a := x)))
    refine ⟨(intervalIntegrable_const (c := M)).mono_fun' hm'.aestronglyMeasurable
      (.of_forall fun w => hM (w, x)), hp.symm.trans ?_⟩
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hlr, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hae := (Paper.parisiCDF_monotone μ).countable_not_continuousAt.ae_notMem volume
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae]
      with w hw hcont
    have hc : ContinuousAt (Paper.parisiCDF μ) w := by simpa using hcont
    exact (hasDerivAt_parisiSpatialField_time_of_cdf β hβ μ 2 w x
      ⟨(ha.trans hl).trans_lt hw.1, hw.2.trans_le (hr.trans hb)⟩ hc).deriv

private theorem scalarHessian_generator (D : Trial) (hd : 0 ≤ scalarSpeed D)
    (w x : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    let β := Real.sqrt (scalarSpeed D)
    let μ := imageProfile D
    let C := fun y => Paper.parisiSpatialField β μ 2 (w, y)
    Paper.parisiTimeField β μ 2 (w, x) + scalarColumnGenerator D w C x =
      -(scalarSpeed D * Paper.parisiCDF μ w) * C x ^ 2 := by
  dsimp only
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let u := scalarColumnGradient D w
  let J := fun j y => Paper.parisiSpatialField β μ j (w, y)
  have hj (j : ℕ) (y : ℝ) : HasDerivAt (J j) (J (j + 1) y) y :=
    Paper.hasDerivAt_parisiSpatialField β μ j w y hw
  have hu : J 1 = u := by
    funext y
    exact congrFun (Paper.parisiSpatialField_one β μ) (w, y)
  have hs₁ (y : ℝ) : Paper.parisiSquareSpatialField β μ 1 (w, y) = 2 * J 1 y * J 2 y := by
    have h := Paper.hasDerivAt_parisiSquareSpatialField β μ 0 w y
    rw [Paper.parisiSquareSpatialField_zero] at h
    change HasDerivAt (fun v => u v ^ 2) _ y at h
    rw [← hu] at h
    exact h.unique (by simpa using (hj 1 y).fun_pow 2)
  have hs₂ : Paper.parisiSquareSpatialField β μ 2 (w, x) =
      2 * J 2 x * J 2 x + 2 * J 1 x * J 3 x := by
    have h := Paper.hasDerivAt_parisiSquareSpatialField β μ 1 w x
    simp_rw [hs₁] at h
    exact h.unique (((hj 1 x).const_mul 2).mul (hj 2 x))
  have hC' : deriv (J 2) = J 3 := funext fun y => (hj 2 y).deriv
  change Paper.parisiTimeField β μ 2 (w, x) + scalarColumnGenerator D w (J 2) x =
    -(scalarSpeed D * Paper.parisiCDF μ w) * J 2 x ^ 2
  rw [Paper.parisiTimeField, hs₂, show β ^ 2 = scalarSpeed D from Real.sq_sqrt hd]
  unfold scalarColumnGenerator scalarColumnDrift
  rw [hC', (hj 3 x).deriv]
  change -(scalarSpeed D / 2) * (J 4 x + Paper.parisiCDF μ w * _) +
    (scalarSpeed D / 2 * J 4 x + scalarSpeed D * Paper.parisiCDF μ w * u x * J 3 x) = _
  rw [← hu]
  ring

private theorem scalarHessianEvolution (forward : PhysicalColumnScalarForwardStatement)
    (D : Trial) (hN : 2 ≤ D.N) (hd : 0 < scalarSpeed D)
    (a b : Level) (hab : a ≤ b) (x : ℝ) :
    let C := fun w y => Paper.parisiSpatialField (Real.sqrt (scalarSpeed D)) (imageProfile D) 2 (w, y)
    let g := fun w => -imageCDF D w *
      scalarColumnTransition D a w (fun y => scalarSpeed D * C w y ^ 2) x
    IntervalIntegrable g volume a b ∧
      scalarColumnTransition D a b (C b) x - C a x = ∫ w in (a : ℝ)..(b : ℝ), g w := by
  dsimp only
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let C := fun w y => Paper.parisiSpatialField β μ 2 (w, y)
  let dt := fun w y => Paper.parisiTimeField β μ 2 (w, y)
  let f := fun w => scalarColumnTransition D a w (fun y => dt w y + scalarColumnGenerator D w (C w) y) x
  let g := fun w => -imageCDF D w *
    scalarColumnTransition D a w (fun y => scalarSpeed D * C w y ^ 2) x
  have hβ := (Real.sqrt_pos.2 hd).ne'
  have ha : (0 : ℝ) ≤ a := a.property.1
  have hb : (b : ℝ) ≤ 1 := b.property.2
  have hab' : (a : ℝ) ≤ b := hab
  have hc : Measurable (C a) :=
    ((Paper.continuous_parisiSpatialField β μ 2).comp (continuous_const.prodMk continuous_id)).measurable
  have hself : scalarColumnTransition D a a (C a) x = C a x := by
    rw [scalarTransition_at_levels D a a le_rfl]
    exact scalarTransitionExpectation_self β hβ μ a (C a) hc x
  have h := forward D hN C dt a a b x ha le_rfl hab' hb (hessian_timeTest β hβ μ ha hb)
  change IntervalIntegrable f volume a b ∧
    scalarColumnTransition D a b (C b) x - scalarColumnTransition D a a (C a) x =
      ∫ w in (a : ℝ)..(b : ℝ), f w at h
  rw [hself] at h
  have hf (w : ℝ) (hw : w ∈ Icc (a : ℝ) (b : ℝ)) : f w = g w := by
    have hpoint (y : ℝ) : dt w y + scalarColumnGenerator D w (C w) y =
        -imageCDF D w * (scalarSpeed D * C w y ^ 2) := by
      have he := scalarHessian_generator D hd.le w y ⟨ha.trans hw.1, hw.2.trans hb⟩
      change dt w y + scalarColumnGenerator D w (C w) y = _ at he
      rw [he]
      dsimp only [imageCDF, μ]
      ring
    simp only [f, g, hpoint]
    unfold scalarColumnTransition
    dsimp only
    split_ifs <;> simp [scalarTransitionExpectation, integral_const_mul, integral_neg]
  have hae : f =ᵐ[volume.restrict (uIoc (a : ℝ) (b : ℝ))] g := by
    rw [uIoc_of_le hab']
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with w hw
    exact hf w ⟨hw.1.le, hw.2⟩
  exact ⟨h.1.congr_ae hae, h.2.trans (intervalIntegral.integral_congr_ae_restrict hae)⟩

private theorem integral_strictTail_primitive (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hμ : μ ∈ scalarFloor s) (a : Level)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g volume a 1) :
    IntegrableOn (fun r : Level => ∫ t in (a : ℝ)..(r : ℝ), g t) (Ioi a) (parisiFreeMeasure μ s) ∧
    (∫ r in Ioi a, (∫ t in (a : ℝ)..(r : ℝ), g t) ∂parisiFreeMeasure μ s) =
      ∫ t in (a : ℝ)..1, (1 - Paper.parisiCDF μ t) * g t := by
  let ν := parisiFreeMeasure μ s
  let η := volume.restrict (Ioc (a : ℝ) 1)
  let F := fun z : Level × ℝ => if z.2 < (z.1 : ℝ) then g z.2 else 0
  have hF : Integrable F ((ν.restrict (Ioi a)).prod η) := by
    have hS : MeasurableSet {z : Level × ℝ | z.2 < (z.1 : ℝ)} :=
      measurableSet_lt measurable_snd (measurable_subtype_coe.comp measurable_fst)
    exact (hg.1.comp_snd (ν.restrict (Ioi a))).indicator hS
  have hleft (r : Level) (hr : r ∈ Ioi a) :
      (∫ t, F (r, t) ∂η) = ∫ t in (a : ℝ)..(r : ℝ), g t := by
    change (∫ t, (Iio (r : ℝ)).indicator g t ∂η) = _
    rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
      intervalIntegral.integral_of_le (show (a : ℝ) ≤ r from hr.le), integral_Ioc_eq_integral_Ioo]
    have hset : Iio (r : ℝ) ∩ Ioc (a : ℝ) 1 = Ioo (a : ℝ) r := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun ht => ⟨ht.2.1, ht.1⟩, fun ht => ⟨ht.2, ht.1, ht.2.le.trans r.property.2⟩⟩
    rw [hset]
  have hright (t : ℝ) (ht : t ∈ Ioc (a : ℝ) 1) :
      (∫ r in Ioi a, F (r, t) ∂ν) = (1 - Paper.parisiCDF μ t) * g t := by
    let r : Level := ⟨t, (a.property.1.trans ht.1.le), ht.2⟩
    have hsub : Ioi r ⊆ Ioi a := Ioi_subset_Ioi ht.1.le
    change (∫ z, (Ioi r).indicator (fun _ => g t) z ∂ν.restrict (Ioi a)) = _
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset hsub,
      setIntegral_const, smul_eq_mul, parisiFreeMeasure_real_Ioi μ s hs hμ r]
  constructor
  · apply hF.integral_prod_left.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact hleft r hr
  · rw [intervalIntegral.integral_of_le a.property.2]
    calc
      _ = ∫ r in Ioi a, (∫ t, F (r, t) ∂η) ∂ν :=
        setIntegral_congr_fun measurableSet_Ioi fun r hr => (hleft r hr).symm
      _ = ∫ t, (∫ r in Ioi a, F (r, t) ∂ν) ∂η :=
        integral_integral_swap (f := fun r t => F (r, t)) hF
      _ = _ := setIntegral_congr_fun measurableSet_Ioc hright

private theorem testedChildContribution (flow : PhysicalColumnScalarFlowProductStatement)
    (D : Trial) (hN : 2 ≤ D.N) (hd : 0 < scalarSpeed D)
    (hμ : imageProfile D ∈ scalarFloor D.s) (a : Level) (x : ℝ) :
    let u := scalarColumnGradient D
    IntegrableOn (fun r : Level => scalarColumnTransition D a r (fun y => u r y ^ 2) x)
      (Ioi a) (parisiFreeMeasure (imageProfile D) D.s) ∧
    1 - (∫ r in Ioi a, scalarColumnTransition D a r (fun y => u r y ^ 2) x
      ∂parisiFreeMeasure (imageProfile D) D.s) =
      deriv (u a) x + imageCDF D a * u a x ^ 2 := by
  dsimp only
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let u := scalarColumnGradient D
  let C := fun w y => Paper.parisiSpatialField β μ 2 (w, y)
  let f := fun w => scalarColumnTransition D a w (fun y => u w y ^ 2) x
  let g := fun w => scalarColumnTransition D a w (fun y => scalarSpeed D * C w y ^ 2) x
  let ν := parisiFreeMeasure μ D.s
  have ha : (0 : ℝ) ≤ a := a.property.1
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hC (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : C w = deriv (u w) := by
    funext y
    have h := Paper.hasDerivAt_parisiSpatialField β μ 1 w y hw
    rw [Paper.parisiSpatialField_one] at h
    exact h.deriv.symm
  have hstep (r : Level) (har : a ≤ r) : IntervalIntegrable g volume a r ∧
      f r - u a x ^ 2 = ∫ t in (a : ℝ)..(r : ℝ), g t := by
    have h := (flow.2.2 D hN).2 a r x ha har r.property.2
    refine ⟨h.1.congr_uIoo ?_, h.2.2.trans (intervalIntegral.integral_congr ?_)⟩
    · intro w hw
      rw [uIoo_of_le (show (a : ℝ) ≤ r from har)] at hw
      change scalarColumnTransition D a w (fun y => scalarSpeed D * deriv (u w) y ^ 2) x = g w
      rw [← hC w ⟨ha.trans hw.1.le, hw.2.le.trans r.property.2⟩]
    · intro w hw
      rw [uIcc_of_le (show (a : ℝ) ≤ r from har)] at hw
      change scalarColumnTransition D a w (fun y => scalarSpeed D * deriv (u w) y ^ 2) x = g w
      rw [← hC w ⟨ha.trans hw.1, hw.2.trans r.property.2⟩]
  have hterminal : scalarColumnTransition D a 1 (C 1) x = 1 - f 1 := by
    have hC₁ : C 1 = fun y => 1 - u 1 y ^ 2 := by
      rw [hC 1 ⟨zero_le_one, le_rfl⟩,
        show u 1 = Real.tanh from funext (Paper.parisiGradient_terminal β μ)]
      funext y
      rw [Paper.deriv_tanh]
      linarith [Paper.tanh_sq_add_sech_sq y]
    let E := fun W => parisiPhysicalRestartEndpoint β μ a 1 a.property.2 (x, W)
    have hE : Measurable E :=
      (measurable_parisiPhysicalRestartEndpoint β (Real.sqrt_pos.2 hd).ne' μ a 1 a.property.2).comp
        (measurable_const.prodMk measurable_id)
    have hUi : Integrable (fun W => u 1 (E W) ^ 2) Paper.canonicalWienerMeasure := by
      have hm : Measurable (u 1) := ((Paper.continuous_parisiGradient β μ).comp
        (continuous_const.prodMk continuous_id)).measurable
      refine (integrable_const (1 : ℝ)).mono' ((hm.comp hE).pow_const 2).aestronglyMeasurable ?_
      exact .of_forall fun W => by
        rw [norm_pow]
        exact pow_le_one₀ (n := 2) (norm_nonneg _) (Paper.norm_parisiGradient_le_one β μ _)
    have ha₁ : (a : ℝ) ≤ ((1 : Level) : ℝ) := a.property.2
    rw [hC₁]
    change scalarColumnTransition D a ((1 : Level) : ℝ) (fun y => 1 - u 1 y ^ 2) x =
      1 - scalarColumnTransition D a ((1 : Level) : ℝ) (fun y => u 1 y ^ 2) x
    simp only [scalarTransition_at_levels D a 1 ha₁]
    change (∫ W, 1 - u 1 (E W) ^ 2 ∂Paper.canonicalWienerMeasure) =
      1 - ∫ W, u 1 (E W) ^ 2 ∂Paper.canonicalWienerMeasure
    rw [integral_sub (integrable_const _) hUi, integral_const, probReal_univ, one_smul]
  have hg : IntervalIntegrable g volume a 1 := (hstep 1 a.property.2).1
  have h1 : f 1 - u a x ^ 2 = ∫ t in (a : ℝ)..1, g t := (hstep 1 a.property.2).2
  have hH := scalarHessianEvolution flow.1 D hN hd a 1 a.property.2 x
  change IntervalIntegrable (fun w => -imageCDF D w * g w) volume a 1 ∧
    scalarColumnTransition D a 1 (C 1) x - C a x =
      ∫ w in (a : ℝ)..1, -imageCDF D w * g w at hH
  rw [hterminal] at hH
  obtain ⟨hGi, hG⟩ := integral_strictTail_primitive μ D.s hs hμ a g hg
  have hsum : (∫ w in (a : ℝ)..1, (1 - Paper.parisiCDF μ w) * g w) =
      (∫ w in (a : ℝ)..1, g w) + ∫ w in (a : ℝ)..1, -imageCDF D w * g w := by
    rw [← intervalIntegral.integral_add hg hH.1]
    apply intervalIntegral.integral_congr
    intro w _
    change (1 - imageCDF D w) * g w = g w + -imageCDF D w * g w
    ring
  have hrewrite : (∫ r in Ioi a, f r ∂ν) = (1 - Paper.parisiCDF μ a) * u a x ^ 2 +
      (∫ w in (a : ℝ)..1, (1 - Paper.parisiCDF μ w) * g w) := by
    calc
      _ = ∫ r in Ioi a, (u a x ^ 2 + ∫ t in (a : ℝ)..(r : ℝ), g t) ∂ν := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        linarith [(hstep r hr.le).2]
      _ = _ := by
        rw [integral_add (integrable_const _) hGi, setIntegral_const, smul_eq_mul,
          parisiFreeMeasure_real_Ioi μ D.s hs hμ a, hG]
  constructor
  · apply ((integrable_const (u a x ^ 2)).add hGi).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change u a x ^ 2 + (∫ t in (a : ℝ)..(r : ℝ), g t) = f r
    linarith [(hstep r hr.le).2]
  change 1 - (∫ r in Ioi a, f r ∂ν) = _
  rw [hrewrite, hsum, ← hC a a.property]
  change 1 - ((1 - imageCDF D a) * u a x ^ 2 + _) = C a x + imageCDF D a * u a x ^ 2
  rw [← h1, ← hH.2]
  ring

public theorem testedChildRankContribution (flow : PhysicalColumnScalarFlowProductStatement)
    {D : Trial} (hN : 2 ≤ D.N) (hD : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (p : Level) (x : ℝ) :
    let a := (varianceMap D p : ℝ)
    let u := scalarColumnGradient D
    1 - (∫ w in {w | p < freeQuantile D w},
      scalarColumnTransition D a (varianceMap D (freeQuantile D w))
        (fun y => u (varianceMap D (freeQuantile D w)) y ^ 2) x ∂freeRanks D.s) =
      deriv (u a) x + cdf D p * u a x ^ 2 := by
  dsimp only
  let a := varianceMap D p
  let τ := varianceMap D ∘ freeQuantile D
  let ν := parisiFreeMeasure (imageProfile D) D.s
  let f := fun r : Level => scalarColumnTransition D a r (fun y => scalarColumnGradient D r y ^ 2) x
  let S := {w | p < freeQuantile D w}
  have hg := hD.1.2.2.2.2.1
  have hq : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  have hτ : Measurable τ := hg.monotone.measurable.comp hq
  have hfree : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hmap : (freeRanks D.s).map τ = ν := by
    rw [← Measure.map_map hg.monotone.measurable hq, hfree]
    exact hD.2.2.2.1
  have hpre : τ ⁻¹' Ioi a = S := by
    ext w
    exact hg.lt_iff_lt
  have hr : ((freeRanks D.s).restrict S).map τ = ν.restrict (Ioi a) := by
    rw [← hpre, ← Measure.restrict_map hτ measurableSet_Ioi, hmap]
  obtain ⟨hi, he⟩ := testedChildContribution flow D hN hD.1.2.2.1 hD.2.2.1 a x
  have hchange : (∫ w in S, f (τ w) ∂freeRanks D.s) = ∫ r in Ioi a, f r ∂ν := by
    rw [← hr]
    apply (integral_map hτ.aemeasurable ?_).symm
    rw [hr]
    exact hi.aestronglyMeasurable
  change 1 - (∫ w in S, f (τ w) ∂freeRanks D.s) = _
  rw [hchange]
  simpa only [(hD.2.1 p).1, a] using he

@[expose] public def testedChildOnRanks (D : Trial) (p : Level) (x : ℝ) : ℝ :=
  let a := varianceMap D p
  let u := scalarColumnGradient D
  1 - ∫ w in {w | p < freeQuantile D w},
    scalarColumnTransition D a (varianceMap D (freeQuantile D w))
      (fun y => u (varianceMap D (freeQuantile D w)) y ^ 2) x ∂freeRanks D.s

@[expose] public def unusedChildOnRanks (D : Trial) (p : Level) (x : ℝ) : ℝ :=
  let a := varianceMap D p
  let u := scalarColumnGradient D
  u a x - ∫ w in {w | p < freeQuantile D w},
    scalarColumnTransition D a (varianceMap D (freeQuantile D w))
      (u (varianceMap D (freeQuantile D w))) x ∂freeRanks D.s

@[expose] public def childJetAt (f : ℝ → ℝ) (x : ℝ) : ℝ × ℝ := (f x, deriv f x)

@[expose] public def twoChildTrace (D : Trial) (p : Level) (x : ℝ) : ℝ :=
  let m := cdf D p
  let u := scalarColumnGradient D (varianceMap D p)
  let raw := childJetAt u x
  let tested := childJetAt (testedChildOnRanks D p) x
  2 * childPairCoefficient [tested, tested] - 4 * m * childPairCoefficient [tested, raw, raw] +
    2 * m ^ 2 * childPairCoefficient [raw, raw, raw, raw]

@[expose] public def fourChildTrace (D : Trial) (p : Level) (x : ℝ) : ℝ :=
  let m := cdf D p
  let u := scalarColumnGradient D (varianceMap D p)
  let raw := childJetAt u x
  let unused : ℝ × ℝ := (1, 0)
  let tested := childJetAt (testedChildOnRanks D p) x
  let introduced := childJetAt (unusedChildOnRanks D p) x
  2 * childPairCoefficient [tested, tested, unused, unused] +
    8 * childPairCoefficient [tested, raw, introduced, unused] +
    2 * childPairCoefficient [raw, raw, introduced, introduced] -
    12 * m * (childPairCoefficient [tested, raw, unused, unused, raw] +
      childPairCoefficient [raw, raw, introduced, unused, raw]) +
    12 * m ^ 2 * childPairCoefficient [raw, raw, unused, unused, raw, raw]

private theorem scalarChildJet_derivatives (D : Trial) (p : Level) (x : ℝ) :
    let u := scalarColumnGradient D (varianceMap D p)
    HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x := by
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  let a := varianceMap D p
  let u := scalarColumnGradient D a
  have hU (y : ℝ) : HasDerivAt u (FRSB.parisiSpatialJet β μ 2 a y) y := by
    change HasDerivAt (fun w => Paper.parisiGradient β μ (a, w)) _ _
    simpa only [Nat.zero_add, FRSB.parisiSpatialJet_one] using
      FRSB.hasDerivAt_parisiSpatialJet_succ β μ 0 a y
  have h₂ : deriv u = FRSB.parisiSpatialJet β μ 2 a := funext fun y => (hU y).deriv
  have hU' : HasDerivAt (deriv u) (FRSB.parisiSpatialJet β μ 3 a x) x := by
    rw [h₂]
    exact FRSB.hasDerivAt_parisiSpatialJet_succ β μ 1 a x
  exact ⟨(hU x).deriv.symm ▸ hU x, hU'.deriv.symm ▸ hU'⟩

private theorem actualChildJets (flow : PhysicalColumnScalarFlowProductStatement)
    {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (p : Level) (x : ℝ) :
    let u := scalarColumnGradient D (varianceMap D p)
    let m := cdf D p
    childJetAt (testedChildOnRanks D p) x = (deriv u x + m * (u x)^2,
      deriv (deriv u) x + 2 * m * u x * deriv u x) ∧
    childJetAt (unusedChildOnRanks D p) x = (m * u x, m * deriv u x) := by
  let u := scalarColumnGradient D (varianceMap D p)
  let m := cdf D p
  have tested : testedChildOnRanks D p = fun y => deriv u y + m * (u y)^2 :=
    funext (testedChildRankContribution flow hN clock p)
  have unused : unusedChildOnRanks D p = fun y => m * u y :=
    funext (unusedChildRankContribution flow hN clock.1 p)
  have jets : HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x :=
    scalarChildJet_derivatives D p x
  obtain ⟨hU, hDu⟩ := jets
  have hT : HasDerivAt (fun y => deriv u y + m * (u y)^2)
      (deriv (deriv u) x + 2 * m * u x * deriv u x) x := by
    convert hDu.add ((hU.pow 2).const_mul m) using 1
    norm_num
    ring
  have hV : HasDerivAt (fun y => m * u y) (m * deriv u x) x := hU.const_mul m
  change childJetAt (testedChildOnRanks D p) x = _ ∧ childJetAt (unusedChildOnRanks D p) x = _
  rw [tested, unused]
  exact ⟨Prod.ext rfl hT.deriv, Prod.ext rfl hV.deriv⟩

private theorem eitherChildTrace_eq_curvature (flow : PhysicalColumnScalarFlowProductStatement)
    {D : Trial} (hN : 2 ≤ D.N) (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (p : Level) (x : ℝ) :
    let u := scalarColumnGradient D (varianceMap D p)
    let price := 4 * (deriv (deriv u) x ^ 2 - 2 * cdf D p * deriv u x ^ 3)
    twoChildTrace D p x = price ∧ fourChildTrace D p x = price := by
  obtain ⟨ht, hu⟩ := actualChildJets flow hN clock p x
  unfold twoChildTrace fourChildTrace
  dsimp only
  rw [ht, hu]
  exact ⟨twoChildCoefficients _ _ _ _, fourChildCoefficients _ _ _ _⟩

@[expose] public def SingleForkGroupingV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : singleForkAppendsChoice D p,
      restrictedScalarJointMoment D A.val 0 1 p p =
        scalarColumnTransition D 0 (varianceMap D p) (twoChildTrace D p) 0

@[expose] public def StrictProtectedGroupingV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p q : Level, p ∈ freeSupport D ∩ physicalInterior →
      q ∈ freeSupport D ∩ physicalInterior → q < p → ∀ A : protectedAppendsChoice D p q,
      restrictedScalarJointMoment D A.val 0 1 p p =
        scalarColumnTransition D 0 (varianceMap D p) (twoChildTrace D p) 0

@[expose] public def TiedProtectedGroupingV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), tag ≠ .ordinary →
    SectionFive D K tag → ∀ p ∈ freeSupport D ∩ physicalInterior,
      ∀ A : protectedAppendsChoice D p p,
      restrictedScalarJointMoment D A.val 0 1 p p =
        scalarColumnTransition D 0 (varianceMap D p) (fourChildTrace D p) 0

public theorem taggedJointLaterV3_of_child_groups
    (flow : PhysicalColumnScalarFlowProductStatement) (variance : VarianceMapTransportStatement)
    (single : SingleForkGroupingV3Statement) (strict : StrictProtectedGroupingV3Statement)
    (tied : TiedProtectedGroupingV3Statement) : TaggedJointLaterMomentV2Statement := by
  intro D K tag htag hD p hp
  have clock := taggedClock variance htag hD
  have curve := taggedCurvature_eq_transition D clock.1.2.2.1 p
  let a := (varianceMap D p : ℝ)
  let u := scalarColumnGradient D a
  let F := fun x => deriv (deriv u) x ^ 2 - 2 * cdf D p * deriv u x ^ 3
  have trace₂ : twoChildTrace D p = fun x => 4 * F x :=
    funext fun x => (eitherChildTrace_eq_curvature flow hD.2.1 clock p x).1
  have trace₄ : fourChildTrace D p = fun x => 4 * F x :=
    funext fun x => (eitherChildTrace_eq_curvature flow hD.2.1 clock p x).2
  have transition : scalarColumnTransition D 0 a (fun x => 4 * F x) 0 =
      4 * scalarColumnTransition D 0 a F 0 := by
    change scalarColumnTransition D (0 : Level) (varianceMap D p) (fun x => 4 * F x) 0 =
      4 * scalarColumnTransition D (0 : Level) (varianceMap D p) F 0
    rw [scalarTransition_at_levels D 0 (varianceMap D p) (varianceMap D p).property.1,
      scalarTransition_at_levels D 0 (varianceMap D p) (varianceMap D p).property.1]
    exact integral_const_mul 4 _
  have finish₂ : scalarColumnTransition D 0 (varianceMap D p) (twoChildTrace D p) 0 =
      taggedScalarCurvatureIntegral D p := by rw [trace₂, transition]; exact curve.symm
  have finish₄ : scalarColumnTransition D 0 (varianceMap D p) (fourChildTrace D p) 0 =
      taggedScalarCurvatureIntegral D p := by rw [trace₄, transition]; exact curve.symm
  refine ⟨fun A => (single D K tag htag hD p hp A).trans finish₂, ?_⟩
  intro q hq hqp A
  obtain hEq | hlt := hqp.eq_or_lt
  · subst q
    exact (tied D K tag htag hD p hp A).trans finish₄
  · exact (strict D K tag htag hD p q hp hq hlt A).trans finish₂

end SKUpper.TaggedLaterV3
