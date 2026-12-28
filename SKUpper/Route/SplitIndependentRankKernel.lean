module
public import SKUpper.Definitions.Local.III.ActiveRow
public import SKUpper.MarkedAdapters.IndependentPairPhysicalCutV4
public import SKUpper.MarkedAdapters.PhysicalRowLawsV4
public import SKUpper.Marked.RankedSchedule
import all SKUpper.MarkedAdapters.RetainedIndependentPairV4
import all SKUpper.Marked.GenealogySourceSectionAssembly
import all SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open FourPapersCommon QuantitativePaper MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper.Route
open Marked
open private meets_two from SKUpper.MarkedAdapters.RetainedIndependentPairV4
open private abs_integral_probability_le from SKUpper.Marked.GenealogySourceSectionAssembly
open private measurable_expectedSelfOverlapV6 from SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6

def splitIndependentFactorAt (D : Trial) (c : Fin 2) (full : Bool) (t : ℝ) (r : Level) : ℝ :=
  let G := independentPairTreeV4 r
  rowTestValue D (twoProbeRow D (sourceFace 0 0)) G
    (fun σ => sourcePairTest D c (fun _ _ _ => 1) r (σ 0) (σ 1)) *
  rowTestValue D (twoProbeRow D (sourceFace 0 t)) G
    (fun σ => restoredDefect D full r (σ 0) (σ 1))

theorem splitIndependentFactor_eq_canonical {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (geometry : CanonicalAppendGeometry A) (c : Fin 2) (full : Bool) (t : ℝ)
    {w : ℝ} (hw : w ∈ Ioo 0 (1-D.s)) :
    (splitIndependentRawTest D (A.independent w) c full).value t =
      splitIndependentFactorAt D c full t (freeQuantile D w) := by
  let J := A.independent w
  obtain ⟨_,_,hcut,_⟩ := geometry.2.2.2.2.2 w hw
  have hm : meetLevel J.original.level (J.original.labels 0) (J.original.labels 1) = freeQuantile D w :=
    (sameOriginalTerminal_of_contraction _ _ _ _ ⟨J.contraction⟩ 0 1).trans hcut
  have hR := (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1
  let cut := meetLevel J.original.level (J.original.labels 0) (J.original.labels 1)
  change rowTestValue D (twoProbeRow D (sourceFace 0 0)) J.original
    (fun σ => sourcePairTest D c (fun _ _ _ => 1) cut (σ 0) (σ 1)) *
    rowTestValue D (twoProbeRow D (sourceFace 0 t)) J.original
      (fun σ => restoredDefect D full cut (σ 0) (σ 1)) = _
  change cut = freeQuantile D w at hm
  rw [hm]
  exact congrArg₂ (· * ·)
    (rowTestValue_eq_of_labelled_meetsV4 D _ (hR _) _ _ _ (meets_two hm))
    (rowTestValue_eq_of_labelled_meetsV4 D _ (hR _) _ _ _ (meets_two hm))

private theorem measurable_pairValue {D : Trial} (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    (test : Level → SourceSpin D → SourceSpin D → ℝ)
    (ht : Measurable (fun z : Level × (SourceSpin D × SourceSpin D) => test z.1 z.2.1 z.2.2)) :
    Measurable (fun r => rowTestValue D R (independentPairTreeV4 r)
      (fun σ => test r (σ 0) (σ 1))) := by
  let T := IndependentGenealogy.tree
  let q := IndependentGenealogy.schedule
  have hq (j : ℕ) : Measurable (fun r => q r j) := by
    match j with
    | 0 => exact measurable_const
    | 1 => exact measurable_id
    | j+2 => exact measurable_const
  let N := (D.N-1)+2
  let P : Kernel Level (RawSample N T) := ⟨_,scheduledRawLaw R hR q hq T⟩
  let _ : IsMarkovKernel P := ⟨fun r => (normalizedRowLawsV3.1 N R hR).2.2.2.2.2.2.2
    2 (q r) T rfl (independentPairTreeV4 r).schedule.1 rfl⟩
  let get (i : Fin 2) (z : Level × RawSample N T) :=
    spinAt (E := VectorBrownianSample N) (IndependentGenealogy.labels i) z.2.2
  have hg (i : Fin 2) : Measurable (get i) :=
    (measurable_observationLeafSpin T (IndependentGenealogy.labels i)).comp (measurable_snd.comp measurable_snd)
  have hh := ht.comp (measurable_fst.prodMk ((hg 0).prodMk (hg 1)))
  exact (hh.stronglyMeasurable.integral_kernel_prod_right' (κ := P)).measurable

theorem measurable_splitIndependentFactorAt {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (c : Fin 2) (full : Bool) (t : ℝ) :
    Measurable (splitIndependentFactorAt D c full t) := by
  have hR := (physicalTrialRowsV4 D K tag dom.2.1 dom.2.2).1
  apply Measurable.mul
  · apply measurable_pairValue _ (hR _)
    exact (Measurable.of_discrete (f := fun s : SourceSpin D × SourceSpin D =>
      sourceProbeFeature D c s.1 * sourceProbeFeature D c s.2 * 1)).comp measurable_snd
  · apply measurable_pairValue _ (hR _)
    cases full with
    | false =>
      exact ((Measurable.of_discrete (f := Function.uncurry (sourceRestOverlap D))).comp measurable_snd).sub
        ((SKUpper.measurable_extendedMean D).comp measurable_fst)
    | true =>
      exact ((Measurable.of_discrete (f := Function.uncurry (sourceFullOverlap D 1))).comp measurable_snd).sub
        ((measurable_expectedSelfOverlapV6 D).comp measurable_fst)

private theorem spinAbs (σ : Bool) : |Paper.spinSign σ| = 1 := by cases σ <;> norm_num [Paper.spinSign]

private theorem restoredDefect_abs_le {D : Trial} (hN : 2 ≤ D.N) (full : Bool)
    (r : Level) (σ τ : SourceSpin D) : |restoredDefect D full r σ τ| ≤ 2 := by
  have hr : |sourceRestOverlap D σ τ| ≤ 1 := comparison_abs_overlap_le _ _
  cases full with
  | false =>
    obtain ⟨hl,hu⟩ := extendedMean_mem_unit D r
    exact (abs_sub ..).trans ((add_le_add hr (by simpa [abs_of_nonneg hl] using hu)).trans_eq (by norm_num))
  | true =>
    have h : 0 ≤ expectedSelfOverlap D r ∧ expectedSelfOverlap D r ≤ 1 :=
      QuantitativeFollowup.vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) r
    have hNpos : 0 < (D.N : ℝ) := by exact_mod_cast (by omega : 0 < D.N)
    have hsub : 0 ≤ (D.N : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ D.N by exact_mod_cast hN]
    have hf : |sourceFullOverlap D 1 σ τ| ≤ 1 := by
      unfold sourceFullOverlap
      rw [abs_div,abs_of_pos hNpos,div_le_iff₀ hNpos,one_mul]
      refine (abs_add_le ..).trans ?_
      simp only [abs_mul, Nat.cast_sub (by omega : 1 ≤ D.N), Nat.cast_one, abs_of_nonneg hsub, sourceProbeFeature,spinAbs,one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hr hsub]
    exact (abs_sub ..).trans ((add_le_add hf (by simpa [abs_of_nonneg h.1] using h.2)).trans_eq (by norm_num))

theorem abs_splitIndependentFactorAt {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (c : Fin 2) (full : Bool) (t : ℝ) (r : Level) :
    |splitIndependentFactorAt D c full t r| ≤ 2 := by
  let G := independentPairTreeV4 r
  have prob (u : ℝ) : IsProbabilityMeasure (rawLaw (twoProbeRow D (sourceFace 0 u)) G.level G.tree) :=
    (rawNormalizationV4 D K tag dom.2.1 dom.2.2 _).2 _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2
  let := prob 0
  let := prob t
  unfold splitIndependentFactorAt
  rw [abs_mul]
  refine (mul_le_mul (abs_integral_probability_le _ 1 ?_) (abs_integral_probability_le _ 2 ?_)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  · intro z
    simp [sourcePairTest,sourceProbeFeature,abs_mul]
  · intro z
    exact restoredDefect_abs_le dom.2.1 full r _ _

theorem splitIndependent_integrable_on_source {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (geometry : CanonicalAppendGeometry A) (c : Fin 2) (full : Bool) (t : ℝ) :
    Integrable (fun w => (splitIndependentRawTest D (A.independent w) c full).value t) (freeRanks D.s) ∧
      (∫ w, (splitIndependentRawTest D (A.independent w) c full).value t ∂freeRanks D.s) =
        ∫ w, splitIndependentFactorAt D c full t (freeQuantile D w) ∂freeRanks D.s := by
  let : IsFiniteMeasure (freeRanks D.s) := by unfold freeRanks; infer_instance
  have hm := (measurable_splitIndependentFactorAt dom c full t).comp
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  have hL : Integrable (fun w => splitIndependentFactorAt D c full t (freeQuantile D w)) (freeRanks D.s) :=
    (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_splitIndependentFactorAt dom c full t _)
  have hag : (fun w => (splitIndependentRawTest D (A.independent w) c full).value t) =ᵐ[freeRanks D.s]
      (fun w => splitIndependentFactorAt D c full t (freeQuantile D w)) :=
    (ae_restrict_mem measurableSet_Ioo).mono fun _ hw => splitIndependentFactor_eq_canonical dom A geometry c full t hw
  exact ⟨hL.congr hag.symm, integral_congr_ae hag⟩

theorem measurable_masked_splitIndependent {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {I : Type} [MeasurableSpace I]
    (k : I → ℕ) (H : (x : I) → HistoryTree (k x)) (A : (x : I) → AddressedSource D (H x))
    (geometry : ∀ x, CanonicalAppendGeometry (A x)) (c : Fin 2) (full : Bool) (t : ℝ) :
    Measurable (fun z : I × ℝ => (Ioo 0 (1-D.s)).indicator
      (fun w => (splitIndependentRawTest D ((A z.1).independent w) c full).value t) z.2) := by
  let b := fun w : ℝ => splitIndependentFactorAt D c full t (freeQuantile D w)
  have hm : Measurable b := (measurable_splitIndependentFactorAt dom c full t).comp
    (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  convert (hm.indicator (measurableSet_Ioo (a := (0:ℝ)) (b := 1-D.s))).comp (measurable_snd (α := I)) using 1
  funext z
  by_cases hw : z.2 ∈ Ioo 0 (1-D.s)
  · simp only [Function.comp_apply,indicator_of_mem hw]
    exact splitIndependentFactor_eq_canonical dom (A z.1) (geometry z.1) c full t hw
  · simp [Function.comp_apply,indicator_of_notMem hw]

theorem splitJet_independentBranch_eq {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (choices : SourceChoices D) (X : SplitRawTreeTest D)
    (geometry : CanonicalAppendGeometry (choices X.arity X.history))
    (c : Fin 2) (full : Bool) (t : ℝ) :
    let A := choices X.arity X.history
    (∫ w, splitSourceJet choices t full [] [X,splitIndependentRawTest D (A.independent w) c full]
      ∂freeRanks D.s) =
      X.value t * ∫ w, splitIndependentFactorAt D c full t (freeQuantile D w) ∂freeRanks D.s := by
  dsimp only
  simp only [splitSourceJet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [integral_const_mul,(splitIndependent_integrable_on_source dom _ geometry c full t).2]

end SKUpper.Route
