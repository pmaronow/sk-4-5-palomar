module
public import SKUpper.Assemblies.III.ActiveRowMixedCornerAssembly
public import SKUpper.Statements.II.VarianceMapTransport
import all SKUpper.W.K_III_2_2_cubic_split_88eee01748b0.Main
import SKUpper.Marked.ComparisonJetBound
import SKUpper.Marked.Clocks

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped Topology BigOperators
namespace SKUpper

private theorem sourceAxis_face_one (a b y : ℝ) :
    sourceAxis (sourceFace a b) 1 y = sourceFace a y := by
  ext i
  fin_cases i <;> simp [sourceAxis, sourceFace, Fin.isValue]

private theorem sourceFace_derivative {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (jets : CompensatedSourceRepeatedSourceJetStatement) (domain : sourceTestDomain D K trial)
    {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (positive : ∀ X ∈ factors, 0 < X.arity)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t => sourceJet A (sourceFace 0 t) [] factors)
      (sourceJet A (sourceFace 0 x) [1] factors) (Icc 0 1) x := by
  have hd := (jets D K trial domain A realized factors positive [] (sourceFace 0 x) 1 (by decide)).2.2
  have hpoint : ((sourceFace 0 x 1 : Level) : ℝ) = x := by
    change (sourceParameter x : ℝ) = x
    exact congrArg Subtype.val (projIcc_of_mem _ hx)
  simpa only [sourceAxis_face_one, hpoint, List.nil_append] using hd

private theorem raw_probability {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (domain : sourceTestDomain D K trial)
    (ζ : SourceParameters) {k : ℕ} (G : OriginalTree k) :
    IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree) :=
  (normal D K trial domain.2.1 domain.2.2 ζ).2
    _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2

private def RestOnly {D : Trial} {k : ℕ} (P : SourceTest D k) : Prop :=
  ∀ σ τ, (∀ j (i : Fin (D.N - 1)), σ j (Fin.castAdd 2 i) = τ j (Fin.castAdd 2 i)) → P σ = P τ

private def scalarPair {D : Trial} {k : ℕ} (i j : Fin k) : SourceTest D k :=
  fun σ => sourceProbeFeature D 1 (σ i) * sourceProbeFeature D 1 (σ j)

private def ProbeRestFactorization (D : Trial) : Prop :=
  ∀ {k : ℕ} (H : HistoryTree k) (i j : Fin k) (P : SourceTest D k), RestOnly P →
    originalTestValue D (sourceFace 0 0) H.original (fun σ => scalarPair i j σ * P σ) =
      originalTestValue D (sourceFace 0 0) H.original (scalarPair i j) *
      originalTestValue D (sourceFace 0 0) H.original P

private theorem probeRestFactorization_of_normalizationV3
    (normal : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {trial : TrialClass} (domain : sourceTestDomain D K trial) :
    ProbeRestFactorization D := by
  intro k H i j P hP
  apply W.K_III_2_2_cubic_split_88eee01748b0.originalTestValue_mul_corner normal domain
  · intro σ τ he
    change sourceProbeFeature D 1 (σ i) * sourceProbeFeature D 1 (σ j) =
      sourceProbeFeature D 1 (τ i) * sourceProbeFeature D 1 (τ j)
    have hs : probeSite D 1 = Fin.natAdd (D.N - 1) (1 : Fin 2) := rfl
    simp only [sourceProbeFeature, hs, he]
  · exact hP

private abbrev restSplit {D : Trial} (X : RawTreeTest D) : SplitRawTreeTest D :=
  ⟨X.arity, X.history, fun _ => 1, X.test⟩

private theorem one_value {D : Trial} (ζ : SourceParameters) {k : ℕ} (G : OriginalTree k)
    (prob : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree)) :
    originalTestValue D ζ G (fun _ => 1) = 1 := by
  let _ := prob
  simp [originalTestValue]

private theorem restSplit_value {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (domain : sourceTestDomain D K trial)
    (X : RawTreeTest D) : (restSplit X).value 0 = X.value (sourceFace 0 0) := by
  simp only [SplitRawTreeTest.value, restSplit, RawTreeTest.value,
    one_value _ _ (raw_probability normal domain _ _), one_mul]

private theorem sourceDefect_rest {D : Trial} {k : ℕ} (i j : Fin k) (z : Level) :
    RestOnly (fun σ => sourceDefect D z (σ i) (σ j)) := by
  intro σ τ h
  have hrest (j : Fin k) : (fun l : Fin (D.N - 1) => σ j (Fin.castAdd 2 l)) =
      (fun l => τ j (Fin.castAdd 2 l)) := funext (h j)
  have he (a b : Fin k) : sourceRestOverlap D (σ a) (σ b) = sourceRestOverlap D (τ a) (τ b) := by
    change QuantitativePaper.overlap _ (fun l => σ a (Fin.castAdd 2 l)) (fun l => σ b (Fin.castAdd 2 l)) =
      QuantitativePaper.overlap _ (fun l => τ a (Fin.castAdd 2 l)) (fun l => τ b (Fin.castAdd 2 l))
    rw [hrest a, hrest b]
  exact congrArg (fun v => v - extendedMean D z) (he i j)

private theorem RestOnly.mul {D : Trial} {k : ℕ} {P Q : SourceTest D k}
    (hP : RestOnly P) (hQ : RestOnly Q) : RestOnly (fun σ => P σ * Q σ) := by
  intro σ τ h
  change P σ * Q σ = P τ * Q τ
  rw [hP σ τ h, hQ σ τ h]

private theorem RestOnly.pullback {D : Trial} {k l : ℕ} {P : SourceTest D k}
    (hP : RestOnly P) (f : Fin k → Fin l) : RestOnly (fun σ => P (σ ∘ f)) :=
  fun σ τ h => hP (σ ∘ f) (τ ∘ f) (fun j => h (f j))

private theorem sourceEvaluation_eq_split {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (domain : sourceTestDomain D K trial)
    (factorization : ProbeRestFactorization D)
    (A : SourceChoices D) (factors : List (RawTreeTest D)) (hf : ∀ X ∈ factors, RestOnly X.test) :
    sourceJet A (sourceFace 0 0) [1] factors =
      splitSourceJet A 0 false [1] (factors.map restSplit) := by
  let ζ := sourceFace 0 0
  have hi (X : RawTreeTest D) (hX : RestOnly X.test) (B : AddressedAppend X.history) :
      (X.insert B (sourcePairTest D 1 (sourceDefect D))).value ζ =
        ((restSplit X).insert B 1 false).value 0 := by
    let z := meetLevel B.after.original.level
      (B.after.original.labels B.first) (B.after.original.labels B.second)
    let P : SourceTest D B.arity := fun σ => X.test (σ ∘ B.keep.spin) * sourceDefect D z (σ B.first) (σ B.second)
    have hP : RestOnly P := (RestOnly.pullback hX _).mul (sourceDefect_rest _ _ _)
    have testEq : (X.insert B (sourcePairTest D 1 (sourceDefect D))).test =
        fun σ => scalarPair B.first B.second σ * P σ := by
      funext σ
      dsimp [RawTreeTest.insert, insertedTest, scalarPair, P, z, sourcePairTest]
      ring
    have scalarEq : ((restSplit X).insert B 1 false).scalarTest = scalarPair B.first B.second := by
      funext σ
      simp [restSplit, SplitRawTreeTest.insert, insertedTest, scalarPair, sourcePairTest]
    change originalTestValue D ζ B.after.original (X.insert B (sourcePairTest D 1 (sourceDefect D))).test =
      originalTestValue D ζ B.after.original ((restSplit X).insert B 1 false).scalarTest *
        originalTestValue D ζ B.after.original P
    rw [testEq, scalarEq]
    exact factorization B.after B.first B.second P hP
  have hj (H : HistoryTree 2) : (rawIndependentTest D H (sourcePairTest D 1 (sourceDefect D))).value ζ =
      (splitIndependentRawTest D H 1 false).value 0 := by
    let z := meetLevel H.original.level (H.original.labels 0) (H.original.labels 1)
    let P : SourceTest D 2 := fun σ => sourceDefect D z (σ 0) (σ 1)
    have he : (splitIndependentRawTest D H 1 false).scalarTest = scalarPair (0 : Fin 2) 1 := by
      funext σ
      change sourcePairTest D 1 (fun _ _ _ => 1) z (σ (0 : Fin 2)) (σ (1 : Fin 2)) = _
      simp [scalarPair, sourcePairTest]
    calc
      _ = originalTestValue D ζ H.original (fun σ => scalarPair (0 : Fin 2) 1 σ * P σ) := rfl
      _ = originalTestValue D ζ H.original (scalarPair (0 : Fin 2) 1) *
          originalTestValue D ζ H.original P := factorization H 0 1 P (sourceDefect_rest _ _ _)
      _ = _ := by rw [← he]; rfl
  have hv (X : RawTreeTest D) : (restSplit X).value 0 = X.value ζ := restSplit_value normal domain X
  have eval : (fun Z : SplitRawTreeTest D => Z.value 0) ∘ restSplit = fun Y => Y.value ζ := funext hv
  suffices ∀ (pre post : List (RawTreeTest D)), (∀ X ∈ factors, RestOnly X.test) →
      differentiateSourceProduct A 1 (fun fs => sourceJet A ζ [] (pre ++ fs ++ post)) factors =
        splitSourceProduct A 1 false (fun fs => splitSourceJet A 0 false []
          (pre.map restSplit ++ fs ++ post.map restSplit)) (factors.map restSplit) by
    simpa [sourceJet, splitSourceJet, ζ] using congrArg (fun v : ℝ => incidentVariance D / 2 * v)
      (this [] [] hf)
  clear hf
  induction factors with
  | nil => simp [differentiateSourceProduct, splitSourceProduct]
  | cons X Xs ih =>
    intro pre post hs
    have tail := ih (pre ++ [X]) post (fun Y hY => hs Y (List.mem_cons_of_mem X hY))
    simp only [List.map_cons, differentiateSourceProduct, splitSourceProduct]
    rw [show (fun ys => sourceJet A ζ [] (pre ++ X :: ys ++ post)) =
        (fun ys => sourceJet A ζ [] ((pre ++ [X]) ++ ys ++ post)) by simp [List.append_assoc],
      tail]
    simp only [List.map_append, List.map_singleton, List.append_assoc, List.singleton_append]
    congr 1
    have recv (Ys : List (RawTreeTest D)) (Zs : List (SplitRawTreeTest D))
        (h : (Ys.map (fun Y => Y.value ζ)).prod = (Zs.map (fun Z => Z.value 0)).prod) :
        sourceJet A ζ [] (pre ++ (Ys ++ Xs) ++ post) =
          splitSourceJet A 0 false [] (pre.map restSplit ++ (Zs ++ Xs.map restSplit) ++ post.map restSplit) := by
      simp only [sourceJet, splitSourceJet, List.map_append, List.prod_append, List.map_map, eval, h]
    have insert (B : AddressedAppend X.history) := recv
      [X.insert B (sourcePairTest D 1 (sourceDefect D))] [(restSplit X).insert B 1 false]
      (by simpa using hi X (hs X (by simp)) B)
    have independent (w : ℝ) := recv
      [X, rawIndependentTest D ((A X.arity X.history).independent w) (sourcePairTest D 1 (sourceDefect D))]
      [restSplit X, splitIndependentRawTest D ((A X.arity X.history).independent w) 1 false]
      (by simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, hv, hj])
    simp only [List.append_assoc] at insert independent
    simp only [sourceEvaluationFor, splitEvaluationFor]
    apply congrArg (rankedSourceEvaluation D X.history.skeleton)
    congr 1
    · funext i j
      by_cases h : i ≠ j
      · simpa only [dite_eq_left h] using insert ((A X.arity X.history).oldPair i j h)
      · simp only [dite_eq_right h]
    · exact funext fun i => funext fun b => insert _
    · exact funext fun b => funext fun c => insert _
    · exact funext fun b => insert _
    · exact funext fun b => funext fun w => insert _
    · exact funext independent

private theorem integral_hasDerivWithinAt {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {f g : ℝ → Ω → ℝ} {C x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hInt : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (f t) μ)
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u,
      HasDerivWithinAt (fun y => f y u) (g t u) (Icc 0 1) t ∧ ‖g t u‖ ≤ C) :
    Integrable (g x) μ ∧ HasDerivWithinAt (fun t => ∫ u, f t u ∂μ)
      (∫ u, g x u ∂μ) (Icc 0 1) x := by
  let Q (t : ℝ) (u : Ω) := (f (sourceParameter t : ℝ) u - f x u) / (t - x)
  let l := 𝓝[Icc (0 : ℝ) 1 \ {x}] x
  have hmem : ∀ᶠ t in l, t ∈ Icc (0 : ℝ) 1 \ {x} := self_mem_nhdsWithin
  have hproj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (sourceParameter t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem _ ht)
  have hQ (t : ℝ) : AEStronglyMeasurable (Q t) μ := by
    simpa only [Q, div_eq_mul_inv, mul_comm, Pi.sub_apply] using
      (((hInt _ (sourceParameter t).property).sub (hInt x hx)).const_mul (t - x)⁻¹).aestronglyMeasurable
  have hlim (u : Ω) : Tendsto (fun t => Q t u) l (𝓝 (g x u)) := by
    apply (hasDerivWithinAt_iff_tendsto_slope.mp (hfg x hx u).1).congr'
    filter_upwards [hmem] with t ht
    simp only [slope_def_field, Q, hproj t ht.1]
  have hbound : ∀ᶠ t in l, ∀ᵐ u ∂μ, ‖Q t u‖ ≤ C := by
    filter_upwards [hmem] with t ht
    refine Eventually.of_forall fun u => ?_
    have hne : t ≠ x := ht.2
    simp only [Q, hproj t ht.1, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hfg t ht u).1) (fun t ht => (hfg t ht u).2) (convex_Icc _ _) hx ht.1
  have : l.NeBot := by
    dsimp [l]
    rw [← accPt_principal_iff_nhdsWithin, ← uniqueDiffWithinAt_iff_accPt]
    exact uniqueDiffOn_Icc zero_lt_one x hx
  have hC : Integrable (fun _ : Ω => C) μ := integrable_const _
  refine ⟨hC.mono' (aestronglyMeasurable_of_tendsto_ae l hQ (Eventually.of_forall hlim))
    (Eventually.of_forall fun u => (hfg x hx u).2), ?_⟩
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply (tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall hQ) hbound hC (Eventually.of_forall hlim)).congr'
  filter_upwards [hmem] with t ht
  rw [slope_def_field]
  simp only [Q, hproj t ht.1, integral_div, integral_sub (hInt t ht.1) (hInt x hx)]

def activeWithinTestsV3 {v k : ℕ} (f : WithinMove v k → ℝ) : RankedSourceTests v k where
  oldPair i j := if h : i ≠ j then f (.oldPair i j h) else 0
  oldFresh i a := f (.oldFresh i a)
  separate a b := f (.separate a b)
  same a := f (.same a)
  branch a w := f (.branch a w)
  independent _ := 0

private theorem withinMove_hasDerivWithinAt {D : Trial} {k : ℕ} (H : HistoryTree k)
    {f g : ℝ → WithinMove H.vertices k → ℝ} {C x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hInt : ∀ t ∈ Icc (0 : ℝ) 1, RankedSourceIntegrable D H.skeleton (activeWithinTestsV3 (f t)))
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u,
      HasDerivWithinAt (fun y => f y u) (g t u) (Icc 0 1) t ∧ ‖g t u‖ ≤ C) :
    HasDerivWithinAt (fun t => withinMoveIntegral (D := D) H (f t))
      (withinMoveIntegral (D := D) H (g x)) (Icc 0 1) x := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ := Marked.finite_addressRankMeasure D H.skeleton
  let _ := Marked.freeRanks_finite D
  let cutoff (a : AddressChoice H.vertices) := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  let same (F : WithinMove H.vertices k → ℝ) (a : AddressChoice H.vertices) :=
    cdf D (choiceAddress D H.skeleton a).2 * F (.same a)
  let branch (F : WithinMove H.vertices k → ℝ) (z : AddressChoice H.vertices × ℝ) :=
    if z.2 ∈ cutoff z.1 then F (.branch z.1 z.2) else 0
  have old : HasDerivWithinAt (fun t => ∑ i : Fin k, ∑ j : Fin k, (activeWithinTestsV3 (f t)).oldPair i j)
      (∑ i : Fin k, ∑ j : Fin k, (activeWithinTestsV3 (g x)).oldPair i j) (Icc 0 1) x := by
    apply HasDerivWithinAt.fun_sum
    intro i _
    apply HasDerivWithinAt.fun_sum
    intro j _
    by_cases hij : i = j
    · simpa [activeWithinTestsV3, hij] using hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)
    · simpa only [activeWithinTestsV3, dite_eq_left hij] using (hfg x hx (.oldPair i j hij)).1
  have fresh (i : Fin k) := integral_hasDerivWithinAt ω hx (fun t ht => (hInt t ht).1 i)
    (fun t ht a => hfg t ht (.oldFresh i a))
  have separate := integral_hasDerivWithinAt (ω.prod ω) hx (fun t ht => (hInt t ht).2.1)
    (fun t ht z => hfg t ht (.separate z.1 z.2))
  have sameDeriv := integral_hasDerivWithinAt ω (f := fun t => same (f t)) (g := fun t => same (g t))
    hx (fun t ht => (hInt t ht).2.2.1) (C := C) (by
      intro t ht a
      refine ⟨(hfg t ht (.same a)).1.const_mul _, ?_⟩
      change ‖cdf D (choiceAddress D H.skeleton a).2 * g t (.same a)‖ ≤ C
      unfold cdf
      rw [norm_mul, Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Paper.parisiCDF_le_one _ _)).trans
        (hfg t ht (.same a)).2)
  have branchDeriv := integral_hasDerivWithinAt (ω.prod ν) (f := fun t => branch (f t))
    (g := fun t => branch (g t)) hx (fun t ht => (hInt t ht).2.2.2.1) (C := C) (by
      intro t ht z
      by_cases hz : z.2 ∈ cutoff z.1
      · simpa only [branch, ite_eq_left hz] using hfg t ht (.branch z.1 z.2)
      · simpa only [branch, ite_eq_right hz, norm_zero] using
          ⟨hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ), hC⟩)
  have eval (F : WithinMove H.vertices k → ℝ)
      (sepInt : Integrable (fun z : AddressChoice H.vertices × AddressChoice H.vertices =>
        F (.separate z.1 z.2)) (ω.prod ω))
      (branchInt : Integrable (branch F) (ω.prod ν)) :
      (∑ i : Fin k, ∑ j : Fin k, (activeWithinTestsV3 F).oldPair i j) -
        2 * (∑ i : Fin k, ∫ a, F (.oldFresh i a) ∂ω) +
        (∫ z : AddressChoice H.vertices × AddressChoice H.vertices, F (.separate z.1 z.2) ∂(ω.prod ω)) +
        (∫ a, same F a ∂ω) + (∫ z, branch F z ∂(ω.prod ν)) =
      withinMoveIntegral (D := D) H F := by
    rw [integral_prod _ sepInt, integral_prod _ branchInt]
    have hcutoff (a : AddressChoice H.vertices) : MeasurableSet (cutoff a) :=
      measurableSet_lt measurable_const
        (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    have he (a : AddressChoice H.vertices) : (∫ w, branch F (a, w) ∂ν) =
        ∫ w in cutoff a, F (.branch a w) ∂ν := integral_indicator (hcutoff a)
    simp_rw [he]
    have pair (i j : Fin k) : (if i = j then 0 else (activeWithinTestsV3 F).oldPair i j) =
        (activeWithinTestsV3 F).oldPair i j := by by_cases h : i = j <;> simp [activeWithinTestsV3, h]
    change _ = rankedSourceEvaluation D H.skeleton (activeWithinTestsV3 F)
    simp only [rankedSourceEvaluation, pair]
    simp only [same, activeWithinTestsV3, integral_zero, mul_zero, add_zero]
    rfl
  have hfresh := (HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun (i : Fin k) _ => (fresh i).2)).const_mul (2 : ℝ)
  have h := (((old.sub hfresh).add separate.2).add sameDeriv.2).add branchDeriv.2
  exact (h.congr_deriv (eval (g x) separate.1 branchDeriv.1)).congr_of_mem
    (fun t ht => (eval (f t) (hInt t ht).2.1 (hInt t ht).2.2.2.1).symm) hx

private theorem withinMove_bound {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (f : WithinMove H.vertices k → ℝ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ u, ‖f u‖ ≤ B) :
    ‖withinMoveIntegral (D := D) H f‖ ≤ (4 * (k : ℝ)^2 + 2 * (k : ℝ) + 1) * B := by
  rw [Real.norm_eq_abs]
  change |rankedSourceEvaluation D H.skeleton (activeWithinTestsV3 f)| ≤ _
  have h (u : WithinMove H.vertices k) : |f u| ≤ B := by simpa only [Real.norm_eq_abs] using hb u
  apply Marked.abs_rankedSourceEvaluation_le D H.skeleton hk _ B hB
  · intro i j
    by_cases hij : i = j
    · simp [activeWithinTestsV3, hij, hB]
    · simpa only [activeWithinTestsV3, dite_eq_left hij] using h (.oldPair i j hij)
  · exact fun i a => h (.oldFresh i a)
  · exact fun a b => h (.separate a b)
  · exact fun a => h (.same a)
  · exact fun a w => h (.branch a w)
  · simpa only [activeWithinTestsV3, abs_zero] using fun (_ : ℝ) => hB

def ActiveConnectedSectionsV3 {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (f : ℝ → (u : A.FirstChoice) → A.SecondChoice u → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1,
    (∀ u, RankedSourceIntegrable D (u.apply A.first).after.skeleton (activeWithinTestsV3 (f t u))) ∧
    RankedSourceIntegrable D A.base.skeleton
      (activeWithinTestsV3 fun u => withinMoveIntegral (D := D) (u.apply A.first).after (f t u))

set_option maxHeartbeats 600000 in
private theorem connectedIntegral_hasDerivWithinAt {D : Trial} {k : ℕ}
    (A : ConnectedAppends D k) (hk : 0 < k)
    {f g : ℝ → (u : A.FirstChoice) → A.SecondChoice u → ℝ} {C x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C) (sections : ActiveConnectedSectionsV3 A f)
    (hfg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v,
      HasDerivWithinAt (fun y => f y u v) (g t u v) (Icc 0 1) t ∧ ‖g t u v‖ ≤ C) :
    HasDerivWithinAt (fun t => A.integral (f t)) (A.integral (g x)) (Icc 0 1) x := by
  let C' := (4 * ((k : ℝ) + 2)^2 + 2 * ((k : ℝ) + 2) + 1) * C
  unfold ConnectedAppends.integral
  refine withinMove_hasDerivWithinAt (D := D) A.base
    (f := fun t u => withinMoveIntegral (D := D) (u.apply A.first).after (f t u))
    (g := fun t u => withinMoveIntegral (D := D) (u.apply A.first).after (g t u))
    hx (C := C') (by dsimp [C']; positivity)
    (fun t ht => (sections t ht).2) ?_
  intro t ht u
  let H := (u.apply A.first).after
  have hu := Marked.addressedAppend_arity_bounds (u.apply A.first)
  refine ⟨withinMove_hasDerivWithinAt (D := D) H (f := fun y => f y u) (g := fun y => g y u)
    ht hC (fun y hy => (sections y hy).1 u)
    (fun y hy v => hfg y hy u v), ?_⟩
  refine (withinMove_bound (D := D) H (hk.trans_le hu.1) (g t u) hC
    (fun v => (hfg t ht u v).2)).trans ?_
  have hb : ((u.apply A.first).arity : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast hu.2
  dsimp only [C']
  gcongr

private theorem appendRestMoment_rest {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) : RestOnly (appendRestMoment (D := D) X false) :=
  (sourceDefect_rest _ _ _).mul (sourceDefect_rest _ _ _)

private theorem rawProtectedTest_rest {D : Trial} {k : ℕ} (i j : Fin k) (q : Level) :
    RestOnly (fun σ => rawProtectedTest D q false (σ i) (σ j)) := by
  intro σ τ h
  have hOverlap : sourceRestOverlap D (σ i) (σ j) = sourceRestOverlap D (τ i) (τ j) := by
    exact sub_left_inj.mp (sourceDefect_rest i j q σ τ h)
  exact congrArg (fun o => clip (endpointWidth D.N) (o - expectedSelfOverlap D q) - clipMean D q) hOverlap

private theorem appendRestMoment_bound {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (σ : Fin X.arity → SourceSpin D) :
    |appendRestMoment X false σ| ≤ 4 := by
  have hd (z : Level) (s t : SourceSpin D) : |sourceDefect D z s t| ≤ 2 := by
    have h := Marked.extendedMean_mem_unit D z
    have ho : |sourceRestOverlap D s t| ≤ 1 := Marked.comparison_abs_overlap_le _ _
    have hm : |extendedMean D z| ≤ 1 := by rw [abs_of_nonneg h.1]; exact h.2
    exact (abs_sub (sourceRestOverlap D s t) (extendedMean D z)).trans (by linarith)
  simp only [appendRestMoment, restoredDefect, Bool.false_eq_true, ↓reduceIte, abs_mul]
  exact (mul_le_mul (hd _ _ _) (hd _ _ _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem rawProtectedTest_bound (D : Trial) (q : Level) (σ τ : SourceSpin D) :
    |rawProtectedTest D q false σ τ| ≤ endpointWidth D.N + |clipMean D q| := by
  have hc (t : ℝ) : |clip (endpointWidth D.N) t| ≤ endpointWidth D.N := by
    have hn : 0 ≤ endpointWidth D.N := by unfold endpointWidth; positivity
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  exact (abs_sub _ _).trans (add_le_add (hc _) le_rfl)

private theorem summand_arity {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    k ≤ (A.summand u v).arity ∧ (A.summand u v).arity ≤ k + 4 := by
  have hu := Marked.addressedAppend_arity_bounds (u.apply A.first)
  have hv := Marked.addressedAppend_arity_bounds (v.apply (A.second u))
  exact ⟨hu.1.trans hv.1, hv.2.trans (by omega)⟩

private abbrev factor {D : Trial} {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H)
    (P : SourceTest D X.arity) : RawTreeTest D := ⟨X.arity, X.history, P⟩

private def quadraticJet {D : Trial} {k : ℕ} {H : HistoryTree k} (A : SourceChoices D)
    (x : ℝ) (moves : List (Fin 2)) (X : ConnectedSummand H) (P : Option (SourceTest D X.arity)) : ℝ :=
  let f := appendRestMoment X false
  match P with
  | none => sourceJet A (sourceFace 0 x) moves [factor X f]
  | some F => sourceJet A (sourceFace 0 x) moves [factor X (fun σ => F σ * f σ)] -
      sourceJet A (sourceFace 0 x) moves [factor X F, factor X f]

def activeQuadraticRestMomentV3 {D : Trial} {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (P : Option (SourceTest D X.arity)) (x : ℝ) : ℝ :=
  let f := appendRestMoment X false
  match P with
  | none => originalTestValue D (sourceFace 0 x) X.history.original f
  | some F => restCovarianceAt X.history F f x

private theorem quadraticJet_nil {D : Trial} {k : ℕ} {H : HistoryTree k} (A : SourceChoices D)
    (x : ℝ) (X : ConnectedSummand H) (P : Option (SourceTest D X.arity)) :
    quadraticJet A x [] X P = activeQuadraticRestMomentV3 X P x := by
  cases P <;> simp [quadraticJet, activeQuadraticRestMomentV3, sourceJet, RawTreeTest.value, restCovarianceAt]

private def quadraticSplit {D : Trial} {k : ℕ} {H : HistoryTree k} (A : SourceChoices D)
    (X : ConnectedSummand H) (P : Option (SourceTest D X.arity)) : ℝ :=
  let f := appendRestMoment X false
  match P with
  | none => splitSourceJet A 0 false [1] [restSplit (factor X f)]
  | some F => splitSourceJet A 0 false [1] [restSplit (factor X (fun σ => F σ * f σ))] -
      splitSourceJet A 0 false [1] [restSplit (factor X F), restSplit (factor X f)]

private theorem quadraticJet_eq_split {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (normal : RawNormalizationStatement) (domain : sourceTestDomain D K trial)
    (factorization : ProbeRestFactorization D) (A : SourceChoices D)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (P : Option (SourceTest D X.arity))
    (hP : ∀ F, P = some F → RestOnly F) : quadraticJet A 0 [1] X P = quadraticSplit A X P := by
  let f := appendRestMoment (D := D) X false
  have hf : RestOnly f := appendRestMoment_rest X
  have one (R : SourceTest D X.arity) (hr : RestOnly R) :=
    sourceEvaluation_eq_split normal domain factorization A [factor X R]
      (by simpa only [List.mem_singleton, forall_eq] using hr)
  cases P with
  | none => exact one f hf
  | some F =>
    have hF := hP F rfl
    have two := sourceEvaluation_eq_split normal domain factorization A [factor X F, factor X f]
      (by
        intro R hR
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl
        · exact hF
        · exact hf)
    exact congrArg₂ (· - ·) (one _ (hF.mul hf)) two

private theorem quadraticJet_derivative {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (domain : sourceTestDomain D K trial) {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (hX : 0 < X.arity) (hX' : X.arity ≤ 8)
    (P : Option (SourceTest D X.arity)) {M x : ℝ} (hM : 1 ≤ M) (hx : x ∈ Icc (0 : ℝ) 1)
    (hP : ∀ F, P = some F → ∀ σ, |F σ| ≤ M) :
    HasDerivWithinAt (fun t => quadraticJet A t [] X P) (quadraticJet A x [1] X P) (Icc 0 1) x ∧
      ‖quadraticJet A x [1] X P‖ ≤ 2 * Marked.sourceJetEnvelope D 1 16 (4 * M) := by
  let f := appendRestMoment (D := D) X false
  have hf (σ : Fin X.arity → SourceSpin D) : |f σ| ≤ 4 := appendRestMoment_bound X σ
  let E := Marked.sourceJetEnvelope D 1 16 (4 * M)
  have hE : 0 ≤ E := Marked.sourceJetEnvelope_nonneg _ _ _ (by linarith)
  have raw (xs : List (RawTreeTest D)) (hs : Marked.rawTestArity xs ≤ 16)
      (hb : Marked.rawTestsBounded (4 * M) xs) :
      HasDerivWithinAt (fun t => sourceJet A (sourceFace 0 t) [] xs)
        (sourceJet A (sourceFace 0 x) [1] xs) (Icc 0 1) x ∧
        ‖sourceJet A (sourceFace 0 x) [1] xs‖ ≤ E := by
    refine ⟨sourceFace_derivative jets domain realized xs (fun Y hY => (hb Y hY).1) hx, ?_⟩
    simpa only [Real.norm_eq_abs, E, List.length_cons, List.length_nil] using
      Marked.abs_sourceJet_le A (sourceFace 0 x) [1] xs 16 _
      (by linarith) hs hb (fun _ H => raw_probability normal domain _ H.original)
  have one (R : SourceTest D X.arity) (hR : ∀ σ, |R σ| ≤ 4 * M) :=
    raw [factor X R] (by simpa [Marked.rawTestArity] using hX'.trans (by decide : 8 ≤ 16))
      (by intro Y hY; simp only [List.mem_singleton] at hY; subst Y; exact ⟨hX, hR⟩)
  have hf' (σ : Fin X.arity → SourceSpin D) : |f σ| ≤ 4 * M := (hf σ).trans (by linarith)
  cases P with
  | none => exact ⟨(one f hf').1, (one f hf').2.trans (by linarith)⟩
  | some F =>
    have hF := hP F rfl
    have product (σ : Fin X.arity → SourceSpin D) : |F σ * f σ| ≤ 4 * M := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hf σ) (hF σ) (abs_nonneg _) (by norm_num)
    have ht := raw [factor X F, factor X f]
      (by simp only [Marked.rawTestArity, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]; omega)
      (by
        intro Y hY
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
        rcases hY with rfl | rfl
        · exact ⟨hX, fun σ => (hF σ).trans (by linarith)⟩
        · exact ⟨hX, hf'⟩)
    have hp := one _ product
    exact ⟨hp.1.sub ht.1, (norm_sub_le _ _).trans ((add_le_add hp.2 ht.2).trans_eq (by ring))⟩

private def QuadraticSections {D : Trial} {k : ℕ} (C : ConnectedAppends D k)
    (left right : Fin k) (P : (X : ConnectedSummand C.base) → Option (SourceTest D X.arity)) : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ (∀ u v, ‖scalarSourceCumulant D (C.summand u v) left right‖ ≤ W) ∧
    ActiveConnectedSectionsV3 C (fun t u v =>
      let X := C.summand u v
      scalarSourceCumulant D X left right * activeQuadraticRestMomentV3 X (P X) t)

set_option maxHeartbeats 800000 in
private theorem connectedQuadratic_derivative {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (domain : sourceTestDomain D K trial) {A : SourceChoices D} (realized : RealizedSourceChoices D A)
    (factorization : ProbeRestFactorization D) {k : ℕ} (C : ConnectedAppends D k)
    (hk : 0 < k) (hk' : k ≤ 4) (hasProtected : Bool) (left right : Fin k)
    (P : (X : ConnectedSummand C.base) → Option (SourceTest D X.arity))
    {M : ℝ} (hM : 1 ≤ M)
    (hP : ∀ X F, P X = some F → RestOnly F ∧ ∀ σ, |F σ| ≤ M)
    (sections : QuadraticSections C left right P) :
    HasDerivWithinAt (fun t => connectedQuadraticWith D hasProtected C left right
      (fun X => activeQuadraticRestMomentV3 X (P X) t))
      (connectedQuadraticWith D hasProtected C left right (fun X => quadraticSplit A X (P X)))
      (Icc 0 1) 0 := by
  obtain ⟨W, hW, wBound, charts⟩ := sections
  let E := 2 * Marked.sourceJetEnvelope D 1 16 (4 * M)
  have hE : 0 ≤ E := mul_nonneg (by norm_num) (Marked.sourceJetEnvelope_nonneg _ _ _ (by linarith))
  have h := connectedIntegral_hasDerivWithinAt C hk
    (g := fun t u v => let X := C.summand u v
      scalarSourceCumulant D X left right * quadraticJet A t [1] X (P X))
    (by norm_num : (0 : ℝ) ∈ Icc 0 1) (mul_nonneg hW hE) charts (by
      intro t ht u v
      let X := C.summand u v
      have hs := summand_arity C u v
      have hsize : X.arity ≤ 8 := hs.2.trans (by omega)
      have hp := quadraticJet_derivative jets normal domain realized X (hk.trans_le hs.1) hsize
        (P X) hM ht (fun F hF => (hP X F hF).2)
      refine ⟨by simpa only [quadraticJet_nil] using hp.1.const_mul (scalarSourceCumulant D X left right), ?_⟩
      rw [norm_mul]
      exact mul_le_mul (wBound u v) hp.2 (norm_nonneg _) hW)
  have he (u : C.FirstChoice) (v : C.SecondChoice u) :=
    quadraticJet_eq_split normal domain factorization A (C.summand u v) (P (C.summand u v))
      (fun F hF => (hP _ F hF).1)
  have hd := h.const_mul (sourcePrefactor D hasProtected)
  exact hd.congr_deriv (by simp only [connectedQuadraticWith, he])

private theorem response_scalar_clock (transport : VarianceMapTransportStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag) :
    Monotone (varianceMap D) ∧ varianceMap D 0 = 0 ∧ varianceMap D 1 = 1 ∧
      imageProfile D ∈ scalarFloor D.s := by
  have tr := transport D K tag domain.2.2
  cases tag with
  | ordinary =>
    change varianceMap D = id at tr
    have hprofile : imageProfile D = D.profile.val := by
      apply ProbabilityMeasure.toMeasure_injective
      simp [imageProfile, tr]
    rw [hprofile, tr]
    exact ⟨monotone_id, rfl, rfl, D.profile.property⟩
  | hard =>
    obtain ⟨⟨_, _, _, _, hm, h₀, h₁, _⟩, hmasses⟩ := tr
    exact ⟨hm.monotone, h₀, h₁, hmasses.2.1⟩
  | middle =>
    obtain ⟨⟨_, _, _, _, hm, h₀, h₁, _⟩, hmasses⟩ := tr
    exact ⟨hm.monotone, h₀, h₁, hmasses.2.1⟩

theorem activeScalarCumulant_abs_le_sixV3 (rows : RowKernelStatement) (transport : VarianceMapTransportStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (l r : Fin k) :
    |scalarSourceCumulant D X l r| ≤ 6 := by
  obtain ⟨hm, h₀, h₁, hf⟩ := response_scalar_clock transport domain
  let G := X.history.original
  let R := responseScalarRow D
  have hs : 0 ≤ scalarSpeed D :=
    add_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (Marked.incidentVariance_nonneg D)
  have hR : AdmissibleRow R := by
    refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, hf, fun _ => le_rfl, ?_⟩
    intro i
    change scalarSpeed D * ((0 : Level) : ℝ) = 0 ∧
      Monotone (fun q : Level => scalarSpeed D * (q : ℝ)) ∧ _
    have hlin : LipschitzWith 1 (fun q : Level => (q : ℝ)) := LipschitzWith.subtype_val _
    exact ⟨by simp, fun _ _ h => mul_le_mul_of_nonneg_left h hs,
      ⟨_, (lipschitzWith_smul (β := ℝ) (scalarSpeed D)).comp hlin⟩⟩
  let : IsProbabilityMeasure (rawLaw R (varianceMap D ∘ G.level) G.tree) :=
    (rows 1 R hR).2.2.2.2.2.2.2 _ _ _
      (by simp only [Function.comp_apply, G.schedule.2.1, h₁])
      (hm.comp_antitone G.schedule.1)
      (by simp only [Function.comp_apply, G.schedule.2.2, h₀])
  have h (B : Finset (Fin 3)) : |scalarPairMoment D X l r B| ≤ 1 := by
    unfold scalarPairMoment
    have hpay : ∀ᵐ z ∂rawLaw R (varianceMap D ∘ G.level) G.tree,
        ‖∏ b ∈ B, let ab := X.pair l r b
          let ε := fun i => spinAt (T := G.tree) (E := VectorBrownianSample 1)
            (S := Configuration 1) (G.labels i) z.2
          Paper.spinSign (ε ab.1 0) * Paper.spinSign (ε ab.2 0)‖ ≤ (1 : ℝ) :=
      ae_of_all _ fun z => by simp [Real.norm_eq_abs]
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hpay
  let m := scalarPairMoment D X l r
  have hprod (B C : Finset (Fin 3)) : |m B * m C| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (h B) (h C) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have htriple : |2 * m {0} * m {1} * m {2}| ≤ 2 := by
    rw [show 2 * m {0} * m {1} * m {2} = (2 * m {0}) * (m {1} * m {2}) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (h {0}) (by norm_num)) (hprod {1} {2})
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  let a := m {0,1,2}
  let b := m {0} * m {1,2}
  let c := m {1} * m {0,2}
  let d := m {2} * m {0,1}
  let e := 2 * m {0} * m {1} * m {2}
  change |a-b-c-d+e| ≤ 6
  linarith only [h ({0,1,2} : Finset (Fin 3)), hprod {0} {1,2}, hprod {1} {0,2}, hprod {2} {0,1},
    htriple, abs_sub a b, abs_sub (a-b) c, abs_sub (a-b-c) d, abs_add_le (a-b-c-d) e]

def ActiveQuadraticRestorationSectionsV3 (D : Trial) (tag : MarkedTest) (p q : Level) : Prop :=
  match tag with
  | .oneOriginal => ∀ h : Nonempty (singleForkAppendsChoice D p),
      let C := (Classical.choice h).val
      ActiveConnectedSectionsV3 C (fun t u v =>
        let X := C.summand u v
        scalarSourceCumulant D X 0 1 * activeQuadraticRestMomentV3 (D := D) X none t)
  | .protectedPair => ∀ h : Nonempty (protectedAppendsChoice D p q),
      let C := (Classical.choice h).val
      ActiveConnectedSectionsV3 C (fun t u v =>
        let X := C.summand u v
        scalarSourceCumulant D X 0 1 * activeQuadraticRestMomentV3 X
          (some fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3))) t)

def ActiveQuadraticRestorationSectionsV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (trial : TrialClass), sourceTestDomain D K trial →
    ∀ (tag : MarkedTest) (p q : Level), activeOriginalDomain D tag p q →
      ActiveQuadraticRestorationSectionsV3 D tag p q

theorem activeQuadraticRestorationDerivativeV3_of_sections
    (appends : CompensatedSourceOldAndFreshAttachmentsStatement)
    (jets : CompensatedSourceRepeatedSourceJetStatement) (normal : RawNormalizationStatement)
    (rows : RowKernelStatement) (transport : VarianceMapTransportStatement)
    (sections : ActiveQuadraticRestorationSectionsV3Statement) :
    ActiveQuadraticRestorationDerivativeStatement := by
  intro D K trial domain tag p q originals
  have hA : Nonempty (realizedChoices D) := by
    obtain ⟨A, hA⟩ := appends.2 D K trial domain
    exact ⟨⟨A, hA⟩⟩
  let a := Classical.choice hA
  have chosen := sections D K trial domain tag p q originals
  have factorization : ProbeRestFactorization D := probeRestFactorization_of_normalizationV3 normal domain
  have bound {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (l r : Fin k) :
      ‖scalarSourceCumulant D X l r‖ ≤ 6 := by
    rw [Real.norm_eq_abs]
    exact activeScalarCumulant_abs_le_sixV3 rows transport domain X l r
  cases tag with
  | oneOriginal =>
    unfold activeQuadratic
    by_cases h : Nonempty (singleForkAppendsChoice D p)
    · have data : QuadraticSections (Classical.choice h).val 0 1 (fun _ => none) := ⟨6, by norm_num, fun u v => bound _ 0 1, chosen h⟩
      have hd := connectedQuadratic_derivative jets normal domain a.property
        factorization _ (by decide) (by decide) false 0 1 (fun _ => none)
        (M := 1) le_rfl (by intro X F e; cases e) data
      simpa only [quadraticRestorationSlope, chooseSourceValue, dite_eq_left hA, dite_eq_left h,
        activeQuadraticRestMomentV3, quadraticSplit, a] using hd
    · simpa [quadraticRestorationSlope, chooseSourceValue, hA, h] using
        hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)
  | protectedPair =>
    unfold activeQuadratic
    by_cases h : Nonempty (protectedAppendsChoice D p q)
    · let C := (Classical.choice h).val
      let P (X : ConnectedSummand C.base) : SourceTest D X.arity :=
        fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3))
      let M := 1 + (endpointWidth D.N + |clipMean D q|)
      have hb : 1 ≤ M := le_add_of_nonneg_right (by unfold endpointWidth; positivity)
      have hp (X : ConnectedSummand C.base) : RestOnly (P X) ∧ ∀ σ, |P X σ| ≤ M := by
        refine ⟨rawProtectedTest_rest _ _ _, fun σ => (rawProtectedTest_bound D q _ _).trans ?_⟩
        dsimp [M]
        linarith
      have hd := connectedQuadratic_derivative jets normal domain a.property
        factorization C (by decide) (by decide) true 0 1 (fun X => some (P X))
        hb (fun X F e => (Option.some.inj e) ▸ hp X)
        ⟨6, by norm_num, fun u v => bound _ 0 1, chosen h⟩
      simpa only [quadraticRestorationSlope, chooseSourceValue, dite_eq_left hA, dite_eq_left h,
        activeQuadraticRestMomentV3, quadraticSplit, a, C, P] using hd
    · simpa [quadraticRestorationSlope, chooseSourceValue, hA, h] using
        hasDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) (0 : ℝ)

end SKUpper
