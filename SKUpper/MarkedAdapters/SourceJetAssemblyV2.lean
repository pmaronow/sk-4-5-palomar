module
public import SKUpper.Statements.III.CompensatedSourceParts
public import SKUpper.Marked.ComparisonJetBound

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal Classical

namespace SKUpper.Marked

@[expose] public def SourceAxisRawDerivativeV2 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (A : SourceChoices D), RealizedSourceChoices D A →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ ζ color (P : SourceTest D k),
    HasDerivWithinAt (fun x => originalTestValue D (sourceAxis ζ color x) H.original P)
      (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton
        (rankedSourceTests D (A k H) ζ color P)) (Icc 0 1) (ζ color : ℝ)

private theorem sourceAxis_replace (ζ : SourceParameters) (color : Fin 2) (x y : ℝ) :
    sourceAxis (sourceAxis ζ color x) color y = sourceAxis ζ color y := by
  simp [sourceAxis, Function.update_idem]

private theorem sourceAxis_coe (ζ : SourceParameters) (color : Fin 2) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) : ((sourceAxis ζ color x) color : ℝ) = x := by
  simp [sourceAxis, sourceParameter, projIcc_of_mem zero_le_one hx]

private theorem sourceAxis_value_at (ζ : SourceParameters) (color : Fin 2) :
    sourceAxis ζ color (ζ color : ℝ) = ζ := by
  have h : sourceParameter (ζ color : ℝ) = ζ color :=
    Subtype.ext (by simp [sourceParameter, projIcc_of_mem zero_le_one (ζ color).property])
  simp [sourceAxis, h]

private theorem repeatedSourceJet_of_axisDerivatives
    (hderiv : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      sourceTestDomain D K tag → ∀ (A : SourceChoices D), RealizedSourceChoices D A →
      ∀ (factors : List (RawTreeTest D)), (∀ X ∈ factors, 0 < X.arity) →
      ∀ (moves : List (Fin 2)) (ζ : SourceParameters) (color : Fin 2), moves.length ≤ 4 →
        HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) moves factors)
          (sourceJet A ζ (moves ++ [color]) factors) (Icc 0 1) (ζ color : ℝ)) :
    CompensatedSourceRepeatedSourceJetStatement := by
  intro D K tag hD A hA factors hpos moves ζ color hmoves
  dsimp only
  have hd (ms : List (Fin 2)) (hm : ms.length ≤ 4) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (fun y => sourceJet A (sourceAxis ζ color y) ms factors)
        (sourceJet A (sourceAxis ζ color x) (ms ++ [color]) factors) (Icc 0 1) x := by
    simpa only [sourceAxis_replace, sourceAxis_coe ζ color x hx] using
      hderiv D K tag hD A hA factors hpos ms (sourceAxis ζ color x) color hm
  have hslope : ContinuousOn (fun x => sourceJet A (sourceAxis ζ color x)
      (moves ++ [color]) factors) (Icc 0 1) := by
    intro x hx
    exact (hd (moves ++ [color]) (by simp; omega) x hx).continuousWithinAt
  refine ⟨hslope, ?_, hd moves (by omega) _ (ζ color).property⟩
  intro a b hab
  have hab' : (a : ℝ) ≤ (b : ℝ) := hab
  have hsub : Icc (a : ℝ) (b : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc a.property.1 b.property.2
  have hvalue : ContinuousOn (fun x => sourceJet A (sourceAxis ζ color x) moves factors)
      (Icc 0 1) := fun x hx => (hd moves (by omega) x hx).continuousWithinAt
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab' (hvalue.mono hsub)
  · intro x hx
    have hleft := a.property.1.trans_lt hx.1
    have hright := hx.2.trans_le b.property.2
    exact (hd moves (by omega) x ⟨hleft.le, hright.le⟩).hasDerivAt
      (Icc_mem_nhds hleft hright)
  · exact (hslope.mono hsub).intervalIntegrable_of_Icc hab'

private theorem inserted_value {D : Trial} (X : RawTreeTest D)
    (B : AddressedAppend X.history) (ζ : SourceParameters) (color : Fin 2) :
    (X.insert B (sourcePairTest D color (sourceDefect D))).value ζ =
      graftValue D ζ color (addressedGraft B) X.test := by
  unfold RawTreeTest.value RawTreeTest.insert originalTestValue insertedTest graftValue
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => (mul_assoc _ _ _).symm

private theorem independent_value (D : Trial) (H : HistoryTree 2)
    (ζ : SourceParameters) (color : Fin 2) :
    (rawIndependentTest D H (sourcePairTest D color (sourceDefect D))).value ζ =
      graftValue D ζ color (pairGraft H.original) (fun _ => 1) := by
  unfold RawTreeTest.value originalTestValue rawIndependentTest graftValue
  apply integral_congr_ae
  filter_upwards with y
  dsimp [sourcePairTest, sourceRestOverlap, sourceDefect, sourceProbeFeature, pairGraft, probeSite]
  rw [one_mul]

private theorem sourceEvaluationFor_product (D : Trial) (X : RawTreeTest D)
    (A : AddressedSource D X.history) (ζ : SourceParameters) (color : Fin 2) :
    sourceEvaluationFor X A (sourcePairTest D color (sourceDefect D))
        (fun factors => (factors.map (fun Y => Y.value ζ)).prod) =
      rankedSourceEvaluation D X.history.skeleton (rankedSourceTests D A ζ color X.test) := by
  simp only [sourceEvaluationFor, rankedSourceTests, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, inserted_value, independent_value]
  rfl

private theorem sourceJet_singleton_one {D : Trial} (A : SourceChoices D) (X : RawTreeTest D)
    (ζ : SourceParameters) (color : Fin 2) :
    sourceJet A ζ [color] [X] = incidentVariance D / 2 *
      rankedSourceEvaluation D X.history.skeleton
        (rankedSourceTests D (A X.arity X.history) ζ color X.test) := by
  simp only [sourceJet, differentiateSourceProduct, List.append_nil, add_zero,
    sourceEvaluationFor_product]

private theorem sourceJet_singleton_derivative_of_raw
    (hraw : SourceAxisRawDerivativeV2)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hD : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A) (X : RawTreeTest D)
    (hX : 0 < X.arity) (ζ : SourceParameters) (color : Fin 2) :
    HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) [] [X])
      (sourceJet A ζ [color] [X]) (Icc 0 1) (ζ color : ℝ) := by
  rw [sourceJet_singleton_one]
  simpa only [sourceJet, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    RawTreeTest.value] using
    hraw D K tag hD A hA X.arity X.history hX ζ color X.test

private theorem sourceEvaluationFor_mul {D : Trial} (X : RawTreeTest D)
    (A : AddressedSource D X.history)
    (F : Level → SourceSpin D → SourceSpin D → ℝ)
    (receive : List (RawTreeTest D) → ℝ) (c : ℝ) :
    sourceEvaluationFor X A F (fun factors => receive factors * c) =
      sourceEvaluationFor X A F receive * c := by
  classical
  have hpair (i j : Fin X.arity) :
      (if h : i ≠ j then receive [X.insert (A.oldPair i j h) F] * c else 0) =
        (if h : i ≠ j then receive [X.insert (A.oldPair i j h) F] else 0) * c := by
    split <;> simp_all
  have hdiag (i j : Fin X.arity) (a : ℝ) :
      (if i = j then 0 else a * c) = (if i = j then 0 else a) * c := by
    split <;> simp_all
  simp only [sourceEvaluationFor, rankedSourceEvaluation, hpair, hdiag,
    ← mul_assoc, integral_mul_const, ← Finset.sum_mul]
  ring

private theorem differentiateSourceProduct_mul {D : Trial} (A : SourceChoices D) (color : Fin 2)
    (receive : List (RawTreeTest D) → ℝ) (factors : List (RawTreeTest D)) (c : ℝ) :
    differentiateSourceProduct A color (fun ys => receive ys * c) factors =
      differentiateSourceProduct A color receive factors * c := by
  induction factors generalizing receive with
  | nil => simp [differentiateSourceProduct]
  | cons X Xs ih =>
    simp only [differentiateSourceProduct]
    rw [show (fun ys => receive (ys ++ Xs) * c) = (fun ys => (fun zs => receive (zs ++ Xs)) ys * c)
      from rfl, sourceEvaluationFor_mul, ih (fun ys => receive (X :: ys)), add_mul]

private theorem sourceJet_one_cons {D : Trial} (A : SourceChoices D) (ζ : SourceParameters)
    (color : Fin 2) (X : RawTreeTest D) (Xs : List (RawTreeTest D)) :
    sourceJet A ζ [color] (X :: Xs) =
      sourceJet A ζ [color] [X] * sourceJet A ζ [] Xs +
      X.value ζ * sourceJet A ζ [color] Xs := by
  let P := fun fs : List (RawTreeTest D) => (fs.map (fun Y => Y.value ζ)).prod
  have hp (Ys : List (RawTreeTest D)) : P (Ys ++ Xs) = P Ys * P Xs := by
    simp [P]
  have hc (Ys : List (RawTreeTest D)) : P (X :: Ys) = P Ys * X.value ζ := by
    simp [P, mul_comm]
  change incidentVariance D / 2 * differentiateSourceProduct A color P (X :: Xs) =
    incidentVariance D / 2 * differentiateSourceProduct A color P [X] * P Xs +
      X.value ζ * (incidentVariance D / 2 * differentiateSourceProduct A color P Xs)
  simp only [differentiateSourceProduct.eq_2, differentiateSourceProduct.eq_1, List.append_nil,
    add_zero, hp, hc, sourceEvaluationFor_mul, differentiateSourceProduct_mul]
  ring

private theorem sourceJet_product_derivative_of_raw
    (hraw : SourceAxisRawDerivativeV2)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (hD : sourceTestDomain D K tag)
    (A : SourceChoices D) (hA : RealizedSourceChoices D A)
    (factors : List (RawTreeTest D)) (hpos : ∀ X ∈ factors, 0 < X.arity)
    (ζ : SourceParameters) (color : Fin 2) :
    HasDerivWithinAt (fun x => sourceJet A (sourceAxis ζ color x) [] factors)
      (sourceJet A ζ [color] factors) (Icc 0 1) (ζ color : ℝ) := by
  induction factors with
  | nil =>
    simp only [sourceJet, List.map_nil, List.prod_nil, differentiateSourceProduct, mul_zero]
    exact hasDerivWithinAt_const (ζ color : ℝ) (Icc 0 1) (1 : ℝ)
  | cons X Xs ih =>
    have hX := sourceJet_singleton_derivative_of_raw hraw D K tag hD A hA X
      (hpos X List.mem_cons_self) ζ color
    have hXs := ih (fun Y hY => hpos Y (List.mem_cons_of_mem X hY))
    rw [sourceJet_one_cons]
    have h := hX.mul hXs
    simpa only [Pi.mul_def, sourceJet.eq_1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, sourceAxis_value_at] using h

private theorem sourceIntegral_hasDerivWithinAt {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {f g : ℝ → E → ℝ} {C x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hb : Integrable (fun _ : E => C) μ)
    (hInt : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (f t) μ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, HasDerivWithinAt (fun u => f u a) (g t a) (Icc 0 1) t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, ‖g t a‖ ≤ C) :
    Integrable (g x) μ ∧ HasDerivWithinAt (fun t => ∫ a, f t a ∂μ)
      (∫ a, g x a ∂μ) (Icc 0 1) x := by
  let Q (t : ℝ) (a : E) := (f (sourceParameter t : ℝ) a - f x a) / (t - x)
  let l := 𝓝[Icc (0 : ℝ) 1 \ {x}] x
  have hmem : ∀ᶠ t in l, t ∈ Icc (0 : ℝ) 1 \ {x} := self_mem_nhdsWithin
  have hproj (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (sourceParameter t : ℝ) = t := by
    simp [sourceParameter, projIcc_of_mem zero_le_one ht]
  have hQ (t : ℝ) : AEStronglyMeasurable (Q t) μ := by
    simpa only [Q, div_eq_mul_inv, mul_comm, Pi.sub_apply] using
      (((hInt _ (sourceParameter t).property).sub (hInt x hx)).const_mul (t - x)⁻¹).aestronglyMeasurable
  have hlim (a : E) : Tendsto (fun t => Q t a) l (𝓝 (g x a)) := by
    apply (hasDerivWithinAt_iff_tendsto_slope.mp (hd x hx a)).congr'
    filter_upwards [hmem] with t ht
    simp only [slope_def_field, Q, hproj t ht.1]
  have hbound : ∀ᶠ t in l, ∀ᵐ a ∂μ, ‖Q t a‖ ≤ C := by
    filter_upwards [hmem] with t ht
    refine Eventually.of_forall fun a => ?_
    have hne : t ≠ x := ht.2
    simp only [Q, hproj t ht.1, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u hu => hd u hu a) (fun u hu => hg u hu a) (convex_Icc _ _) hx ht.1
  have : l.NeBot := by
    dsimp [l]
    rw [← accPt_principal_iff_nhdsWithin, ← uniqueDiffWithinAt_iff_accPt]
    exact uniqueDiffOn_Icc zero_lt_one x hx
  refine ⟨hb.mono' (aestronglyMeasurable_of_tendsto_ae l hQ (Eventually.of_forall hlim))
    (Eventually.of_forall (hg x hx)), ?_⟩
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply (tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall hQ) hbound hb (Eventually.of_forall hlim)).congr'
  filter_upwards [hmem] with t ht
  rw [slope_def_field]
  simp only [Q, hproj t ht.1, integral_div, integral_sub (hInt t ht.1) (hInt x hx)]

private instance finiteFreeRanks (s : ℝ) : IsFiniteMeasure (freeRanks s) := by
  unfold freeRanks
  infer_instance

private instance finiteAddressRankMeasure (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) :
    IsFiniteMeasure (addressRankMeasure D T) := by
  let atom (i : Fin (v+1)) : Measure (AddressChoice v) :=
    ENNReal.ofReal (((outgoingCount T i : ℝ) - 1) * cdf D (T.level i)) • Measure.dirac (.inl i)
  let fiber (i : Fin (v+1)) : Measure (AddressChoice v) :=
    ((freeRanks D.s).restrict
      {w | legalAddress T (i, freeQuantile D w)}).map (fun w => Sum.inr (i, w))
  have (i : Fin (v+1)) : IsFiniteMeasure (atom i + fiber i) := by
    have : IsFiniteMeasure (fiber i) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (atom i) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    infer_instance
  change IsFiniteMeasure (∑ i : Fin (v+1), (atom i + fiber i))
  infer_instance

private def sourceRows {D : Trial} (X : RawTreeTest D)
    (A : AddressedSource D X.history) (color : Fin 2)
    (receive : List (RawTreeTest D) → ℝ) : RankedSourceTests X.history.vertices X.arity :=
  let F := sourcePairTest D color (sourceDefect D)
  let insert := fun B => receive [X.insert B F]
  { oldPair := fun i j => if h : i ≠ j then insert (A.oldPair i j h) else 0
    oldFresh := fun i b => insert (A.oldFresh i b)
    separate := fun b c => insert (A.separate b c)
    same := fun b => insert (A.same b)
    branch := fun b w => insert (A.branch b w)
    independent := fun w => receive [X, rawIndependentTest D (A.independent w) F] }

private theorem rankedSourceEvaluation_hasDerivWithinAt
    (D : Trial) {v k : ℕ} (T : MarkedSkeleton v k) (f g : ℝ → RankedSourceTests v k)
    {x C : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, RankedSourceIntegrable D T (f t))
    (hpair : ∀ i j, HasDerivWithinAt (fun t => (f t).oldPair i j)
      ((g x).oldPair i j) (Icc 0 1) x)
    (hfresh : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i a, HasDerivWithinAt
      (fun u => (f u).oldFresh i a) ((g t).oldFresh i a) (Icc 0 1) t ∧
        ‖(g t).oldFresh i a‖ ≤ C)
    (hsep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, HasDerivWithinAt
      (fun u => (f u).separate a b) ((g t).separate a b) (Icc 0 1) t ∧
        ‖(g t).separate a b‖ ≤ C)
    (hsame : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a, HasDerivWithinAt
      (fun u => (f u).same a) ((g t).same a) (Icc 0 1) t ∧ ‖(g t).same a‖ ≤ C)
    (hbranch : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a w, HasDerivWithinAt
      (fun u => (f u).branch a w) ((g t).branch a w) (Icc 0 1) t ∧
        ‖(g t).branch a w‖ ≤ C)
    (hindep : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w, HasDerivWithinAt
      (fun u => (f u).independent w) ((g t).independent w) (Icc 0 1) t ∧
        ‖(g t).independent w‖ ≤ C) :
    RankedSourceIntegrable D T (g x) ∧
      HasDerivWithinAt (fun t => rankedSourceEvaluation D T (f t))
        (rankedSourceEvaluation D T (g x)) (Icc 0 1) x := by
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let cutoff : AddressChoice v × ℝ → Prop :=
    fun z => (choiceAddress D T z.1).2 < freeQuantile D z.2
  let branch (F : RankedSourceTests v k) (z : AddressChoice v × ℝ) :=
    if cutoff z then F.branch z.1 z.2 else 0
  let same (F : RankedSourceTests v k) (a : AddressChoice v) :=
    cdf D (choiceAddress D T a).2 * F.same a
  have hp : HasDerivWithinAt (fun t => ∑ i : Fin k, ∑ j : Fin k,
      if i = j then 0 else (f t).oldPair i j)
      (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else (g x).oldPair i j) (Icc 0 1) x := by
    apply HasDerivWithinAt.fun_sum
    intro i _
    apply HasDerivWithinAt.fun_sum
    intro j _
    by_cases hij : i = j
    · simpa only [ite_eq_left hij] using hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)
    · simpa only [ite_eq_right hij] using hpair i j
  have h₁ (i : Fin k) := sourceIntegral_hasDerivWithinAt ω hx (integrable_const C)
    (fun t ht => (hf t ht).1 i) (fun t ht a => (hfresh t ht i a).1)
    (fun t ht a => (hfresh t ht i a).2)
  have h₂ := sourceIntegral_hasDerivWithinAt (ω.prod ω) hx (integrable_const C)
    (fun t ht => (hf t ht).2.1) (fun t ht z => (hsep t ht z.1 z.2).1)
    (fun t ht z => (hsep t ht z.1 z.2).2)
  have h₃ : Integrable (same (g x)) ω ∧ HasDerivWithinAt (fun t => ∫ a, same (f t) a ∂ω)
      (∫ a, same (g x) a ∂ω) (Icc 0 1) x := by
    refine sourceIntegral_hasDerivWithinAt ω (f := fun t => same (f t))
      (g := fun t => same (g t)) hx (integrable_const C)
      (fun t ht => (hf t ht).2.2.1) ?_ ?_
    · intro t ht a
      exact (hsame t ht a).1.const_mul _
    · intro t ht a
      simp only [same, norm_mul, cdf, Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (Paper.parisiCDF_le_one _ _)).trans (hsame t ht a).2
  have h₄ : Integrable (branch (g x)) (ω.prod ν) ∧
      HasDerivWithinAt (fun t => ∫ z, branch (f t) z ∂(ω.prod ν))
        (∫ z, branch (g x) z ∂(ω.prod ν)) (Icc 0 1) x := by
    refine sourceIntegral_hasDerivWithinAt (ω.prod ν) (f := fun t => branch (f t))
      (g := fun t => branch (g t)) hx (integrable_const C)
      (fun t ht => (hf t ht).2.2.2.1) ?_ ?_
    · intro t ht z
      by_cases h : cutoff z
      · simpa only [branch, ite_eq_left h] using (hbranch t ht z.1 z.2).1
      · simpa only [branch, ite_eq_right h] using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (0 : ℝ)
    · intro t ht z
      by_cases h : cutoff z
      · simpa only [branch, ite_eq_left h] using (hbranch t ht z.1 z.2).2
      · simpa only [branch, ite_eq_right h, norm_zero] using hC
  have h₅ := sourceIntegral_hasDerivWithinAt ν hx (integrable_const C)
    (fun t ht => (hf t ht).2.2.2.2)
    (fun t ht w => (hindep t ht w).1) (fun t ht w => (hindep t ht w).2)
  refine ⟨⟨fun i => (h₁ i).1, h₂.1, h₃.1, h₄.1, h₅.1⟩, ?_⟩
  have hbranch_eq (F : RankedSourceTests v k) (hF : Integrable (branch F) (ω.prod ν)) :
      (∫ z, branch F z ∂(ω.prod ν)) =
        ∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F.branch a w ∂ν) ∂ω := by
    rw [integral_prod _ hF]
    congr 1
    funext a
    have hm : MeasurableSet {w | (choiceAddress D T a).2 < freeQuantile D w} :=
      measurableSet_lt measurable_const
        (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    exact integral_indicator hm
  have h₁s := (HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun (i : Fin k) _ => (h₁ i).2)).const_mul (2 : ℝ)
  have heval (F : RankedSourceTests v k) (hF : RankedSourceIntegrable D T F) :
      (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else F.oldPair i j) -
      2 * (∑ i : Fin k, ∫ a, F.oldFresh i a ∂ω) +
      (∫ a, Function.uncurry F.separate a ∂(ω.prod ω)) +
      (∫ a, same F a ∂ω) + (∫ z, branch F z ∂(ω.prod ν)) +
      D.s * (∫ w, F.independent w ∂ν) = rankedSourceEvaluation D T F := by
    rw [integral_prod _ hF.2.1, hbranch_eq _ hF.2.2.2.1]
    rfl
  have h := ((((hp.sub h₁s).add h₂.2).add h₃.2).add h₄.2).add (h₅.2.const_mul D.s)
  have hd := h.congr_deriv (heval (g x) ⟨fun i => (h₁ i).1, h₂.1, h₃.1, h₄.1, h₅.1⟩)
  exact hd.congr_of_mem (fun t ht => (heval (f t) (hf t ht)).symm) hx

private def PositiveFactors {D : Trial} (fs : List (RawTreeTest D)) : Prop :=
  ∀ X ∈ fs, 0 < X.arity

private theorem positiveFactors_append {D : Trial} {xs ys : List (RawTreeTest D)}
    (hx : PositiveFactors xs) (hy : PositiveFactors ys) : PositiveFactors (xs ++ ys) := by
  intro X hX
  rcases List.mem_append.mp hX with h | h
  · exact hx X h
  · exact hy X h

set_option maxHeartbeats 600000 in
private theorem sourceRows_nil_integrable {D : Trial} (A : SourceChoices D)
    (hA : RealizedSourceChoices D A) (X : RawTreeTest D) (hX : 0 < X.arity)
    (pre post : List (RawTreeTest D)) (ζ : SourceParameters) (color : Fin 2) :
    RankedSourceIntegrable D X.history.skeleton
      (sourceRows X (A X.arity X.history) color (fun ys => sourceJet A ζ [] (pre ++ ys ++ post))) := by
  let c := sourceJet A ζ [] pre * sourceJet A ζ [] post
  have hprod (ys : List (RawTreeTest D)) :
      sourceJet A ζ [] (pre ++ ys ++ post) = sourceJet A ζ [] ys * c := by
    simp only [sourceJet, List.map_append, List.prod_append, c]
    ring
  simp only [hprod]
  have hInt := (hA X.arity X.history hX).2 ζ color X.test
  let B := A X.arity X.history
  let ω := addressRankMeasure D X.history.skeleton
  let ν := freeRanks D.s
  let R := rankedSourceTests D B ζ color X.test
  let R' := sourceRows X B color (fun ys => sourceJet A ζ [] ys * c)
  change RankedSourceIntegrable D X.history.skeleton R'
  change RankedSourceIntegrable D X.history.skeleton R at hInt
  have hu (ys : List (RawTreeTest D)) : sourceJet A ζ [] ys =
      (ys.map (fun Y => Y.value ζ)).prod := rfl
  have hval (B' : AddressedAppend X.history) :
      sourceJet A ζ [] [X.insert B' (sourcePairTest D color (sourceDefect D))] =
        graftValue D ζ color (addressedGraft B') X.test := by
    simp only [hu, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      inserted_value]
  have hbranch (z : AddressChoice X.history.vertices × ℝ) :
      (if (choiceAddress D X.history.skeleton z.1).2 < freeQuantile D z.2 then
        R'.branch z.1 z.2 else 0) =
      (if (choiceAddress D X.history.skeleton z.1).2 < freeQuantile D z.2 then
        R.branch z.1 z.2 else 0) * c := by
    split <;> simp_all [R', R, sourceRows, rankedSourceTests]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simpa only [R, R', sourceRows, rankedSourceTests, hval] using (hInt.1 i).mul_const c
  · change Integrable (Function.uncurry R'.separate) (ω.prod ω)
    have hsep : Function.uncurry R'.separate = fun z => Function.uncurry R.separate z * c := by
      funext z
      change R'.separate z.1 z.2 = R.separate z.1 z.2 * c
      simp only [R, R', sourceRows, rankedSourceTests, hval]
    simp only [hsep]
    exact hInt.2.1.mul_const c
  · simpa only [R, R', sourceRows, rankedSourceTests, hval, ← mul_assoc] using
      hInt.2.2.1.mul_const c
  · change Integrable (fun z => if (choiceAddress D X.history.skeleton z.1).2 <
      freeQuantile D z.2 then R'.branch z.1 z.2 else 0) (ω.prod ν)
    simpa only [hbranch] using hInt.2.2.2.1.mul_const c
  · change Integrable R'.independent ν
    have hind (w : ℝ) : R'.independent w = R.independent w * c := by
      simp only [R', sourceRows, hu, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, independent_value]
      rfl
    simp only [show R'.independent = fun w => R.independent w * c from funext hind]
    exact hInt.2.2.2.2.mul_const c

private def BoundedSourceJetInsertions (D : Trial) (A : SourceChoices D) : Prop :=
  ∀ (moves : List (Fin 2)), moves.length ≤ 5 → ∀ (color : Fin 2) (X : RawTreeTest D)
    (pre post : List (RawTreeTest D)), 0 < X.arity →
    (∀ Y ∈ pre, 0 < Y.arity) → (∀ Y ∈ post, 0 < Y.arity) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : SourceParameters,
      (∀ B : AddressedAppend X.history, ‖sourceJet A η moves
        (pre ++ [X.insert B (sourcePairTest D color (sourceDefect D))] ++ post)‖ ≤ C) ∧
      (∀ H : HistoryTree 2, ‖sourceJet A η moves
        (pre ++ [X, rawIndependentTest D H (sourcePairTest D color (sourceDefect D))] ++ post)‖ ≤ C)

private def AxisDerivativeLaw {D : Trial} (A : SourceChoices D) (moves : List (Fin 2)) : Prop :=
  ∀ (ζ : SourceParameters) (color : Fin 2) (fs : List (RawTreeTest D)), PositiveFactors fs →
    ∀ x ∈ Icc (0 : ℝ) 1,
    HasDerivWithinAt (fun t => sourceJet A (sourceAxis ζ color t) moves fs)
      (sourceJet A (sourceAxis ζ color x) (moves ++ [color]) fs) (Icc 0 1) x

private def JetRankIntegrability {D : Trial} (A : SourceChoices D) (moves : List (Fin 2)) : Prop :=
  ∀ (η : SourceParameters) (first : Fin 2) (X : RawTreeTest D) (pre post : List (RawTreeTest D)),
    0 < X.arity → PositiveFactors pre → PositiveFactors post →
    RankedSourceIntegrable D X.history.skeleton (sourceRows X (A X.arity X.history) first
      (fun ys => sourceJet A η moves (pre ++ ys ++ post)))

private theorem sourceRows_jet_derivative {D : Trial} {A : SourceChoices D}
    {moves : List (Fin 2)} (hderiv : AxisDerivativeLaw A moves)
    (hInt : JetRankIntegrability A moves) (hBound : BoundedSourceJetInsertions D A)
    (hLen : moves.length + 1 ≤ 5)
    (ζ : SourceParameters) (color first : Fin 2) (X : RawTreeTest D)
    (pre post : List (RawTreeTest D)) (hX : 0 < X.arity)
    (hpre : PositiveFactors pre) (hpost : PositiveFactors post)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    let f := fun t => sourceRows X (A X.arity X.history) first
      (fun ys => sourceJet A (sourceAxis ζ color t) moves (pre ++ ys ++ post))
    let g := fun t => sourceRows X (A X.arity X.history) first
      (fun ys => sourceJet A (sourceAxis ζ color t) (moves ++ [color]) (pre ++ ys ++ post))
    RankedSourceIntegrable D X.history.skeleton (g x) ∧
      HasDerivWithinAt (fun t => rankedSourceEvaluation D X.history.skeleton (f t))
        (rankedSourceEvaluation D X.history.skeleton (g x)) (Icc 0 1) x := by
  let F := sourcePairTest D first (sourceDefect D)
  obtain ⟨C, hC, hb⟩ := hBound (moves ++ [color]) (by simpa using hLen)
    first X pre post hX hpre hpost
  have hderiv' (ys : List (RawTreeTest D)) (hys : PositiveFactors ys) (t : ℝ)
      (ht : t ∈ Icc (0 : ℝ) 1) :=
    hderiv ζ color (pre ++ ys ++ post)
      (positiveFactors_append (positiveFactors_append hpre hys) hpost) t ht
  have hins (B : AddressedAppend X.history) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hderiv' [X.insert B F] (by
      intro Y hy
      rw [List.mem_singleton.mp hy]
      exact Nat.zero_lt_of_lt B.first.isLt) t ht
  have hind (H : HistoryTree 2) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hderiv' [X, rawIndependentTest D H F] (by
      intro Y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hX
      · exact (by decide : 0 < (2 : ℕ))) t ht
  let B := A X.arity X.history
  let f t := sourceRows X B first
    (fun ys => sourceJet A (sourceAxis ζ color t) moves (pre ++ ys ++ post))
  let g t := sourceRows X B first
    (fun ys => sourceJet A (sourceAxis ζ color t) (moves ++ [color]) (pre ++ ys ++ post))
  change RankedSourceIntegrable D X.history.skeleton (g x) ∧
      HasDerivWithinAt (fun t => rankedSourceEvaluation D X.history.skeleton (f t))
        (rankedSourceEvaluation D X.history.skeleton (g x)) (Icc 0 1) x
  refine rankedSourceEvaluation_hasDerivWithinAt D X.history.skeleton f g hx hC
    (fun t _ => hInt (sourceAxis ζ color t) first X pre post hX hpre hpost) ?_
    (fun t ht i a => ⟨hins (B.oldFresh i a) t ht, (hb _).1 (B.oldFresh i a)⟩)
    (fun t ht a b => ⟨hins (B.separate a b) t ht, (hb _).1 (B.separate a b)⟩)
    (fun t ht a => ⟨hins (B.same a) t ht, (hb _).1 (B.same a)⟩)
    (fun t ht a w => ⟨hins (B.branch a w) t ht, (hb _).1 (B.branch a w)⟩)
    (fun t ht w => ⟨hind (B.independent w) t ht, (hb _).2 (B.independent w)⟩)
  intro i j
  by_cases hij : i ≠ j
  · simpa only [f, g, sourceRows, dite_eq_left hij] using hins (B.oldPair i j hij) x hx
  · simpa only [f, g, sourceRows, dite_eq_right hij] using
      hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)

private theorem axisDerivativeLaw_cons {D : Trial} {A : SourceChoices D}
    {moves : List (Fin 2)} (hm : moves.length + 1 ≤ 5)
    (hD : AxisDerivativeLaw A moves) (hInt : JetRankIntegrability A moves)
    (hBound : BoundedSourceJetInsertions D A) (first : Fin 2) :
    AxisDerivativeLaw A (first :: moves) := by
  intro ζ color fs hfs x hx
  have h (fs pre : List (RawTreeTest D)) (hfs : PositiveFactors fs) (hpre : PositiveFactors pre) :
      HasDerivWithinAt (fun t => differentiateSourceProduct A first
        (fun ys => sourceJet A (sourceAxis ζ color t) moves (pre ++ ys)) fs)
        (differentiateSourceProduct A first
          (fun ys => sourceJet A (sourceAxis ζ color x) (moves ++ [color]) (pre ++ ys)) fs)
        (Icc 0 1) x := by
    induction fs generalizing pre with
    | nil =>
      simp only [differentiateSourceProduct]
      exact hasDerivWithinAt_const x (Icc (0 : ℝ) 1) (0 : ℝ)
    | cons X Xs ih =>
      have hX := hfs X List.mem_cons_self
      have hXs : PositiveFactors Xs := fun Y hY => hfs Y (List.mem_cons_of_mem X hY)
      have hsingle : PositiveFactors [X] := fun Y hY => by rwa [List.mem_singleton.mp hY]
      have hd := (sourceRows_jet_derivative hD hInt hBound hm ζ color first X pre Xs
        hX hpre hXs hx).2
      have htail := ih (pre ++ [X]) hXs (positiveFactors_append hpre hsingle)
      have hhead : HasDerivWithinAt
          (fun t => sourceEvaluationFor X (A X.arity X.history)
            (sourcePairTest D first (sourceDefect D))
            (fun ys => sourceJet A (sourceAxis ζ color t) moves (pre ++ ys ++ Xs)))
          (sourceEvaluationFor X (A X.arity X.history) (sourcePairTest D first (sourceDefect D))
            (fun ys => sourceJet A (sourceAxis ζ color x) (moves ++ [color]) (pre ++ ys ++ Xs)))
          (Icc 0 1) x := hd
      simpa only [differentiateSourceProduct.eq_2, List.append_assoc, List.singleton_append,
        Pi.add_def] using hhead.add htail
  simpa only [List.nil_append, List.cons_append, sourceJet.eq_2] using
    (h fs [] hfs (by simp [PositiveFactors])).const_mul (incidentVariance D / 2)

private theorem repeatedSourceJet_of_raw_and_bounds
    (hraw : SourceAxisRawDerivativeV2)
    (hBound : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      sourceTestDomain D K tag → ∀ (A : SourceChoices D), RealizedSourceChoices D A →
        BoundedSourceJetInsertions D A) :
    CompensatedSourceRepeatedSourceJetStatement := by
  apply repeatedSourceJet_of_axisDerivatives
  intro D K tag hD A hA factors hpos moves ζ color hmoves
  have hb := hBound D K tag hD A hA
  have hall (n : ℕ) (hn : n ≤ 4) :
      ∀ ms : List (Fin 2), ms.length = n → AxisDerivativeLaw A ms ∧ JetRankIntegrability A ms := by
    induction n with
    | zero =>
      intro ms hms
      obtain rfl := List.length_eq_zero_iff.mp hms
      refine ⟨?_, ?_⟩
      · intro η c fs hfs t ht
        simpa only [sourceAxis_replace, sourceAxis_coe η c t ht, List.nil_append] using
          sourceJet_product_derivative_of_raw hraw D K tag hD A hA fs hfs
            (sourceAxis η c t) c
      · intro η c X pre post hX _ _
        exact sourceRows_nil_integrable A hA X hX pre post η c
    | succ n ih =>
      intro ms hms
      have hprev := ih (by omega : n ≤ 4)
      refine ⟨?_, ?_⟩
      · cases ms with
        | nil => simp at hms
        | cons c tail =>
          have he : tail.length = n := by simpa using hms
          exact axisDerivativeLaw_cons (by omega) (hprev tail he).1 (hprev tail he).2 hb c
      · have hne : ms ≠ [] := fun h => by simp [h] at hms
        let tail := ms.dropLast
        let c := ms.getLast hne
        have heq : tail ++ [c] = ms := List.dropLast_append_getLast hne
        rw [← heq]
        intro η first X pre post hX hpre hpost
        have hl := congrArg List.length heq
        have he : tail.length = n := by simp only [List.length_append, List.length_cons,
          List.length_nil, Nat.zero_add] at hl; omega
        have hd := sourceRows_jet_derivative (hprev tail he).1 (hprev tail he).2 hb
          (by omega) η c first X pre post hX hpre hpost (x := (η c : ℝ)) (η c).property
        simpa only [sourceAxis_value_at] using hd.1
  have hd := (hall moves.length hmoves moves rfl).1 ζ color factors hpos _ (ζ color).property
  simpa only [sourceAxis_value_at] using hd

private theorem boundedSourceJetInsertions_of_normalization {D : Trial} (A : SourceChoices D)
    (hprob : ∀ (η : SourceParameters) (k : ℕ) (H : HistoryTree k),
      IsProbabilityMeasure (rawLaw (twoProbeRow D η) H.original.level H.original.tree)) :
    BoundedSourceJetInsertions D A := by
  intro moves _ color X pre post hX hpre hpost
  let fs := pre ++ X :: post
  let b (Y : RawTreeTest D) := ∑ σ : (Fin Y.arity → SourceSpin D), |Y.test σ|
  let B := 1 + ∑ Y ∈ fs.toFinset, b Y
  let K := rawTestArity fs + 2
  have hb (Y : RawTreeTest D) : 0 ≤ b Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun Y _ => hb Y)
  have htest (Y : RawTreeTest D) (hY : Y ∈ fs) (σ : Fin Y.arity → SourceSpin D) :
      |Y.test σ| ≤ B := by
    have hσ : |Y.test σ| ≤ b Y := Finset.single_le_sum (fun τ _ => abs_nonneg (Y.test τ))
      (Finset.mem_univ σ)
    have hY' := Finset.single_le_sum (fun Z _ => hb Z) (List.mem_toFinset.mpr hY)
    exact hσ.trans (hY'.trans (le_add_of_nonneg_left zero_le_one))
  have hpre' (Y : RawTreeTest D) (hY : Y ∈ pre) :
      0 < Y.arity ∧ ∀ σ, |Y.test σ| ≤ 2*B :=
    ⟨hpre Y hY, fun σ => (htest Y (List.mem_append_left _ hY) σ).trans (by linarith)⟩
  have hpost' (Y : RawTreeTest D) (hY : Y ∈ post) :
      0 < Y.arity ∧ ∀ σ, |Y.test σ| ≤ 2*B :=
    ⟨hpost Y hY, fun σ => (htest Y (List.mem_append_right _ (List.mem_cons_of_mem _ hY)) σ).trans
      (by linarith)⟩
  have htestX := htest X (List.mem_append_right _ List.mem_cons_self)
  let F := sourcePairTest D color (sourceDefect D)
  let M := sourceJetEnvelope D moves.length K (2*B)
  have hnil : rawTestArity ([] : List (RawTreeTest D)) = 0 := rfl
  refine ⟨M, sourceJetEnvelope_nonneg _ _ _ (by linarith), fun η => ⟨?_, ?_⟩⟩
  · intro C
    rw [Real.norm_eq_abs]
    apply abs_sourceJet_le A η moves _ K (2*B) (by linarith) ?_ ?_ (hprob η)
    · have hC := (addressedAppend_arity_bounds C).2
      simp only [K, fs, rawTestArity_append, rawTestArity_cons, hnil, Nat.add_zero]
      change rawTestArity pre + C.arity + rawTestArity post ≤
        rawTestArity pre + (X.arity + rawTestArity post) + 2
      omega
    · intro Y hY
      simp only [List.mem_append, List.mem_singleton] at hY
      rcases hY with (h | rfl) | h
      · exact hpre' Y h
      · refine ⟨hX.trans_le (addressedAppend_arity_bounds C).1, fun σ => ?_⟩
        change |X.test (σ ∘ C.keep.spin) * F _ (σ C.first) (σ C.second)| ≤ 2*B
        rw [abs_mul, mul_comm (2 : ℝ)]
        exact mul_le_mul (htestX _) (abs_sourcePairTest_le D color _ _ _) (abs_nonneg _)
          (zero_le_one.trans hB)
      · exact hpost' Y h
  · intro H
    rw [Real.norm_eq_abs]
    apply abs_sourceJet_le A η moves _ K (2*B) (by linarith) ?_ ?_ (hprob η)
    · simp only [K, fs, rawTestArity_append, rawTestArity_cons, hnil, Nat.add_zero]
      change rawTestArity pre + (X.arity + 2) + rawTestArity post ≤
        rawTestArity pre + (X.arity + rawTestArity post) + 2
      omega
    · intro Y hY
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hY
      rcases hY with (h | rfl | rfl) | h
      · exact hpre' Y h
      · exact ⟨hX, fun σ => (htestX σ).trans (by linarith)⟩
      · refine ⟨by change 0 < (2 : ℕ); decide, fun σ => ?_⟩
        exact (abs_sourcePairTest_le D color _ _ _).trans (by linarith)
      · exact hpost' Y h

public theorem repeatedSourceJetV2_of_rawDerivative (raw : SourceAxisRawDerivativeV2)
    (normalize : RawNormalizationStatement) : CompensatedSourceRepeatedSourceJetStatement := by
  apply repeatedSourceJet_of_raw_and_bounds raw
  intro D K tag domain A _
  apply boundedSourceJetInsertions_of_normalization A
  intro ζ k H
  exact (normalize D K tag domain.2.1 domain.2.2 ζ).2 H.original.depth H.original.level
    H.original.tree H.original.schedule.2.1 H.original.schedule.1 H.original.schedule.2.2

public theorem rawDerivativeV2_of_repeatedSourceJet (jet : CompensatedSourceRepeatedSourceJetStatement) :
    SourceAxisRawDerivativeV2 := by
  intro D K tag domain A realized k H hk ζ color P
  let X : RawTreeTest D := ⟨k, H, P⟩
  have hX : ∀ Y ∈ [X], 0 < Y.arity := by simpa [X] using hk
  have derivative := (jet D K tag domain A realized [X] hX [] ζ color (by decide)).2.2
  simpa only [sourceJet.eq_1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, List.nil_append, sourceAxis_value_at, sourceJet_singleton_one, X, RawTreeTest.value]
    using derivative

end SKUpper.Marked
