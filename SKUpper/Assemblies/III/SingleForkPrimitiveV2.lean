module
public import SKUpper.Statements.III.SingleForkPrimitiveV2
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Marked.ComparisonJetMass

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Classical
namespace SKUpper

private theorem level_zero_lt_one : (0 : Level) < 1 := by
  change (0 : ℝ) < 1
  norm_num

private theorem primitive_at_varianceMap (D : Trial)
    (hmono : StrictMono (varianceMap D)) (hzero : varianceMap D 0 = 0)
    (hone : varianceMap D 1 = 1) (q : Level) (hq : q ∈ physicalInterior) :
    scalarPrimitive D (varianceMap D q) = -oneOriginalBothFreshQuadratic D q := by
  have hq' : q ∈ Ioo (0 : Level) 1 := hq
  have hlo : 0 < varianceMap D q := hzero ▸ hmono hq'.1
  have hhi : varianceMap D q < 1 := hone ▸ hmono hq'.2
  simp only [scalarPrimitive, hlo.ne', hhi.ne, ite_false, scalarPrimitiveInterior,
    Function.leftInverse_invFun hmono.injective q]

private theorem primitive_traces_and_variation (D : Trial)
    (hBV : BoundedVariationOn (scalarPrimitiveInterior D) (Ioo (0 : Level) 1)) :
    Tendsto (scalarPrimitiveInterior D) (𝓝[Ioi (0 : Level)] 0) (𝓝 (scalarPrimitive D 0)) ∧
    Tendsto (scalarPrimitiveInterior D) (𝓝[Iio (1 : Level)] 1) (𝓝 (scalarPrimitive D 1)) ∧
    eVariationOn (scalarPrimitive D) univ =
      eVariationOn (scalarPrimitiveInterior D) (Ioo (0 : Level) 1) := by
  have hnhds0 : 𝓝[Ioo (0 : Level) 1] 0 = 𝓝[Ioi (0 : Level)] 0 :=
    nhdsWithin_Ioo_eq_nhdsGT level_zero_lt_one
  have hnhds1 : 𝓝[Ioo (0 : Level) 1] 1 = 𝓝[Iio (1 : Level)] 1 :=
    nhdsWithin_Ioo_eq_nhdsLT level_zero_lt_one
  have h0 : Tendsto (scalarPrimitiveInterior D) (𝓝[Ioi (0 : Level)] 0)
      (𝓝 (scalarPrimitive D 0)) := by
    rw [scalarPrimitive, ite_eq_left rfl, ← hnhds0]
    apply tendsto_nhds_limUnder
    simpa only [inter_eq_left.mpr Ioo_subset_Ioi_self] using hBV.exists_tendsto_right (0 : Level)
  have h1 : Tendsto (scalarPrimitiveInterior D) (𝓝[Iio (1 : Level)] 1)
      (𝓝 (scalarPrimitive D 1)) := by
    rw [scalarPrimitive, ite_eq_right level_zero_lt_one.ne', ite_eq_left rfl, ← hnhds1]
    apply tendsto_nhds_limUnder
    simpa only [inter_eq_left.mpr Ioo_subset_Iio_self] using hBV.exists_tendsto_left (1 : Level)
  have heq : EqOn (scalarPrimitiveInterior D) (scalarPrimitive D) (Ioo (0 : Level) 1) := by
    intro x hx
    simp only [scalarPrimitive, hx.1.ne', hx.2.ne, ite_false]
  have h0' : Tendsto (scalarPrimitive D) (𝓝[Ioi (0 : Level)] 0)
      (𝓝 (scalarPrimitive D 0)) := by
    rw [← hnhds0] at h0 ⊢
    apply h0.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx using heq hx
  have h1' : Tendsto (scalarPrimitive D) (𝓝[Iio (1 : Level)] 1)
      (𝓝 (scalarPrimitive D 1)) := by
    rw [← hnhds1] at h1 ⊢
    apply h1.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx using heq hx
  have hbot : Ici (0 : Level) = univ := eq_univ_of_forall fun x => x.property.1
  have htop : Iic (1 : Level) = univ := eq_univ_of_forall fun x => x.property.2
  have hne0 : (𝓝[Ioi (0 : Level)] 0).NeBot := by
    rw [← hnhds0]
    exact left_nhdsWithin_Ioo_neBot level_zero_lt_one
  have hne1 : (𝓝[Iio (1 : Level)] 1).NeBot := by
    rw [← hnhds1]
    exact right_nhdsWithin_Ioo_neBot level_zero_lt_one
  refine ⟨h0, h1, ?_⟩
  have hvar_top := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist
    (s := univ) (by simpa only [univ_inter] using hne1)
    (mem_univ (1 : Level)) (by simpa only [univ_inter] using h1')
  simp only [univ_inter, htop, edist_self, add_zero] at hvar_top
  rw [hvar_top]
  have hvar_bot := eVariationOn.eVariationOn_on_inter_Ici_eq_Ioi_add_edist
    (s := Iio (1 : Level)) (a := 0) (l := scalarPrimitive D 0)
    (by rwa [Iio_inter_Ioi, hnhds0])
    level_zero_lt_one (by rwa [Iio_inter_Ioi, hnhds0])
  simp only [hbot, inter_univ, Iio_inter_Ioi, edist_self, add_zero] at hvar_bot
  rw [hvar_bot, eVariationOn.congr heq]

private theorem primitive_of_interior_bound (D : Trial) (A : ℝ)
    (h : ∀ q ∈ Ioo (0 : Level) 1,
      ENNReal.ofReal |scalarPrimitiveInterior D q| +
        eVariationOn (scalarPrimitiveInterior D) (Ioo (0 : Level) 1) ≤ ENNReal.ofReal A) :
    Measurable (scalarPrimitive D) ∧
    Tendsto (scalarPrimitiveInterior D) (𝓝[Ioi (0 : Level)] 0) (𝓝 (scalarPrimitive D 0)) ∧
    Tendsto (scalarPrimitiveInterior D) (𝓝[Iio (1 : Level)] 1) (𝓝 (scalarPrimitive D 1)) ∧
    ∀ w : Level, ENNReal.ofReal |scalarPrimitive D w| +
      eVariationOn (scalarPrimitive D) univ ≤ ENNReal.ofReal A := by
  obtain ⟨u, hu⟩ := nonempty_Ioo.2 level_zero_lt_one
  have hBV : BoundedVariationOn (scalarPrimitiveInterior D) (Ioo (0 : Level) 1) :=
    ((le_add_left le_rfl).trans_lt ((h u hu).trans_lt ENNReal.ofReal_lt_top)).ne
  obtain ⟨h0, h1, hvar⟩ := primitive_traces_and_variation D hBV
  have hmeas : Measurable (scalarPrimitive D) := by
    have hb : BoundedVariationOn (scalarPrimitive D) univ := hvar.trans_ne hBV
    obtain ⟨f, g, hf, hg, heq⟩ :=
      hb.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    rw [heq]
    exact (monotoneOn_univ.mp hf).measurable.sub (monotoneOn_univ.mp hg).measurable
  refine ⟨hmeas, h0, h1, ?_⟩
  intro w
  rw [hvar]
  have h0s : 𝓝[Ioo (0 : Level) 1] 0 = 𝓝[Ioi (0 : Level)] 0 :=
    nhdsWithin_Ioo_eq_nhdsGT level_zero_lt_one
  have h1s : 𝓝[Ioo (0 : Level) 1] 1 = 𝓝[Iio (1 : Level)] 1 :=
    nhdsWithin_Ioo_eq_nhdsLT level_zero_lt_one
  have bound_at_limit {a : Level} {v : ℝ} [NeBot (𝓝[Ioo (0 : Level) 1] a)]
      (hv : Tendsto (scalarPrimitiveInterior D) (𝓝[Ioo (0 : Level) 1] a) (𝓝 v)) :
      ENNReal.ofReal |v| + eVariationOn (scalarPrimitiveInterior D) (Ioo (0 : Level) 1) ≤
        ENNReal.ofReal A := by
    apply le_of_tendsto ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hv.abs).add_const _)
    filter_upwards [self_mem_nhdsWithin] with q hq using h q hq
  rcases eq_or_ne w 0 with rfl | hw0
  · let := left_nhdsWithin_Ioo_neBot level_zero_lt_one
    exact bound_at_limit (h0s ▸ h0)
  rcases eq_or_ne w 1 with rfl | hw1
  · let := right_nhdsWithin_Ioo_neBot level_zero_lt_one
    exact bound_at_limit (h1s ▸ h1)
  have hw : w ∈ Ioo (0 : Level) 1 :=
    ⟨lt_of_le_of_ne w.property.1 hw0.symm, lt_of_le_of_ne w.property.2 hw1⟩
  simpa only [scalarPrimitive, hw0, hw1, ite_false] using h w hw

theorem singleForkStationaritySingleSourcePrimitive_of_interior_bound
    (hclock : VarianceMapTransportStatement)
    (hbound : ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧ ∃ N₀ : ℕ,
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
        β = D.β → N₀ ≤ D.N → tag ≠ .ordinary → SectionFive D K tag →
        let f := fun q => -oneOriginalBothFreshQuadratic D q
        ∀ q ∈ physicalInterior,
          ENNReal.ofReal |f q| + eVariationOn f physicalInterior ≤
            ENNReal.ofReal (C * logSize D.N ^ k * paddedDefect D)) :
    SingleForkStationaritySingleSourcePrimitiveStatement := by
  intro β hβ
  obtain ⟨C, k, hC, hk, N₀, hb⟩ := hbound β hβ
  refine ⟨C, k, hC, hk, N₀, ?_⟩
  intro D K tag htemp hsize htag htrial
  have hgeom : VarianceClockGeometry D := by
    have ht := hclock D K tag htrial
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact ht.1
    | middle => exact ht.1
  obtain ⟨_, _, _, ⟨e, he⟩, hmono, hzero, hone, _⟩ := hgeom
  have hsurj : Function.Surjective (varianceMap D) := by
    intro q
    exact ⟨e.symm q, (he _).symm.trans (e.apply_symm_apply q)⟩
  have hinv := Function.rightInverse_invFun hsurj
  have hmonoInv : Monotone (Function.invFun (varianceMap D)) :=
    fun x y hxy => hmono.le_iff_le.mp (by rwa [hinv x, hinv y])
  have hinterior : MapsTo (Function.invFun (varianceMap D)) (Ioo (0 : Level) 1)
      physicalInterior := by
    intro w hw
    change (0 : Level) < Function.invFun (varianceMap D) w ∧
      Function.invFun (varianceMap D) w < 1
    exact ⟨hmono.lt_iff_lt.mp (by simpa only [hzero, hinv w] using hw.1),
      hmono.lt_iff_lt.mp (by simpa only [hone, hinv w] using hw.2)⟩
  have hvar := eVariationOn.comp_le_of_monotoneOn (fun q => -oneOriginalBothFreshQuadratic D q)
    (Function.invFun (varianceMap D)) (hmonoInv.monotoneOn _) hinterior
  obtain ⟨hm, h0, h1, hv⟩ := primitive_of_interior_bound D
    (C * logSize D.N ^ k * paddedDefect D) (fun w hw =>
      (add_le_add_right hvar _).trans
        (hb D K tag htemp hsize htag htrial _ (hinterior hw)))
  exact ⟨hm, primitive_at_varianceMap D hmono hzero hone, h0, h1, hv⟩

private theorem iterated_integral_add_of_ae
    {α γ : Type} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f g h : α → γ → ℝ} (hg : Integrable (Function.uncurry g) (μ.prod ν))
    (hh : Integrable (Function.uncurry h) (μ.prod ν))
    (hf : ∀ᵐ z ∂(μ.prod ν), f z.1 z.2 = g z.1 z.2 + h z.1 z.2) :
    (∫ a, ∫ b, f a b ∂ν ∂μ) = (∫ a, ∫ b, g a b ∂ν ∂μ) + ∫ a, ∫ b, h a b ∂ν ∂μ := by
  calc
    _ = ∫ a, ∫ b, (g a b + h a b) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod hf] with a ha using integral_congr_ae ha
    _ = _ := integral_integral_add hg hh

private theorem singleForkWithinIntegral_add_of_ae {D : Trial} {k : ℕ} (H : HistoryTree k)
    {f g h : WithinMove H.vertices k → ℝ}
    (hg : RankedSourceIntegrable D H.skeleton (singleForkWithinTests g))
    (hh : RankedSourceIntegrable D H.skeleton (singleForkWithinTests h))
    (hf : SingleForkWithinAE (D := D) H fun u => f u = g u + h u) :
    withinMoveIntegral (D := D) H f =
      withinMoveIntegral (D := D) H g + withinMoveIntegral (D := D) H h := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  obtain ⟨hOld, hFresh, hSeparate, hSame, hBranch⟩ := hf
  have old (i j : Fin k) :
      (singleForkWithinTests f).oldPair i j =
        (singleForkWithinTests g).oldPair i j + (singleForkWithinTests h).oldPair i j := by
    by_cases hij : i = j
    · simp [singleForkWithinTests, hij]
    · simpa [singleForkWithinTests, hij] using hOld i j hij
  have fresh (i : Fin k) :
      (∫ a, f (.oldFresh i a) ∂ω) =
        (∫ a, g (.oldFresh i a) ∂ω) + ∫ a, h (.oldFresh i a) ∂ω :=
    (integral_congr_ae (hFresh i)).trans (integral_add (hg.1 i) (hh.1 i))
  have separate := iterated_integral_add_of_ae (μ := ω) (ν := ω)
    (f := fun a b => f (.separate a b)) (g := fun a b => g (.separate a b))
    (h := fun a b => h (.separate a b)) hg.2.1 hh.2.1 hSeparate
  have same :
      (∫ a, cdf D (choiceAddress D H.skeleton a).2 * f (.same a) ∂ω) =
        (∫ a, cdf D (choiceAddress D H.skeleton a).2 * g (.same a) ∂ω) +
        ∫ a, cdf D (choiceAddress D H.skeleton a).2 * h (.same a) ∂ω := by
    refine (integral_congr_ae ?_).trans (integral_add hg.2.2.1 hh.2.2.1)
    filter_upwards [hSame] with a ha
    rw [ha, mul_add]
  let U (a : AddressChoice H.vertices) := {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  have hU (a : AddressChoice H.vertices) : MeasurableSet (U a) :=
    measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable _ _)
  have branch :
      (∫ a, ∫ w in U a, f (.branch a w) ∂ν ∂ω) =
        (∫ a, ∫ w in U a, g (.branch a w) ∂ν ∂ω) +
        ∫ a, ∫ w in U a, h (.branch a w) ∂ν ∂ω := by
    simp_rw [← integral_indicator (hU _)]
    apply iterated_integral_add_of_ae
    · exact hg.2.2.2.1
    · exact hh.2.2.2.1
    · filter_upwards [hBranch] with z hz
      by_cases hmem : z.2 ∈ U z.1
      · simpa only [Set.indicator_of_mem hmem] using hz hmem
      · simp only [Set.indicator_of_notMem hmem, add_zero]
  change rankedSourceEvaluation D H.skeleton (singleForkWithinTests f) =
    rankedSourceEvaluation D H.skeleton (singleForkWithinTests g) +
      rankedSourceEvaluation D H.skeleton (singleForkWithinTests h)
  unfold rankedSourceEvaluation
  change
    (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else (singleForkWithinTests f).oldPair i j) -
      2 * (∑ i : Fin k, ∫ a, f (.oldFresh i a) ∂ω) +
      (∫ a, ∫ b, f (.separate a b) ∂ω ∂ω) +
      (∫ a, cdf D (choiceAddress D H.skeleton a).2 * f (.same a) ∂ω) +
      (∫ a, ∫ w in U a, f (.branch a w) ∂ν ∂ω) +
      D.s * (∫ _w, (0 : ℝ) ∂ν) = _
  simp only [singleForkWithinTests, integral_zero, mul_zero, add_zero]
  simp_rw [fresh, separate, same, branch, Finset.sum_add_distrib]
  have oldSum :
      (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else if h : i ≠ j then f (.oldPair i j h) else 0) =
        (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else if h : i ≠ j then g (.oldPair i j h) else 0) +
        (∑ i : Fin k, ∑ j : Fin k, if i = j then 0 else if hij : i ≠ j then h (.oldPair i j hij) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j <;> simp only [hij, ite_true, ite_false, add_zero]
    exact old i j
  rw [oldSum]
  ring

private theorem bothFresh_part_add {D : Trial} (A : ConnectedAppends D 2)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    (let X := A.summand u v
     if isDrawn (X.history.testedOrigin X.first) && isDrawn (X.history.testedOrigin X.second) then
       scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1) else 0) =
      singleForkBothFreshPart A false u v + singleForkBothFreshPart A true u v := by
  dsimp [singleForkBothFreshPart]
  cases isDrawn ((A.summand u v).history.testedOrigin (A.summand u v).first) <;>
    cases isDrawn ((A.summand u v).history.testedOrigin (A.summand u v).second) <;>
    cases repeatedCreation ((A.summand u v).history.testedOrigin (A.summand u v).first)
      ((A.summand u v).history.testedOrigin (A.summand u v).second) <;> simp

theorem singleForkBothFresh_eq_add (sections : SingleForkBothFreshSectionsStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (hD : SectionFive D K tag) {q : Level} (hq : q ∈ physicalInterior) :
    oneOriginalBothFreshQuadratic D q =
      singleForkBothFreshComponent D false q + singleForkBothFreshComponent D true q := by
  by_cases he : Nonempty (singleForkAppendsChoice D q)
  · let A := (Classical.choice he).val
    let f (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
      let X := A.summand u v
      if isDrawn (X.history.testedOrigin X.first) && isDrawn (X.history.testedOrigin X.second) then
        scalarSourceCumulant D X 0 1 * physicalSourceMoment D X 0 1 (fun _ => 1) else 0
    obtain ⟨hinner₀, houter₀⟩ := sections D K tag htag hD q hq he false
    obtain ⟨hinner₁, houter₁⟩ := sections D K tag htag hD q hq he true
    let P (u : A.FirstChoice) :=
      withinMoveIntegral (D := D) (u.apply A.first).after (f u) =
        withinMoveIntegral (D := D) (u.apply A.first).after (singleForkBothFreshPart A false u) +
        withinMoveIntegral (D := D) (u.apply A.first).after (singleForkBothFreshPart A true u)
    have innerAdd (u : A.FirstChoice)
        (h₀ : RankedSourceIntegrable D (u.apply A.first).after.skeleton
          (singleForkWithinTests (singleForkBothFreshPart A false u)))
        (h₁ : RankedSourceIntegrable D (u.apply A.first).after.skeleton
          (singleForkWithinTests (singleForkBothFreshPart A true u))) : P u := by
      apply singleForkWithinIntegral_add_of_ae _ h₀ h₁
      refine ⟨fun _ _ _ => bothFresh_part_add A u _, fun _ => .of_forall fun _ => bothFresh_part_add A u _,
        .of_forall fun _ => bothFresh_part_add A u _, .of_forall fun _ => bothFresh_part_add A u _,
        .of_forall fun _ _ => bothFresh_part_add A u _⟩
    have outerAdd : SingleForkWithinAE (D := D) A.base P := by
      refine ⟨fun i j h => innerAdd _ (hinner₀.1 i j h) (hinner₁.1 i j h), ?_, ?_, ?_, ?_⟩
      · intro i
        filter_upwards [hinner₀.2.1 i, hinner₁.2.1 i] with a ha hb using innerAdd _ ha hb
      · filter_upwards [hinner₀.2.2.1, hinner₁.2.2.1] with z ha hb using innerAdd _ ha hb
      · filter_upwards [hinner₀.2.2.2.1, hinner₁.2.2.2.1] with a ha hb using innerAdd _ ha hb
      · filter_upwards [hinner₀.2.2.2.2, hinner₁.2.2.2.2] with z ha hb hz using
          innerAdd _ (ha hz) (hb hz)
    unfold oneOriginalBothFreshQuadratic singleForkBothFreshComponent
    simp only [dite_eq_left he]
    change sourcePrefactor D false * A.integral f = _
    unfold ConnectedAppends.integral
    rw [singleForkWithinIntegral_add_of_ae _ houter₀ houter₁ outerAdd, mul_add]
  · simp [oneOriginalBothFreshQuadratic, singleForkBothFreshComponent, he]

private theorem variation_add_le {s : Set Level} (f g : Level → ℝ) :
    eVariationOn (fun x => f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  unfold eVariationOn at ⊢
  refine iSup_le fun p => ?_
  calc
    _ ≤ ∑ i ∈ Finset.range p.1,
        (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) + edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) :=
      Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add
        (eVariationOn.sum_le (f := f) p.2.2.1 p.2.2.2)
        (eVariationOn.sum_le (f := g) p.2.2.1 p.2.2.2)

private theorem variation_sum_le {ι : Type} (s : Set Level) (A : Finset ι)
    (f : ι → Level → ℝ) :
    eVariationOn (fun q => ∑ i ∈ A, f i q) s ≤ ∑ i ∈ A, eVariationOn (f i) s := by
  induction A using Finset.induction_on with
  | empty => simp [eVariationOn]
  | @insert i A hi ih =>
    simp only [Finset.sum_insert hi]
    exact (variation_add_le (f i) _).trans (add_le_add le_rfl ih)

private theorem singleForkProjectionTerm_bound (moving : MovingForkVariationStatement)
    (R : SingleForkProjectionTerm) :
    (∀ q : Level, |R.value q| ≤ R.budget) ∧
      eVariationOn (fun q : Level => R.value q) physicalInterior ≤ ENNReal.ofReal R.budget := by
  let _ := R.measurableSpace
  let _ := R.finite
  have h := moving R.Ω R.law R.filtration R.monotone R.subfield R.left R.right
  refine ⟨fun q => h.2.1 q, ?_⟩
  have hvar := eVariationOn.comp_le_of_monotoneOn R.value (fun q : Level => (q : ℝ))
    (fun _ _ _ _ hab => hab) (fun q _ => q.property : MapsTo Subtype.val physicalInterior (Icc (0 : ℝ) 1))
  exact hvar.trans (h.2.2 0 1)

private theorem singleForkProjectionComponent_bound (moving : MovingForkVariationStatement)
    {D : Trial} {reuse : Bool} {n : ℕ} (rows : Fin n → SingleForkProjectionTerm)
    (hEq : ∀ q ∈ physicalInterior, singleForkBothFreshComponent D reuse q =
      ∑ i, (rows i).value (q : ℝ)) {B : ℝ} (hB : (∑ i, (rows i).budget) ≤ B) :
    (∀ q ∈ physicalInterior, |singleForkBothFreshComponent D reuse q| ≤ B) ∧
      eVariationOn (singleForkBothFreshComponent D reuse) physicalInterior ≤ ENNReal.ofReal B := by
  have hrow (i : Fin n) := singleForkProjectionTerm_bound moving (rows i)
  refine ⟨?_, ?_⟩
  · intro q hq
    rw [hEq q hq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => (hrow i).1 q).trans hB)
  · rw [eVariationOn.congr (fun q hq => hEq q hq)]
    refine (variation_sum_le _ Finset.univ (fun i q => (rows i).value q)).trans ?_
    refine (Finset.sum_le_sum fun i _ => (hrow i).2).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · exact ENNReal.ofReal_le_ofReal hB
    · exact fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem singleForkStationaritySingleSourcePrimitiveV2_of_deps
    (clock : VarianceMapTransportStatement) (moving : MovingForkVariationStatement)
    (sections : SingleForkBothFreshSectionsStatement)
    (distinct : SingleForkBothFreshDistinctProjectionStatement)
    (reused : SingleForkBothFreshReusedProjectionStatement) :
    SingleForkStationaritySingleSourcePrimitiveStatement := by
  apply singleForkStationaritySingleSourcePrimitive_of_interior_bound clock
  intro β hβ
  obtain ⟨C₀, k₀, hC₀, hk₀, N₀, h₀⟩ := distinct β hβ
  obtain ⟨C₁, k₁, hC₁, _, N₁, h₁⟩ := reused β hβ
  refine ⟨2 * (C₀ + C₁), max k₀ k₁, by positivity, hk₀.trans (le_max_left _ _), max N₀ N₁, ?_⟩
  intro D K tag hβD hN htag hD
  obtain ⟨n₀, rows₀, eq₀, price₀⟩ := h₀ D K tag hβD ((le_max_left _ _).trans hN) htag hD
  obtain ⟨n₁, rows₁, eq₁, price₁⟩ := h₁ D K tag hβD ((le_max_right _ _).trans hN) htag hD
  have hlog : 1 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] : (1 : ℝ) ≤ 2 + D.N)]
  have hdef : 0 ≤ paddedDefect D := add_nonneg
    (QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s
      D.β (oldTime D) (oldTimeBound D)) (sq_nonneg _)
  let B₀ := C₀ * logSize D.N ^ (max k₀ k₁) * paddedDefect D
  let B₁ := C₁ * logSize D.N ^ (max k₀ k₁) * paddedDefect D
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hprice₀ : (∑ i, (rows₀ i).budget) ≤ B₀ :=
    price₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)) hC₀.le) hdef)
  have hprice₁ : (∑ i, (rows₁ i).budget) ≤ B₁ :=
    price₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)) hC₁.le) hdef)
  obtain ⟨abs₀, var₀⟩ := singleForkProjectionComponent_bound moving rows₀ eq₀ hprice₀
  obtain ⟨abs₁, var₁⟩ := singleForkProjectionComponent_bound moving rows₁ eq₁ hprice₁
  have heq {q : Level} (hq : q ∈ physicalInterior) :=
    singleForkBothFresh_eq_add sections (K := K) htag hD hq
  have hvar : eVariationOn (fun q => -oneOriginalBothFreshQuadratic D q) physicalInterior ≤
      ENNReal.ofReal (B₀ + B₁) := by
    have hneg : eVariationOn (fun q => -oneOriginalBothFreshQuadratic D q) physicalInterior =
        eVariationOn (oneOriginalBothFreshQuadratic D) physicalInterior := by
      simp only [eVariationOn, edist_neg_neg]
    rw [hneg, eVariationOn.congr (fun _ hq => heq hq), ENNReal.ofReal_add hB₀ hB₁]
    exact (variation_add_le _ _).trans (add_le_add var₀ var₁)
  dsimp only
  intro q hq
  have hpoint : |oneOriginalBothFreshQuadratic D q| ≤ B₀ + B₁ := by
    rw [heq hq]
    exact (abs_add_le _ _).trans (add_le_add (abs₀ q hq) (abs₁ q hq))
  simp only [abs_neg]
  calc
    _ ≤ ENNReal.ofReal (B₀ + B₁) + ENNReal.ofReal (B₀ + B₁) :=
      add_le_add (ENNReal.ofReal_le_ofReal hpoint) hvar
    _ = _ := by
      rw [← ENNReal.ofReal_add (add_nonneg hB₀ hB₁) (add_nonneg hB₀ hB₁)]
      congr 1
      dsimp [B₀, B₁]
      ring

end SKUpper
