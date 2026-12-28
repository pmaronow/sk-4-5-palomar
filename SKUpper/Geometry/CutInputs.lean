module
public import SKUpper.Geometry.Cuts

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped Classical ENNReal

namespace SKUpper.Geometry

def BandFiniteVariation (D : Trial) (K : Constants D.β) (i : ℕ) : Prop :=
  bandScale D.N D.ρ ≤ bandValue D.s i →
    ∀ p ∈ closure (scalarNearBand D i K.far),
      eVariationOn (rightCurvature D)
        {x : Level | sInf {y : ℝ | ∃ q ∈ scalarNearBand D i K.far, (q : ℝ) = y} ≤ (x : ℝ) ∧
          x ≤ p} < ⊤

theorem scalarNearBand_interval (D : Trial) (i : ℕ) (far : ℝ)
    (hvar : StrictMono (varianceMap D)) (honto : Function.Surjective (varianceMap D)) :
    IsIntervalPart (scalarNearBand D i far) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ q hq
  obtain ⟨z, rfl⟩ := honto q
  exact ⟨z, hardNear_interval D i far hvar.monotone x hx y hy
    ⟨hvar.le_iff_le.mp hq.1, hvar.le_iff_le.mp hq.2⟩, rfl⟩

theorem variationCell_interval {D : Trial} {I : Set Level} (hI : IsIntervalPart I)
    (hV : MonotoneOn (nearVariation D I) I) (b : ℝ) (j : ℕ) :
    IsIntervalPart (variationCell D I b j) := by
  intro x hx y hy q hq
  have hqI := hI x hx.1 y hy.1 hq
  exact ⟨hqI, hx.2.1.trans (hV hx.1 hqI hq.1), (hV hqI hy.1 hq.2).trans_lt hy.2.2⟩

theorem bandNearVariation_monotone (D : Trial) (K : Constants D.β) (i : ℕ)
    (hV : BandFiniteVariation D K i) (hlarge : bandScale D.N D.ρ ≤ bandValue D.s i) :
    MonotoneOn (nearVariation D (scalarNearBand D i K.far)) (scalarNearBand D i K.far) := by
  intro p _ q hq hpq
  apply ENNReal.toReal_mono (ne_of_lt (hV hlarge _ (subset_closure hq)))
  apply eVariationOn.mono
  exact fun _ hx => ⟨hx.1, hx.2.trans hpq⟩

theorem selectedHeightComponent_interval {D : Trial} {I G : Set Level}
    (hG : SelectedHeightComponent D I G) : IsIntervalPart G := by
  obtain ⟨p, _, _, _, rfl⟩ := hG
  exact (isPreconnected_iff_ordConnected.mp isPreconnected_connectedComponentIn).out

theorem curvatureSelection_borel {D : Trial} {I : Set Level} (hI : IsIntervalPart I)
    (hV : MonotoneOn (nearVariation D I) I) (H : ℝ) :
    MeasurableSet (curvatureSelection D I H) := by
  let hits : ℕ → Prop := fun j => ∃ y ∈ variationCell D I H j, 2*H < |rightCurvature D y|
  have hEq : curvatureSelection D I H = ⋃ j : ℕ, if hits j then variationCell D I H j else ∅ := by
    ext x
    constructor
    · rintro ⟨j, hx, hy⟩
      exact mem_iUnion.mpr ⟨j, by rwa [ite_eq_left (show hits j from hy)]⟩
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      split_ifs at hj with ht
      · exact ⟨j, hj, ht⟩
      · exact False.elim hj
  rw [hEq]
  apply MeasurableSet.iUnion
  intro j
  split_ifs
  · exact Set.OrdConnected.measurableSet ⟨variationCell_interval hI hV H j⟩
  · exact MeasurableSet.empty

theorem truncate_generatorEnds {s : Set Level} (hs : IsIntervalPart s) (c : Level)
    {q : Level} (hq : q ∈ generatorEnds (s ∩ Iic c)) :
    q ∈ generatorEnds s ∨ (q = c ∧ ∃ x ∈ s, ∃ y ∈ s, x < c ∧ c < y) := by
  have hN : (s ∩ Iic c).Nonempty := by
    by_contra hn
    simp [generatorEnds, hn] at hq
  obtain ⟨r, hr, hrc⟩ := id hN
  have hS : s.Nonempty := ⟨r, hr⟩
  have hInf : sInf (s ∩ Iic c) = sInf s := by
    apply le_antisymm
    · apply le_sInf
      intro x hx
      rcases le_or_gt x c with h | h
      · exact sInf_le ⟨hx, h⟩
      · exact (sInf_le (show r ∈ s ∩ Iic c from ⟨hr, hrc⟩)).trans (hrc.trans h.le)
    · exact le_sInf fun x hx => sInf_le hx.1
  by_cases hSup : sSup s ≤ c
  · have he : s ∩ Iic c = s :=
      Set.inter_eq_left.mpr (fun x hx => (le_sSup hx).trans hSup)
    exact Or.inl (he ▸ hq)
  · have hCS : c < sSup s := lt_of_not_ge hSup
    obtain ⟨y, hy, hyc⟩ := lt_sSup_iff.mp hCS
    have hcIn : c ∈ s := hs r hr y hy ⟨hrc, hyc.le⟩
    have hTop : sSup (s ∩ Iic c) = c :=
      le_antisymm (sSup_le fun _ h => h.2) (le_sSup ⟨hcIn, le_rfl⟩)
    rw [generatorEnds, ite_eq_left hN, Finset.mem_insert, Finset.mem_singleton,
      hInf, hTop] at hq
    rcases hq with rfl | rfl
    · exact Or.inl (by simp [generatorEnds, hS])
    · rcases (sInf_le hcIn).eq_or_lt with he | hlt
      · exact Or.inl (by simp [generatorEnds, hS, ← he])
      · obtain ⟨x, hx, hxc⟩ := sInf_lt_iff.mp hlt
        exact Or.inr ⟨rfl, x, hx, y, hy, hxc, hyc⟩

theorem bandAmbientEnds (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (S : BandCutSources) (hvar : StrictMono (varianceMap D)) :
    ∀ q ∈ generatorPositions (bandNearGenerators D K i middle S),
      q ∈ generatorPositions (bandNearSources D K i S) ∨ q ∈ bandExtraPositions D K i middle := by
  intro q hq
  obtain ⟨p, hp, h⟩ := mem_generatorPositions.mp hq
  change p ∈ bandNearSources D K i S ++ _ at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact Or.inl (mem_generatorPositions.mpr ⟨p, hp, h⟩)
  · split_ifs at hp with hmiddle
    · obtain rfl := List.mem_singleton.mp hp
      have hmid := hmiddle.1
      subst middle
      let N := hardNear D i K.far
      let t := 2*K.far*bandValue D.s i
      have ht0 : 0 ≤ t := by
        unfold t
        linarith [mul_pos K.positive.2.2.1 (bandValue_pos D i)]
      have hN : N ≠ ∅ := by
        intro he
        exact hmiddle.2 (by simp [bandAmbientSet, middleNear, ← show N = hardNear D i K.far from rfl, he])
      have hNmem : N ∈ bandNearSources D K i S := by simp [bandNearSources, N, hN]
      by_cases ht : 1 ≤ t
      · have he : bandAmbientSet D K i true = N := by
          ext x
          change (x ∈ N ∧ (x : ℝ) ≤ min 1 t) ↔ x ∈ N
          rw [min_eq_left ht]
          exact ⟨And.left, fun h => ⟨h, x.property.2⟩⟩
        exact Or.inl (mem_generatorPositions.mpr ⟨N, hNmem, he ▸ h⟩)
      · let c : Level := ⟨t, ht0, (lt_of_not_ge ht).le⟩
        have he : bandAmbientSet D K i true = N ∩ Iic c := by
          ext x
          change (x ∈ N ∧ (x : ℝ) ≤ min 1 t) ↔ (x ∈ N ∧ (x : ℝ) ≤ t)
          rw [min_eq_right (lt_of_not_ge ht).le]
        have hc : q ∈ generatorEnds (N ∩ Iic c) := mem_generatorEnds.mpr (he ▸ h)
        rcases truncate_generatorEnds (hardNear_interval D i _ hvar.monotone) c hc with hh | ⟨rfl, hh⟩
        · exact Or.inl (mem_generatorPositions.mpr ⟨N, hNmem, mem_generatorEnds.mp hh⟩)
        · exact Or.inr (Or.inr ⟨rfl, rfl, hh⟩)
    · simp at hp

private theorem preimage_interval {f : Level → Level} (hf : Monotone f)
    {I : Set Level} (hI : IsIntervalPart I) : IsIntervalPart (f ⁻¹' I) :=
  fun x hx y hy _ hz => hI (f x) hx (f y) hy ⟨hf hz.1, hf hz.2⟩

theorem bandNearSources_interval (D : Trial) (K : Constants D.β) (i : ℕ)
    (hf : BandSourceFinite D K i) (hvar : StrictMono (varianceMap D))
    (honto : Function.Surjective (varianceMap D)) (hV : BandFiniteVariation D K i) :
    ∀ g ∈ bandNearSources D K i (bandCutSources D K i hf), IsIntervalPart g := by
  let S := bandCutSources D K i hf
  let I := scalarNearBand D i K.far
  have hI : IsIntervalPart I := scalarNearBand_interval D i K.far hvar honto
  have hix := bandCutSources_exact D K i hf
  intro g hg
  change g ∈ _ ++ _ ++ _ ++ _ at hg
  rcases List.mem_append.mp hg with hg | hg
  · rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · split_ifs at hg
        · simp at hg
        · obtain rfl := List.mem_singleton.mp hg
          exact hardNear_interval D i K.far hvar.monotone
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
        have hlarge := ((hix.2.2.2.2.2.1 j).mp hj).1
        exact preimage_interval hvar.monotone
          (variationCell_interval hI (bandNearVariation_monotone D K i hV hlarge) _ _)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      have hlarge := ((hix.2.2.2.2.2.2.1 j).mp hj).1
      exact preimage_interval hvar.monotone
        (variationCell_interval hI (bandNearVariation_monotone D K i hV hlarge) _ _)
  · obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hg
    exact preimage_interval hvar.monotone
      (selectedHeightComponent_interval ((hix.2.2.2.2.2.2.2 G).mp hG).2)

theorem physicalInterior_borel : MeasurableSet physicalInterior := by
  change MeasurableSet ((fun q : Level => (q : ℝ)) ⁻¹' Ioo (0 : ℝ) 1)
  exact measurable_subtype_coe measurableSet_Ioo

theorem farShell_eq_geometric_inter (D : Trial) (i m : ℕ) (far : ℝ) :
    farShell D i m far = farMeshShell D i m far ∩ physicalInterior := by
  ext q
  constructor
  · intro h
    exact ⟨Or.inl h, h.2.2.1, h.2.2.2.1⟩
  · rintro ⟨h | h, hi⟩
    · exact h
    · exact (ne_of_lt hi.2 h.2.1).elim

theorem listedParts_borel {l : List (Set Level)} (hl : ∀ s ∈ l, MeasurableSet s) :
    MeasurableSet (listedParts l) := by
  simpa only [listedParts, Finset.mem_coe, List.mem_toFinset] using
    (MeasurableSet.biUnion (s := (↑l.toFinset : Set (Set Level))) l.toFinset.finite_toSet.countable
      (fun p hp => hl p (List.mem_toFinset.mp hp)))

theorem bandCutRegularity_of_inputs (D : Trial) (K : Constants D.β) (i : ℕ)
    (middle : Bool) (hf : BandSourceFinite D K i) (hvar : StrictMono (varianceMap D))
    (honto : Function.Surjective (varianceMap D)) (hV : BandFiniteVariation D K i) :
    BandCutRegularity D K i middle (bandCutSources D K i hf) := by
  have htop : varianceMap D ⊤ = ⊤ := by
    obtain ⟨q, hq⟩ := honto ⊤
    apply top_unique
    have hh : varianceMap D q ≤ varianceMap D ⊤ := hvar.monotone le_top
    rwa [hq] at hh
  refine ⟨bandAmbientSet_interval D K i middle hvar.monotone, cdfBand_interval D i,
    bandNearSources_interval D K i hf hvar honto hV, bandFarGenerators_ordered D K i hf hvar htop,
    bandAmbientEnds D K i middle _ hvar, ?_, hV⟩
  let I := scalarNearBand D i K.far
  let S := bandCutSources D K i hf
  have hI : IsIntervalPart I := scalarNearBand_interval D i K.far hvar honto
  have hA := bandAmbientSet_interval D K i middle hvar.monotone
  have hNear := hardNear_interval D i K.far hvar.monotone
  intro p hp
  change p ∈ _ ++ _ ++ _ at hp
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
      rw [farShell_eq_geometric_inter]
      exact (Set.OrdConnected.measurableSet ⟨farMeshShell_interval D i m K.far hvar htop⟩).inter
        physicalInterior_borel
    · split_ifs at hp with h
      · obtain rfl := List.mem_singleton.mp hp
        exact Set.OrdConnected.measurableSet ⟨hNear⟩
      · have hbar := bandNearVariation_monotone D K i hV (le_of_not_gt h)
        have hc := curvatureSelection_borel hI hbar (bottomWidth D.N D.ρ)
        have hh : MeasurableSet (listedParts S.heightComponents) := by
          apply listedParts_borel
          intro G hG
          have hSel := ((bandCutSources_exact D K i hf).2.2.2.2.2.2.2 G).mp hG
          exact Set.OrdConnected.measurableSet ⟨selectedHeightComponent_interval hSel.2⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl
        · exact hvar.monotone.measurable hc
        · exact hvar.monotone.measurable
            (hh.inter ((Set.OrdConnected.measurableSet ⟨hI⟩).diff hc))
  · split_ifs at hp
    · obtain rfl := List.mem_singleton.mp hp
      exact (Set.OrdConnected.measurableSet ⟨hNear⟩).diff (Set.OrdConnected.measurableSet ⟨hA⟩)
    · simp at hp

private theorem nearVar_le_total (D : Trial) (K : Constants D.β) (i : ℕ)
    (hV : BandFiniteVariation D K i) (hlarge : bandScale D.N D.ρ ≤ bandValue D.s i)
    {p : Level} (hp : p ∈ scalarNearBand D i K.far) :
    nearVariation D (scalarNearBand D i K.far) p ≤
      nearVariation D (scalarNearBand D i K.far) (sSup (scalarNearBand D i K.far)) := by
  have hne : (scalarNearBand D i K.far).Nonempty := ⟨p, hp⟩
  have htop := hV hlarge _ (sSup_mem_closure hne)
  apply ENNReal.toReal_mono (ne_of_lt htop)
  apply eVariationOn.mono
  exact fun _ hx => ⟨hx.1, hx.2.trans (le_sSup hp)⟩

private theorem variationIndex_bound (D : Trial) (K : Constants D.β) (i : ℕ) {b : ℝ}
    (hV : BandFiniteVariation D K i) (hlarge : bandScale D.N D.ρ ≤ bandValue D.s i)
    (hb : 0 < b) {j : ℕ} (hj : (variationCell D (scalarNearBand D i K.far) b j).Nonempty) :
    (j : ℝ) ≤ nearVariation D (scalarNearBand D i K.far) (sSup (scalarNearBand D i K.far)) / (b/4) := by
  obtain ⟨q, hq⟩ := hj
  exact (le_div_iff₀ (by positivity)).2 (hq.2.1.trans (nearVar_le_total D K i hV hlarge hq.1))

theorem cutBaseIndices_finite (D : Trial) (K : Constants D.β) (i : ℕ)
    (hV : BandFiniteVariation D K i) (hH : 0 < bottomWidth D.N D.ρ) :
    (cutBaseIndices D K i).Finite := by
  let I := scalarNearBand D i K.far
  let F := nearVariation D I (sSup I) / (bottomWidth D.N D.ρ/4)
  apply (Set.finite_Iic (⌈F⌉₊)).subset
  intro j hj
  change j ≤ _
  have hcast : (j : ℝ) ≤ (⌈F⌉₊ : ℕ) :=
    (variationIndex_bound D K i hV hj.1 hH (Set.nonempty_iff_ne_empty.mpr hj.2)).trans
      (Nat.le_ceil F)
  exact_mod_cast hcast

theorem cutHigherIndices_finite (D : Trial) (K : Constants D.β) (i : ℕ)
    (hV : BandFiniteVariation D K i) (hH : 0 < bottomWidth D.N D.ρ)
    (hCurv : Continuous (rightCurvature D)) :
    (cutHigherIndices D K i).Finite := by
  let I := scalarNearBand D i K.far
  let H := bottomWidth D.N D.ρ
  let V := nearVariation D I (sSup I)
  obtain ⟨B, hB⟩ := (isCompact_univ.image hCurv.abs).bddAbove
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (B/H) (by norm_num : (1 : ℝ) < 2)
  have hr' : B < (2 : ℝ)^r * H := (div_lt_iff₀ hH).mp hr
  apply ((Set.finite_Iio r).prod (Set.finite_Iic (⌈V/(H/4)⌉₊))).subset
  rintro ⟨j,k⟩ hjk
  obtain ⟨hlarge, _, hc, ht⟩ := hjk
  obtain ⟨x, _, _, y, _, hy, _⟩ := Set.nonempty_iff_ne_empty.mpr ht
  have hk := Set.nonempty_iff_ne_empty.mpr hc
  have hB' : |rightCurvature D y| ≤ B := hB ⟨y, mem_univ y, rfl⟩
  have hj : j < r := by
    by_contra! hj
    have hle : (2 : ℝ)^r * H ≤ (2 : ℝ)^j * H :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hH.le
    exact (hr'.trans_le (hle.trans (hy.trans hB'))).false
  have hjpos : 0 < (2 : ℝ)^j * H := by positivity
  have hK : (k : ℝ) ≤ V / (((2 : ℝ)^j*H)/4) :=
    variationIndex_bound D K i hV hlarge hjpos hk
  have hden : H/4 ≤ ((2 : ℝ)^j*H)/4 := by
    have hpow : 1 ≤ (2 : ℝ)^j := one_le_pow₀ (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hpow hH.le]
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hq : (k : ℝ) ≤ V/(H/4) :=
    hK.trans (div_le_div_of_nonneg_left hV0 (by positivity) hden)
  exact ⟨hj, Nat.cast_le.mp (hq.trans (Nat.le_ceil _))⟩

structure BandCutAnalyticInput (D : Trial) (K : Constants D.β) (i : ℕ) : Prop where
  coordinate : StrictMono (varianceMap D)
  coordinateOnto : Function.Surjective (varianceMap D)
  bottomPositive : 0 < bottomWidth D.N D.ρ
  curvatureContinuous : Continuous (rightCurvature D)
  finiteVariation : BandFiniteVariation D K i
  finiteHeight : (cutHeightComponents D K i).Finite

theorem BandCutAnalyticInput.sources {D : Trial} {K : Constants D.β} {i : ℕ}
    (h : BandCutAnalyticInput D K i) : BandSourceFinite D K i where
  far := cutFarIndices_finite D K i
  base := cutBaseIndices_finite D K i h.finiteVariation h.bottomPositive
  higher := cutHigherIndices_finite D K i h.finiteVariation h.bottomPositive h.curvatureContinuous
  height := h.finiteHeight

def buildTrialBandCuts (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (h : BandCutAnalyticInput D K i) : CutData :=
  constructBandCuts D K i middle h.sources h.coordinate.injective
    (bandCutRegularity_of_inputs D K i middle h.sources h.coordinate h.coordinateOnto h.finiteVariation)

theorem buildTrialBandCuts_on (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (h : BandCutAnalyticInput D K i) [NullSingletonClass (freeMeasure D)] :
    BandCutsOn D K i middle (buildTrialBandCuts D K i middle h) (bandCutSources D K i h.sources) :=
  constructBandCuts_on D K i middle h.sources h.coordinate
    (bandCutRegularity_of_inputs D K i middle h.sources h.coordinate h.coordinateOnto h.finiteVariation)

theorem buildTrialBandCuts_v2 (D : Trial) (K : Constants D.β) (i : ℕ) (middle : Bool)
    (h : BandCutAnalyticInput D K i) :
    CutInputV2 D K i middle (buildTrialBandCuts D K i middle h) :=
  constructBandCuts_inputV2 D K i middle h.sources h.coordinate.injective
    (bandCutRegularity_of_inputs D K i middle h.sources h.coordinate h.coordinateOnto h.finiteVariation)

theorem cutHeightComponents_finite (D : Trial) (K : Constants D.β) (i : ℕ)
    (hvar : StrictMono (varianceMap D)) (honto : Function.Surjective (varianceMap D))
    (hρ : 0 < D.ρ) (hcont : Continuous (fun q : Level => imageMultiplier D q)) :
    (cutHeightComponents D K i).Finite := by
  let I := scalarNearBand D i K.far
  let U := I ∩ {q : Level | D.ρ/8 < imageMultiplier D q - 1}
  let selected := cutHeightComponents D K i
  let rep : selected → Level := fun G => G.property.2.choose
  have hr : ∀ G : selected, rep G ∈ I ∧ D.ρ/8 < imageMultiplier D (rep G) - 1 ∧
      D.ρ/4 ≤ imageMultiplier D (rep G) - 1 ∧ (G : Set Level) = connectedComponentIn U (rep G) :=
    fun G => G.property.2.choose_spec
  let f := fun q : Level => imageMultiplier D q
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hcont)
    (D.ρ/8) (by positivity)
  have hI : IsIntervalPart I := scalarNearBand_interval D i K.far hvar honto
  have hConnected : ∀ x y : Level, x ∈ I → y ∈ I → D.ρ/4 ≤ f x-1 → x ≤ y →
      dist x y < δ → connectedComponentIn U y = connectedComponentIn U x := by
    intro x y hx hy hlarge hxy hd
    have hsub : Icc x y ⊆ U := by
      intro z hz
      have hxz : (x : ℝ) ≤ (z : ℝ) := hz.1
      have hzy : (z : ℝ) ≤ (y : ℝ) := hz.2
      have hyDist : dist x y = (y : ℝ) - (x : ℝ) := by
        change |(x : ℝ) - (y : ℝ)| = _
        rw [abs_of_nonpos (sub_nonpos.mpr (show (x : ℝ) ≤ (y : ℝ) from hxy))]
        ring
      have hzDist : dist x z = (z : ℝ) - (x : ℝ) := by
        change |(x : ℝ) - (z : ℝ)| = _
        rw [abs_of_nonpos (sub_nonpos.mpr hxz)]
        ring
      have hzlt : dist x z < δ := by linarith
      have hpoint := hclose hzlt
      change |f x - f z| < D.ρ/8 at hpoint
      refine ⟨hI x hx y hy hz, ?_⟩
      change D.ρ/8 < f z - 1
      linarith [(le_abs_self (f x-f z)).trans_lt hpoint]
    exact (connectedComponentIn_eq
      ((isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr hxy) hsub)
        (right_mem_Icc.mpr hxy))).symm
  let idx : selected → ℕ := fun G => ⌊(rep G : ℝ) / δ⌋₊
  let map : selected → Fin (⌊1/δ⌋₊ + 1) := fun G => ⟨idx G, by
    have hh : (rep G : ℝ) / δ ≤ 1/δ :=
      div_le_div_of_nonneg_right (rep G).property.2 hδ.le
    exact Nat.lt_succ_of_le (Nat.floor_mono hh)⟩
  have hinj : Function.Injective map := by
    intro G H hGH
    have hidx : idx G = idx H := congrArg Fin.val hGH
    have hdist : dist (rep G) (rep H) < δ := by
      have hGnon : 0 ≤ (rep G : ℝ)/δ := div_nonneg (rep G).property.1 hδ.le
      have hHnon : 0 ≤ (rep H : ℝ)/δ := div_nonneg (rep H).property.1 hδ.le
      have hGl := Nat.floor_le hGnon
      have hHl := Nat.floor_le hHnon
      have hGu := Nat.lt_floor_add_one ((rep G : ℝ)/δ)
      have hHu := Nat.lt_floor_add_one ((rep H : ℝ)/δ)
      change (idx G : ℝ) ≤ (rep G : ℝ)/δ at hGl
      change (idx H : ℝ) ≤ (rep H : ℝ)/δ at hHl
      change (rep G : ℝ)/δ < (idx G : ℝ)+1 at hGu
      change (rep H : ℝ)/δ < (idx H : ℝ)+1 at hHu
      rw [← hidx] at hHl hHu
      have hg := (le_div_iff₀ hδ).mp hGl
      have hh := (le_div_iff₀ hδ).mp hHl
      have hgu := (div_lt_iff₀ hδ).mp hGu
      have hhu := (div_lt_iff₀ hδ).mp hHu
      change |(rep G : ℝ) - (rep H : ℝ)| < δ
      rw [abs_lt]
      constructor <;> nlinarith
    apply Subtype.ext
    rw [(hr G).2.2.2, (hr H).2.2.2]
    rcases le_total (rep G) (rep H) with h | h
    · exact (hConnected _ _ (hr G).1 (hr H).1 (hr G).2.2.1 h hdist).symm
    · rw [dist_comm] at hdist
      exact hConnected _ _ (hr H).1 (hr G).1 (hr H).2.2.1 h hdist
  let _ : Finite selected := Finite.of_injective map hinj
  exact Set.toFinite selected

theorem bandCutAnalyticInput_of_regularCoordinates (D : Trial) (K : Constants D.β) (i : ℕ)
    (hvar : StrictMono (varianceMap D)) (honto : Function.Surjective (varianceMap D))
    (hρ : 0 < D.ρ) (hH : 0 < bottomWidth D.N D.ρ)
    (hCurvature : Continuous (rightCurvature D)) (hV : BandFiniteVariation D K i)
    (hHeight : Continuous (fun q : Level => imageMultiplier D q)) :
    BandCutAnalyticInput D K i :=
  ⟨hvar, honto, hH, hCurvature, hV, cutHeightComponents_finite D K i hvar honto hρ hHeight⟩

theorem CutInputV2.generators_interval {D : Trial} {K : Constants D.β} {i : ℕ}
    {middle : Bool} {C : CutData} (h : CutInputV2 D K i middle C) :
    ∀ p ∈ C.nearGenerators ++ C.countedFarGenerators, IsIntervalPart p := by
  obtain ⟨hf, hw, R, rfl⟩ := h
  exact fun p hp => (constructBandCuts_generators_interval D K i middle hf hw R p hp).2

theorem CutInputV2.generatorPositions_counted {D : Trial} {K : Constants D.β} {i : ℕ}
    {middle : Bool} {C : CutData} (h : CutInputV2 D K i middle C) :
    generatorPositions (C.nearGenerators ++ C.countedFarGenerators) ⊆ C.counted := by
  obtain ⟨hf, hw, R, rfl⟩ := h
  intro q hq
  obtain ⟨p, hp, hEnds⟩ := mem_generatorPositions.mp hq
  change p ∈ bandNearGenerators D K i middle (bandCutSources D K i hf) ++
    bandFarGenerators D K i (bandCutSources D K i hf) at hp
  rcases List.mem_append.mp hp with hnear | hfar
  · rcases R.ambientEnds q (mem_generatorPositions.mpr ⟨p, hnear, hEnds⟩) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr h))
  · exact Finset.mem_union_right _ (mem_generatorPositions.mpr ⟨p, hfar, hEnds⟩)

theorem CutInputV2.domain_eq {D : Trial} {K : Constants D.β} {i : ℕ}
    {middle : Bool} {C : CutData} (h : CutInputV2 D K i middle C) :
    C.domain = cdfBand D i := by
  obtain ⟨_, _, _, rfl⟩ := h
  rfl

end SKUpper.Geometry
