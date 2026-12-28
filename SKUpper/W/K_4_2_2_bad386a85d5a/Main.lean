module
public import SKUpper.Statements.I.HardTrialConstructionParts
public import SKUpper.Statements.I.RankSlopeDensity
public import SKUpper.Statements.I.HardTrialGeometryParts

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SKUpper.W.K_4_2_2_bad386a85d5a
open SKUpper

def quantileBlockBounds (D : Trial) (i : ℕ) : ℝ × ℝ :=
  let m := (freeRanks D.s).restrict (blockInterior D.N D.s i)
  let q := fun w : ℝ => (freeQuantile D w : ℝ)
  (essInf q m, essSup q m)

def quantileBlockRaw (D : Trial) (i : ℕ) : Set Level :=
  {q | (quantileBlockBounds D i).1 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (quantileBlockBounds D i).2}

def quantileBlockBand (D : Trial) (i : ℕ) : Set Level :=
  {q | (freeRanks D.s).restrict (blockInterior D.N D.s i) ≠ 0 ∧ q ∈ quantileBlockRaw D i}

def incHardBlock (D : Trial) (μ : Profile D.s) (i : ℕ) : Set ℝ :=
  {w | increasingBlock (atProfile D μ) i ∧ w ∈ blockInterior D.N D.s i}

theorem quantileBlockBounds_order
    (D : Trial) {i j : ℕ} (hij : i < j)
    (hmi : (freeRanks D.s).restrict (blockInterior D.N D.s i) ≠ 0)
    (hmj : (freeRanks D.s).restrict (blockInterior D.N D.s j) ≠ 0) :
    (quantileBlockBounds D i).2 ≤ (quantileBlockBounds D j).1 := by
  let mi := (freeRanks D.s).restrict (blockInterior D.N D.s i)
  let mj := (freeRanks D.s).restrict (blockInterior D.N D.s j)
  let q := fun w : ℝ => (freeQuantile D w : ℝ)
  have hT : 0 < endpointWidth D.N := by
    unfold endpointWidth
    have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
    positivity
  have hqmono : Monotone q := by
    intro u v huv
    change QuantitativeFollowup.parisiQuantile D.profile.val (D.s + u) ≤
      QuantitativeFollowup.parisiQuantile D.profile.val (D.s + v)
    exact QuantitativeFollowup.parisiQuantile_monotone D.profile.val
      (add_le_add_right huv D.s)
  have hxy : ∀ x ∈ blockInterior D.N D.s i, ∀ y ∈ blockInterior D.N D.s j, x < y := by
    intro x hx y hy
    have hnext : blockLeft D.N (i + 1) ≤ blockLeft D.N j := by
      unfold blockLeft
      have hnat : i + 1 ≤ j := Nat.succ_le_iff.mpr hij
      have hcast : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hnat
      exact mul_le_mul_of_nonneg_right hcast hT.le
    exact lt_trans hx.2 (lt_of_le_of_lt (le_trans (min_le_right _ _) hnext) hy.1)
  have hqlo₁ : Filter.IsBoundedUnder (· ≥ ·) (ae mi) q :=
    Filter.isBoundedUnder_of ⟨0, fun x => by
      dsimp [q]
      simpa only [ge_iff_le] using (freeQuantile D x).property.1⟩
  have hqhi₂ : Filter.IsBoundedUnder (· ≤ ·) (ae mj) q :=
    Filter.isBoundedUnder_of ⟨1, fun x => by
      dsimp [q]
      exact (freeQuantile D x).property.2⟩
  have hmi' : mi ≠ 0 := hmi
  have hmj' : mj ≠ 0 := hmj
  letI : (ae mi).NeBot := ae_neBot.mpr hmi'
  letI : (ae mj).NeBot := ae_neBot.mpr hmj'
  have hsup : essSup q mi ≤ essInf q mj := by
    apply le_essInf_of_ae_le (essSup q mi) ?_ hqhi₂.isCoboundedUnder_ge
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    apply essSup_le_of_ae_le (q y) ?_ hqlo₁.isCoboundedUnder_le
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hqmono (hxy x hx y hy).le
  simpa [quantileBlockBounds, mi, mj, q] using hsup

theorem levelLength_singleton_coordinate (c : ℝ) :
    levelLength {q : Level | (q : ℝ) = c} = 0 := by
  have hval : MeasurableEmbedding (fun q : Level => (q : ℝ)) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [levelLength, hval.comap_apply]
  apply le_antisymm
  · calc
      volume ((fun q : Level => (q : ℝ)) '' {q : Level | (q : ℝ) = c}) ≤
          volume ({c} : Set ℝ) := by
            apply measure_mono
            rintro x ⟨q, hq, rfl⟩
            simpa using hq
      _ = 0 := by simp
  · exact bot_le

theorem quantileBlockRaw_aedisjoint
    (D : Trial) {i j : ℕ} (hij : i ≠ j)
    (hmi : (freeRanks D.s).restrict (blockInterior D.N D.s i) ≠ 0)
    (hmj : (freeRanks D.s).restrict (blockInterior D.N D.s j) ≠ 0) :
    AEDisjoint levelLength (quantileBlockRaw D i) (quantileBlockRaw D j) := by
  rcases lt_or_gt_of_ne hij with hij' | hji
  · have horder := quantileBlockBounds_order D hij' hmi hmj
    apply measure_mono_null
      (s := quantileBlockRaw D i ∩ quantileBlockRaw D j)
      (t := {q : Level | (q : ℝ) = (quantileBlockBounds D i).2}) ?_
      (levelLength_singleton_coordinate (quantileBlockBounds D i).2)
    intro q hq
    exact le_antisymm hq.1.2 (le_trans horder hq.2.1)
  · have horder := quantileBlockBounds_order D hji hmj hmi
    apply measure_mono_null
      (s := quantileBlockRaw D i ∩ quantileBlockRaw D j)
      (t := {q : Level | (q : ℝ) = (quantileBlockBounds D j).2}) ?_
      (levelLength_singleton_coordinate (quantileBlockBounds D j).2)
    intro q hq
    exact le_antisymm hq.2.2 (le_trans horder hq.1.1)

theorem quantileBlockBand_eq_empty (D : Trial) {i : ℕ}
    (h : ¬ ((freeRanks D.s).restrict (blockInterior D.N D.s i) ≠ 0)) :
    quantileBlockBand D i = ∅ := by
  ext q
  exact ⟨fun hq => absurd hq.1 h, fun hq => False.elim hq⟩

theorem measurableSet_quantileBlockRaw (D : Trial) (i : ℕ) :
    MeasurableSet (quantileBlockRaw D i) := by
  unfold quantileBlockRaw
  simp only [Set.ofPred_and]
  exact (measurableSet_le measurable_const measurable_subtype_coe).inter
    (measurableSet_le measurable_subtype_coe measurable_const)

theorem measurableSet_quantileBlockBand (D : Trial) (i : ℕ) :
    MeasurableSet (quantileBlockBand D i) := by
  by_cases hm : (freeRanks D.s).restrict (blockInterior D.N D.s i) ≠ 0
  · have hset : quantileBlockBand D i = quantileBlockRaw D i := by
      ext q
      exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩
    rw [hset]
    exact measurableSet_quantileBlockRaw D i
  · rw [quantileBlockBand_eq_empty D hm]
    exact MeasurableSet.empty

theorem quantileBlockBand_aedisjoint (D : Trial) {i j : ℕ} (hij : i ≠ j) :
    AEDisjoint levelLength (quantileBlockBand D i) (quantileBlockBand D j) := by
  by_cases hmi : (freeRanks D.s).restrict (blockInterior D.N D.s i) ≠ 0
  · by_cases hmj : (freeRanks D.s).restrict (blockInterior D.N D.s j) ≠ 0
    · have h := quantileBlockRaw_aedisjoint D hij hmi hmj
      unfold AEDisjoint at h ⊢
      refine measure_mono_null (s := quantileBlockBand D i ∩ quantileBlockBand D j)
        (t := quantileBlockRaw D i ∩ quantileBlockRaw D j) ?_ h
      intro q hq
      exact ⟨hq.1.2, hq.2.2⟩
    · rw [quantileBlockBand_eq_empty D hmj]
      unfold AEDisjoint
      rw [Set.inter_empty, measure_empty]
  · rw [quantileBlockBand_eq_empty D hmi]
    unfold AEDisjoint
    rw [Set.empty_inter, measure_empty]

theorem endpointWidth_pos_of (D : Trial) : 0 < endpointWidth D.N := by
  unfold endpointWidth
  have hN : (0 : ℝ) < D.N := Nat.cast_pos.mpr D.positiveSize
  positivity

theorem increasing_cover (D : Trial) (μ : Profile D.s) {w : ℝ}
    (hF : w ∈ increasingHardRanks (atProfile D μ)) (hI : w ∈ Ioo 0 (1 - D.s)) :
    (∃ i : ℕ, w ∈ incHardBlock D μ i) ∨
      w ∈ Set.range (fun n : ℕ => (n : ℝ) * endpointWidth D.N) := by
  have hT : 0 < endpointWidth D.N := endpointWidth_pos_of D
  have hw0 : 0 < w := hI.1
  have hw1 : w < 1 - D.s := hI.2
  have h1 : ((⌊w / endpointWidth D.N⌋₊ : ℕ) : ℝ) ≤ w / endpointWidth D.N :=
    Nat.floor_le (div_nonneg hw0.le hT.le)
  have h2 : w / endpointWidth D.N < ((⌊w / endpointWidth D.N⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hlo : ((⌊w / endpointWidth D.N⌋₊ : ℕ) : ℝ) * endpointWidth D.N ≤ w :=
    (le_div_iff₀ hT).mp h1
  have hhi : w < (((⌊w / endpointWidth D.N⌋₊ : ℕ) : ℝ) + 1) * endpointWidth D.N :=
    (div_lt_iff₀ hT).mp h2
  by_cases heq : ((⌊w / endpointWidth D.N⌋₊ : ℕ) : ℝ) * endpointWidth D.N = w
  · exact Or.inr ⟨⌊w / endpointWidth D.N⌋₊, heq⟩
  · left
    refine ⟨⌊w / endpointWidth D.N⌋₊, hF, lt_of_le_of_ne hlo heq, lt_min hw1 ?_⟩
    have hb : blockLeft D.N (⌊w / endpointWidth D.N⌋₊ + 1) =
        (((⌊w / endpointWidth D.N⌋₊ : ℕ) : ℝ) + 1) * endpointWidth D.N := by
      unfold blockLeft
      push_cast
      ring
    rw [hb]
    exact hhi

theorem rankImage_apply_eq (D : Trial) (E : Set ℝ) {A : Set Level} (hA : MeasurableSet A) :
    rankImage D E A = volume (freeQuantile D ⁻¹' A ∩ E ∩ Ioo 0 (1 - D.s)) := by
  have hQ : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  unfold rankImage freeRanks
  rw [Measure.map_apply hQ hA, Measure.restrict_apply (hQ hA),
    Measure.restrict_apply' measurableSet_Ioo]

private theorem probe_hpen
    (D : Trial) (μ : Profile D.s) (hAgainst : HardTrialAgainst D μ) :
    Penalized D (hardCenter (atProfile D μ)) :=
  hAgainst.2.2

private theorem probe_hstart (D : Trial) : 0 < hardStart D.N := by
  unfold hardStart endpointWidth
  have hN : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  positivity

private theorem probe_hk
    (D : Trial) (K : Constants D.β) (hwindow : HardWindow D K) :
    0 < centerSlopeDenom D.N D.ρ := by
  unfold centerSlopeDenom
  have hstart : 0 < hardStart D.N := probe_hstart D
  have hρ : 0 < D.ρ := lt_of_lt_of_le hstart hwindow.2.2.1
  exact div_pos hρ hstart

private theorem probe_hwO
    (D : Trial) (K : Constants D.β) (μ : Profile D.s) (hwindow : HardWindow D K) :
    HardWindow (atProfile D μ) K :=
  hwindow

private theorem probe_hgeo_slope
    (geometry : HardTrialCenterGeometryStatement)
    (D : Trial) (K : Constants D.β) (μ : Profile D.s) (i : ℕ)
    (hβ : 1 < D.β) (hwO : HardWindow (atProfile D μ) K) (hAgainst : HardTrialAgainst D μ)
    (hi : increasingBlock (atProfile D μ) i) :
    RankSlope (hardCenter (atProfile D μ))
      (blockInterior (atProfile D μ).N (atProfile D μ).s i)
      (1 / centerSlopeDenom (atProfile D μ).N (atProfile D μ).ρ) := by
  have hgeo := geometry (atProfile D μ) K hβ hwO hAgainst.2.1
  exact hgeo.2.2.2.2 i hi

private theorem probe_hslope_cast
    (D : Trial) (μ : Profile D.s) (i : ℕ)
    (hslope : RankSlope (hardCenter (atProfile D μ))
      (blockInterior (atProfile D μ).N (atProfile D μ).s i)
      (1 / centerSlopeDenom (atProfile D μ).N (atProfile D μ).ρ)) :
    RankSlope (hardCenter (atProfile D μ))
      (blockInterior D.N D.s i)
      (1 / centerSlopeDenom D.N D.ρ) :=
  hslope

private theorem quantileBlockBounds_fst (D : Trial) (i : ℕ) :
    (quantileBlockBounds D i).1 =
      essInf (fun w : ℝ => (freeQuantile D w : ℝ))
        ((freeRanks D.s).restrict (blockInterior D.N D.s i)) :=
  rfl

private theorem quantileBlockBounds_snd (D : Trial) (i : ℕ) :
    (quantileBlockBounds D i).2 =
      essSup (fun w : ℝ => (freeQuantile D w : ℝ))
        ((freeRanks D.s).restrict (blockInterior D.N D.s i)) :=
  rfl

private theorem abstract_ae_essInf_le (μ : Measure ℝ) (f : ℝ → ℝ)
    (h0 : ∀ x, (0 : ℝ) ≤ f x) :
    ∀ᵐ x ∂μ, essInf f μ ≤ f x := by
  have hq' : (fun _ : ℝ => (0 : ℝ)) ≤ᵐ[μ] f := ae_of_all _ h0
  filter_upwards [ae_essInf_le (f := f) (μ := μ) (hf := ⟨0, hq'⟩)] with x hx
  exact hx

private theorem abstract_ae_le_essSup (μ : Measure ℝ) (f : ℝ → ℝ)
    (h1 : ∀ x, f x ≤ (1 : ℝ)) :
    ∀ᵐ x ∂μ, f x ≤ essSup f μ := by
  have hq : f ≤ᵐ[μ] (fun _ : ℝ => (1 : ℝ)) := ae_of_all _ h1
  filter_upwards [ae_le_essSup (f := f) (μ := μ) (hf := ⟨1, hq⟩)] with x hx
  exact hx

private theorem probe_hrange (D : Trial) (i : ℕ) :
    ∀ᵐ w ∂((freeRanks D.s).restrict (blockInterior D.N D.s i)),
      (quantileBlockBounds D i).1 ≤ (freeQuantile D w : ℝ) ∧
        (freeQuantile D w : ℝ) ≤ (quantileBlockBounds D i).2 := by
  filter_upwards
    [abstract_ae_essInf_le ((freeRanks D.s).restrict (blockInterior D.N D.s i))
       (fun w : ℝ => (freeQuantile D w : ℝ)) (fun w => (freeQuantile D w).property.1),
     abstract_ae_le_essSup ((freeRanks D.s).restrict (blockInterior D.N D.s i))
       (fun w : ℝ => (freeQuantile D w : ℝ)) (fun w => (freeQuantile D w).property.2)] with w hlo hhi
  rw [quantileBlockBounds_fst, quantileBlockBounds_snd]
  exact ⟨hlo, hhi⟩

private theorem probe_hnull
    (D : Trial) (i : ℕ)
    (hm : (freeRanks D.s).restrict (blockInterior D.N D.s i) ≠ 0) :
    rankImage D (blockInterior D.N D.s i) (quantileBlockBand D i)ᶜ = 0 := by
  have hQ : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hJ : MeasurableSet (quantileBlockBand D i) := measurableSet_quantileBlockBand D i
  have hae : ∀ᵐ w ∂((freeRanks D.s).restrict (blockInterior D.N D.s i)),
      freeQuantile D w ∈ quantileBlockBand D i := by
    filter_upwards [probe_hrange D i] with w hw
    exact ⟨hm, hw⟩
  unfold rankImage
  rw [Measure.map_apply hQ hJ.compl]
  exact ae_iff.mp hae

private theorem probe_hmeas (D : Trial) (i : ℕ) :
    MeasurableSet (blockInterior D.N D.s i) :=
  measurableSet_Ioo

theorem positive_block_rankImage_le
    (geometry : HardTrialCenterGeometryStatement)
    (density : RankSlopeDensityStatement)
    (D : Trial) (K : Constants D.β) (μ : Profile D.s) (i : ℕ)
    (hβ : 1 < D.β) (hwindow : HardWindow D K) (hAgainst : HardTrialAgainst D μ)
    (hi : increasingBlock (atProfile D μ) i)
    (hm : (freeRanks D.s).restrict (blockInterior D.N D.s i) ≠ 0) :
    rankImage D (blockInterior D.N D.s i) ≤
      ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) •
        levelLength.restrict (quantileBlockBand D i) := by
  have hpen : Penalized D (hardCenter (atProfile D μ)) := probe_hpen D μ hAgainst
  have hκ : 0 < 1 / centerSlopeDenom D.N D.ρ := one_div_pos.mpr (probe_hk D K hwindow)
  have hwO : HardWindow (atProfile D μ) K := probe_hwO D K μ hwindow
  have hslope := probe_hslope_cast D μ i (probe_hgeo_slope geometry D K μ i hβ hwO hAgainst hi)
  have hJ : MeasurableSet (quantileBlockBand D i) := measurableSet_quantileBlockBand D i
  have hnull := probe_hnull D i hm
  have hlocal := density D (hardCenter (atProfile D μ)) (blockInterior D.N D.s i)
    (1 / centerSlopeDenom D.N D.ρ) hpen (probe_hmeas D i) hκ hslope
    (quantileBlockBand D i) hJ hnull (rankImage D (blockInterior D.N D.s i)) le_rfl
  have hcoef : 2 / (1 / centerSlopeDenom D.N D.ρ) = 2 * centerSlopeDenom D.N D.ρ := by
    rw [div_div_eq_mul_div, div_one]
  rw [hcoef] at hlocal
  exact hlocal

theorem incHardBlock_rankImage_le
    (geometry : HardTrialCenterGeometryStatement)
    (density : RankSlopeDensityStatement)
    (D : Trial) (K : Constants D.β) (μ : Profile D.s) (i : ℕ)
    (hβ : 1 < D.β) (hwindow : HardWindow D K) (hAgainst : HardTrialAgainst D μ) :
    rankImage D (incHardBlock D μ i) ≤
      ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) •
        levelLength.restrict (quantileBlockBand D i) := by
  by_cases hi : increasingBlock (atProfile D μ) i
  · by_cases hm : (freeRanks D.s).restrict (blockInterior D.N D.s i) ≠ 0
    · have hset : incHardBlock D μ i = blockInterior D.N D.s i := by
        ext w
        exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
      rw [hset]
      exact positive_block_rankImage_le geometry density D K μ i hβ hwindow hAgainst hi hm
    · have h0 : (freeRanks D.s).restrict (blockInterior D.N D.s i) = 0 := not_not.mp hm
      have hset : incHardBlock D μ i = blockInterior D.N D.s i := by
        ext w
        exact ⟨fun h => h.2, fun h => ⟨hi, h⟩⟩
      rw [hset]
      unfold rankImage
      rw [h0, Measure.map_zero]
      exact Measure.zero_le _
  · have hset : incHardBlock D μ i = ∅ := by
      ext w
      exact ⟨fun h => absurd h.1 hi, fun h => False.elim h⟩
    rw [hset]
    unfold rankImage
    rw [Measure.restrict_empty, Measure.map_zero]
    exact Measure.zero_le _

theorem increasingHardLaw_le
    (geometry : HardTrialCenterGeometryStatement)
    (density : RankSlopeDensityStatement)
    (D : Trial) (K : Constants D.β) (μ : Profile D.s)
    (hβ : 1 < D.β) (hwindow : HardWindow D K) (hAgainst : HardTrialAgainst D μ) :
    increasingHardLaw D μ ≤ ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) • levelLength := by
  unfold increasingHardLaw
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.smul_apply, smul_eq_mul, rankImage_apply_eq D _ hA]
  have hblock : ∀ i : ℕ, rankImage D (incHardBlock D μ i) A ≤
      ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) * levelLength (A ∩ quantileBlockBand D i) := by
    intro i
    have h := Measure.le_iff.mp
      (incHardBlock_rankImage_le geometry density D K μ i hβ hwindow hAgainst) A hA
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA] at h
    exact h
  have hGr : volume (Set.range (fun n : ℕ => (n : ℝ) * endpointWidth D.N)) = 0 :=
    Set.Countable.measure_zero (Set.countable_range _) volume
  have hcov : (freeQuantile D ⁻¹' A ∩ increasingHardRanks (atProfile D μ) ∩ Ioo 0 (1 - D.s)) ⊆
      ((⋃ i : ℕ, freeQuantile D ⁻¹' A ∩ incHardBlock D μ i ∩ Ioo 0 (1 - D.s)) ∪
        Set.range (fun n : ℕ => (n : ℝ) * endpointWidth D.N)) := by
    rintro w ⟨⟨hB, hF⟩, hI⟩
    rcases increasing_cover D μ hF hI with ⟨i, hi⟩ | hg
    · exact Or.inl (mem_iUnion.mpr ⟨i, ⟨⟨hB, hi⟩, hI⟩⟩)
    · exact Or.inr hg
  have hmeas : ∀ i : ℕ, NullMeasurableSet (A ∩ quantileBlockBand D i) levelLength :=
    fun i => (hA.inter (measurableSet_quantileBlockBand D i)).nullMeasurableSet
  have hdisj : Pairwise (Function.onFun (AEDisjoint levelLength)
      (fun i : ℕ => A ∩ quantileBlockBand D i)) := by
    intro i j hij
    show AEDisjoint levelLength (A ∩ quantileBlockBand D i) (A ∩ quantileBlockBand D j)
    have h := quantileBlockBand_aedisjoint D hij
    unfold AEDisjoint at h ⊢
    refine measure_mono_null (s := (A ∩ quantileBlockBand D i) ∩ (A ∩ quantileBlockBand D j))
      (t := quantileBlockBand D i ∩ quantileBlockBand D j) ?_ h
    intro q hq
    exact ⟨hq.1.2, hq.2.2⟩
  calc volume (freeQuantile D ⁻¹' A ∩ increasingHardRanks (atProfile D μ) ∩ Ioo 0 (1 - D.s))
      ≤ volume ((⋃ i : ℕ, freeQuantile D ⁻¹' A ∩ incHardBlock D μ i ∩ Ioo 0 (1 - D.s)) ∪
          Set.range (fun n : ℕ => (n : ℝ) * endpointWidth D.N)) := measure_mono hcov
    _ ≤ volume (⋃ i : ℕ, freeQuantile D ⁻¹' A ∩ incHardBlock D μ i ∩ Ioo 0 (1 - D.s)) +
          volume (Set.range (fun n : ℕ => (n : ℝ) * endpointWidth D.N)) :=
        measure_union_le _ _
    _ = volume (⋃ i : ℕ, freeQuantile D ⁻¹' A ∩ incHardBlock D μ i ∩ Ioo 0 (1 - D.s)) := by
        rw [hGr, add_zero]
    _ ≤ ∑' i : ℕ, volume (freeQuantile D ⁻¹' A ∩ incHardBlock D μ i ∩ Ioo 0 (1 - D.s)) :=
        measure_iUnion_le _
    _ = ∑' i : ℕ, rankImage D (incHardBlock D μ i) A :=
        tsum_congr fun i => (rankImage_apply_eq D (incHardBlock D μ i) hA).symm
    _ ≤ ∑' i : ℕ, ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) *
          levelLength (A ∩ quantileBlockBand D i) := ENNReal.tsum_le_tsum hblock
    _ = ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) *
          ∑' i : ℕ, levelLength (A ∩ quantileBlockBand D i) := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) *
          levelLength (⋃ i : ℕ, A ∩ quantileBlockBand D i) := by
        rw [measure_iUnion₀ hdisj hmeas]
    _ ≤ ENNReal.ofReal (2 * centerSlopeDenom D.N D.ρ) * levelLength A := by
        have hsub : levelLength (⋃ i : ℕ, A ∩ quantileBlockBand D i) ≤ levelLength A :=
          measure_mono (iUnion_subset fun i => inter_subset_left)
        gcongr

public theorem main :
    SKUpper.HardTrialCenterGeometryStatement → SKUpper.RankSlopeDensityStatement →
      SKUpper.HardIncreasingLawDominationStatement := by
  intro geometry density
  unfold SKUpper.HardIncreasingLawDominationStatement
  intro D K μ hβ hwindow hAgainst
  have h := increasingHardLaw_le geometry density D K μ hβ hwindow hAgainst
  exact ⟨h, fun η hη => le_trans hη h⟩

end SKUpper.W.K_4_2_2_bad386a85d5a
end
end
