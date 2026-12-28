module

public import SKUpper.Statements.III.PortableLegacyPremises
public import SKUpper.Statements.III.ReceiveProjectionSelector

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SKUpper.K4065855ace6f

theorem list_range_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ b ∈ Finset.range n, f b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem smul_le_smul' {α : Type*} [MeasurableSpace α] {c c' : ℝ≥0∞} {μ μ' : Measure α}
    (hc : c ≤ c') (h : μ ≤ μ') : c • μ ≤ c' • μ' := by
  refine Measure.le_iff'.2 fun s => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' hc (Measure.le_iff'.1 h s)

theorem abs_sum_nonneg {I : Type*} (fs : List (I → ℝ)) (i : I) :
    0 ≤ (fs.map (fun f => |f i|)).sum := by
  apply List.sum_nonneg
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨g, _, rfl⟩ := ha
  exact abs_nonneg _

theorem occ_eq {I : Type} [MeasurableSpace I] (M : Measure I)
    (x : I → Level × Level) (hx : Measurable x) (fs : List (I → ℝ))
    (hf : ∀ f ∈ fs, Measurable f ∧ Integrable f M) :
    exteriorOccurrences x (fs.map (fun f => M.withDensityᵥ f)) =
      (M.withDensity (fun i => ENNReal.ofReal ((fs.map (fun f => |f i|)).sum))).map x := by
  induction fs with
  | nil => simp [exteriorOccurrences]
  | cons f fs ih =>
    have h1 := hf f (by simp)
    have ih := ih (fun g hg => hf g (by simp [hg]))
    simp only [exteriorOccurrences, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, SignedMeasure.totalVariation_eq_variation, Measure.variation_withDensityᵥ h1.2]
    have : (fun i => ENNReal.ofReal (|f i| + (fs.map (fun g => |g i|)).sum)) =
        (fun i => ‖f i‖ₑ) + (fun i => ENNReal.ofReal ((fs.map (fun g => |g i|)).sum)) := by
      funext i
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_sum_nonneg fs i)]
      simp [Real.enorm_eq_ofReal_abs]
    rw [this, withDensity_add_left h1.1.enorm, Measure.map_add _ _ hx]

theorem occ_le {I : Type} [MeasurableSpace I] (M : Measure I)
    (x : I → Level × Level) (hx : Measurable x) (fs : List (I → ℝ))
    (hf : ∀ f ∈ fs, Measurable f ∧ Integrable f M) (c : ℝ)
    (hc : ∀ i, (fs.map (fun f => |f i|)).sum ≤ c) :
    exteriorOccurrences x (fs.map (fun f => M.withDensityᵥ f)) ≤ ENNReal.ofReal c • M.map x := by
  rw [occ_eq M x hx fs hf, ← Measure.map_smul, ← withDensity_const]
  · exact Measure.map_mono
      (withDensity_mono (Filter.Eventually.of_forall fun i => ENNReal.ofReal_le_ofReal (hc i))) hx
  · exact hx.aemeasurable

theorem flatMap_abs_sum_le {I : Type*} (l : List ℕ) (g : ℕ → List (I → ℝ)) (x : I)
    (c : ℕ → ℝ) (h : ∀ a ∈ l, ((g a).map (fun f => |f x|)).sum ≤ c a) :
    ((l.flatMap g).map (fun f => |f x|)).sum ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem flatMap_measure_sum_le {α : Type*} [MeasurableSpace α] (l : List ℕ)
    (F : ℕ → List (Measure α)) (m : ℕ → Measure α) (h : ∀ a ∈ l, (F a).sum ≤ m a) :
    (l.flatMap F).sum ≤ (l.map m).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem masked_sum_le {I : Type*} (n : ℕ) (e : I → Option ℕ) (c : I → ℝ) (x : I) :
    (((List.range n).map (fun b i => if e i = some b then c i else 0)).map
      (fun f => |f x|)).sum ≤ |c x| := by
  rw [List.map_map, list_range_sum]
  rcases hx : e x with _ | a
  · simp [Function.comp_apply, hx]
  · simp only [Function.comp_apply, hx, Option.some.injEq]
    calc ∑ b ∈ Finset.range n, |if a = b then c x else 0|
        = ∑ b ∈ Finset.range n, if a = b then |c x| else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> simp
      _ ≤ |c x| := by
          rw [Finset.sum_ite_eq]
          split_ifs <;> simp

theorem flatMap_singleton_eq {I : Type*} (l : List ℕ) (g : ℕ → (I → ℝ)) :
    l.flatMap (fun h => [g h]) = l.map g := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sections_unprojected {I : Type} (s : ℝ) (k : I → ℝ → ℝ) (d : Option ℕ)
    (B : ChronologyChoice I) (j : ℕ) :
    selectorSections s k d .unprojected B j = (rankCells d).map (rankContrast s k d) := by
  unfold selectorSections
  simp only [reduceCtorEq, ite_false]
  exact flatMap_singleton_eq _ _

theorem sections_reverse {I : Type} (s : ℝ) (k : I → ℝ → ℝ) (d : Option ℕ)
    (B : ChronologyChoice I) (j : ℕ) :
    selectorSections s k d .reverse B j = (rankCells d).map (rankContrast s k d) := by
  unfold selectorSections
  simp only [reduceCtorEq, ite_false]
  exact flatMap_singleton_eq _ _

theorem measurable_setIntegral {I : Type} [MeasurableSpace I] (k : I → ℝ → ℝ)
    (hk : Measurable (Function.uncurry k)) (a b : ℝ) :
    Measurable (fun i => ∫ w in Ioo a b, k i w) :=
  (hk.stronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioo a b))).measurable

theorem measurable_contrast {I : Type} [MeasurableSpace I] (s : ℝ) (k : I → ℝ → ℝ)
    (hk : Measurable (Function.uncurry k)) (d : Option ℕ) (h : ℕ) :
    Measurable (rankContrast s k d h) := by
  cases d with
  | none => exact (measurable_setIntegral k hk _ _).div_const _
  | some j =>
    exact ((measurable_setIntegral k hk _ _).sub (measurable_setIntegral k hk _ _)).div_const _

theorem eVariation_le {I : Type} {k : I → ℝ → ℝ} {V : ℝ}
    (hseq : ∀ i n (t : ℕ → ℝ), Monotone t →
      (∑ h ∈ Finset.range n, |k i (t (h+1)) - k i (t h)|) ≤ V) (i : I) (s : Set ℝ) :
    eVariationOn (k i) s ≤ ENNReal.ofReal V := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨t, ht, _⟩⟩
  calc
    (∑ j ∈ Finset.range n, edist (k i (t (j + 1))) (k i (t j))) =
        ENNReal.ofReal (∑ j ∈ Finset.range n, |k i (t (j + 1)) - k i (t j)|) := by
          simp only [edist_dist, dist_eq_norm, Real.norm_eq_abs]
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj => abs_nonneg _)]
    _ ≤ ENNReal.ofReal V := ENNReal.ofReal_le_ofReal (hseq i n t ht)

theorem contrast_sum_le (hRC : SKPortable.RankContrastVariationSumStatement) {I : Type}
    [MeasurableSpace I] (s : ℝ) (hs : 0 < 1 - s) (k : I → ℝ → ℝ)
    (hk : Measurable (Function.uncurry k)) (S V : ℝ) (hS0 : 0 ≤ S) (hV0 : 0 ≤ V)
    (hS : ∀ i w, |k i w| ≤ S)
    (hseq : ∀ i n (t : ℕ → ℝ), Monotone t →
      (∑ h ∈ Finset.range n, |k i (t (h+1)) - k i (t h)|) ≤ V) (d : Option ℕ) (i : I) :
    ((rankCells d).map (fun h => |rankContrast s k d h i|)).sum ≤ S + V := by
  have hki : Measurable (k i) := hk.comp measurable_prodMk_left
  cases d with
  | none =>
    simp only [rankCells, rankContrast, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    have hfin : volume (Ioo (0:ℝ) (1 - s)) < ⊤ := measure_Ioo_lt_top
    have := norm_setIntegral_le_of_norm_le_const (f := fun w => k i w) hfin
      (fun w _ => by rw [Real.norm_eq_abs]; exact hS i w)
    rw [Real.norm_eq_abs, Measure.real, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal hs.le] at this
    nlinarith
  | some j =>
    set len : ℝ := (1 - s) / 2 ^ j with hlen_def
    have hlen : 0 < len := by positivity
    have hInt : ∀ a b : ℝ, IntegrableOn (k i) (Ioo a b) volume := by
      intro a b
      have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
        isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
      exact Integrable.of_bound hki.aestronglyMeasurable S
        (Filter.Eventually.of_forall fun w => by simpa [Real.norm_eq_abs] using hS i w)
    have hEV := eVariation_le hseq i univ
    have hBV : BoundedVariationOn (k i) univ := ne_of_lt (hEV.trans_lt ENNReal.ofReal_lt_top)
    have key := hRC (k i) univ (2 ^ j) (fun h => ((h : ℕ) : ℝ) * len)
      (fun h => ((h : ℕ) : ℝ) * len + len) hBV
      (fun h => ⟨by linarith, subset_univ _, hInt _ _⟩)
      (fun h h' hlt => by
        have : ((h : ℕ) : ℝ) + 1 ≤ ((h' : ℕ) : ℝ) := by exact_mod_cast hlt
        nlinarith)
    have hEVr : (eVariationOn (k i) univ).toReal ≤ V := ENNReal.toReal_le_of_le_ofReal hV0 hEV
    rw [Fin.sum_univ_eq_sum_range (fun h => |(SKPortable.rankCellMean (k i) ((h : ℝ) * len)
        (((h : ℝ) * len + ((h : ℝ) * len + len)) / 2) -
        SKPortable.rankCellMean (k i) (((h : ℝ) * len + ((h : ℝ) * len + len)) / 2)
          ((h : ℝ) * len + len)) / 2|) (2 ^ j)] at key
    simp only [rankCells]
    rw [list_range_sum]
    have heq : ∀ h : ℕ, |rankContrast s k (some j) h i| =
        |(SKPortable.rankCellMean (k i) ((h : ℝ) * len)
        (((h : ℝ) * len + ((h : ℝ) * len + len)) / 2) -
        SKPortable.rankCellMean (k i) (((h : ℝ) * len + ((h : ℝ) * len + len)) / 2)
          ((h : ℝ) * len + len)) / 2| := by
      intro h
      have hm : ((h : ℝ) * len + ((h : ℝ) * len + len)) / 2 = (h : ℝ) * len + len / 2 := by ring
      rw [hm]
      simp only [rankContrast, SKPortable.rankCellMean]
      rw [← hlen_def]
      congr 1
      have h1 : (h : ℝ) * len + len / 2 - (h : ℝ) * len = len / 2 := by ring
      have h2 : (h : ℝ) * len + len - ((h : ℝ) * len + len / 2) = len / 2 := by ring
      rw [h1, h2]
      field_simp
    rw [Finset.sum_congr rfl (fun h _ => heq h)]
    linarith

theorem good_of_bound {I : Type} [MeasurableSpace I] (M : Measure I) [IsFiniteMeasure M]
    (fs : List (I → ℝ)) (c : ℝ) (hm : ∀ f ∈ fs, Measurable f)
    (hb : ∀ i, (fs.map (fun f => |f i|)).sum ≤ c) :
    ∀ f ∈ fs, Measurable f ∧ Integrable f M := by
  intro f hf
  refine ⟨hm f hf, Integrable.of_bound (hm f hf).aestronglyMeasurable c
    (Filter.Eventually.of_forall fun i => ?_)⟩
  rw [Real.norm_eq_abs]
  refine le_trans ?_ (hb i)
  apply List.single_le_sum
  · intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨g, _, rfl⟩ := ha
    exact abs_nonneg _
  · exact List.mem_map.2 ⟨f, hf, rfl⟩

theorem scalar_le {α : Type*} [MeasurableSpace α] (bp var : ℝ) (hbp : 0 ≤ bp) (hvar : 0 ≤ var)
    (X : Measure α) :
    ENNReal.ofReal var • (ENNReal.ofReal bp • X) ≤ ENNReal.ofReal (4 * bp * var) • X := by
  rw [smul_smul, ← ENNReal.ofReal_mul hvar]
  exact smul_le_smul' (ENNReal.ofReal_le_ofReal (by nlinarith)) le_rfl

theorem triple {I : Type} [MeasurableSpace I] (D : Trial) (payBand : ℕ) (M : Measure I)
    (original eval : I → Level × Level) (ho : Measurable original) (he : Measurable eval)
    (π : Measure (Level × Level)) (bp var : ℝ) (hbp : 0 ≤ bp) (hvar : 0 ≤ var)
    (fs : List (I → ℝ)) (hf : ∀ f ∈ fs, Measurable f ∧ Integrable f M)
    (hb : ∀ i, (fs.map (fun f => |f i|)).sum ≤ var)
    (hμ : M.map original ≤ ENNReal.ofReal bp • π)
    (h1 : (M.map eval).map Prod.fst ≤
      ENNReal.ofReal bp • (freeMeasure D).restrict (cdfBand D payBand))
    (h2 : (M.map eval).map Prod.snd ≤
      ENNReal.ofReal bp • (freeMeasure D).restrict (cdfBand D payBand)) :
    exteriorOccurrences original (fs.map (fun f => M.withDensityᵥ f)) ≤
        ENNReal.ofReal (4 * bp * var) • π ∧
      (exteriorOccurrences eval (fs.map (fun f => M.withDensityᵥ f))).map Prod.fst ≤
        ENNReal.ofReal (4 * bp * var) • (freeMeasure D).restrict (cdfBand D payBand) ∧
      (exteriorOccurrences eval (fs.map (fun f => M.withDensityᵥ f))).map Prod.snd ≤
        ENNReal.ofReal (4 * bp * var) • (freeMeasure D).restrict (cdfBand D payBand) := by
  have hE := occ_le M eval he fs hf var hb
  refine ⟨?_, ?_, ?_⟩
  · exact (occ_le M original ho fs hf var hb).trans
      ((smul_le_smul' le_rfl hμ).trans (scalar_le bp var hbp hvar π))
  · refine (Measure.map_mono hE measurable_fst).trans ?_
    rw [Measure.map_smul (hf := measurable_fst.aemeasurable)]
    exact (smul_le_smul' le_rfl h1).trans (scalar_le bp var hbp hvar _)
  · refine (Measure.map_mono hE measurable_snd).trans ?_
    rw [Measure.map_smul (hf := measurable_snd.aemeasurable)]
    exact (smul_le_smul' le_rfl h2).trans (scalar_le bp var hbp hvar _)

theorem measurableSet_block {X : Type} [MeasurableSpace X] (g : X → Level)
    (hg : Measurable g) (a : Level → ℕ) (ha : Measurable a) (j b : ℕ) :
    MeasurableSet {x | chronologicalBlock (a (g x) + 1) j = some b} :=
  (ha.comp hg) (MeasurableSet.of_discrete (s := {u : ℕ | chronologicalBlock (u + 1) j = some b}))

theorem rankBasis_le_one (D : Trial) (band : ℕ) (d : Option ℕ) (h : ℕ) (w : ℝ) :
    ENNReal.ofReal |rankBasis D band d h w| ≤ 1 := by
  unfold rankBasis
  split_ifs <;> cases d <;> simp <;> split_ifs <;> simp

theorem measurable_eval {I : Type} [MeasurableSpace I] (tied : Bool)
    (original : I → Level × Level)
    (ho : Measurable original) :
    Measurable (if tied then diagonalMap ∘ original else original) := by
  cases tied
  · simpa using ho
  · simpa using (show Measurable diagonalMap from measurable_snd.prodMk measurable_snd).comp ho

theorem rank_mass_le (D : Trial) (rankBand : ℕ) {I : Type} (C : ChronologyChoice I)
    (d : Option ℕ) (h j n : ℕ) (hS : ∀ b, MeasurableSet {w | C.rank d h j w = some b}) :
    ∑ b ∈ Finset.range n, reverseSelectorRank D rankBand C d h j b univ ≤ 1 := by
  have hb : ∀ b, reverseSelectorRank D rankBand C d h j b univ ≤
      freeRanks D.s {w | C.rank d h j w = some b} := by
    intro b
    unfold reverseSelectorRank
    have hle := withDensity_mono (μ := (freeRanks D.s).restrict {w | C.rank d h j w = some b})
      (Filter.Eventually.of_forall (fun w => rankBasis_le_one D rankBand d h w) :
        (fun w => ENNReal.ofReal |rankBasis D rankBand d h w|) ≤ᵐ[_] fun _ => (1 : ℝ≥0∞))
    rw [withDensity_const, one_smul] at hle
    have := Measure.le_iff'.1 hle univ
    rwa [Measure.restrict_apply_univ] at this
  calc ∑ b ∈ Finset.range n, reverseSelectorRank D rankBand C d h j b univ
      ≤ ∑ b ∈ Finset.range n, freeRanks D.s {w | C.rank d h j w = some b} :=
        Finset.sum_le_sum fun b _ => hb b
    _ = freeRanks D.s (⋃ b ∈ Finset.range n, {w | C.rank d h j w = some b}) := by
        rw [measure_biUnion_finset]
        · intro b _ b' _ hne
          refine Set.disjoint_left.2 fun w h1 h2 => hne ?_
          exact Option.some_injective _ ((h1 : _ = _).symm.trans h2)
        · intro b _; exact hS b
    _ ≤ freeRanks D.s univ := measure_mono (subset_univ _)
    _ ≤ 1 := by
        have hs1 := D.floorRange.1
        have hs2 := D.floorRange.2
        simp only [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)

theorem reverse_le {I : Type} [MeasurableSpace I] (D : Trial) (rankBand : ℕ) (M : Measure I)
    (original : I → Level × Level) (ho : Measurable original) (π : Measure (Level × Level))
    (bp var : ℝ) (hbp : 0 ≤ bp) (hvar : 0 ≤ var) (k : I → ℝ → ℝ) (d : Option ℕ) (j : ℕ)
    (C : ChronologyChoice I)
    (hS : ∀ h ∈ rankCells d, ∀ b, MeasurableSet {w | C.rank d h j w = some b})
    (hf : ∀ f ∈ (rankCells d).map (rankContrast D.s k d), Measurable f ∧ Integrable f M)
    (hb : ∀ i, (((rankCells d).map (rankContrast D.s k d)).map (fun f => |f i|)).sum ≤ var)
    (hμ : M.map original ≤ ENNReal.ofReal bp • π) :
    ((rankCells d).flatMap (fun h =>
      let signed : SignedMeasure I := M.withDensityᵥ (rankContrast D.s k d h)
      (List.range (C.count d h j)).map (fun b =>
        (signed.totalVariation.prod (reverseSelectorRank D rankBand C d h j b)).map
          (original ∘ Prod.fst)))).sum ≤ ENNReal.ofReal (4 * bp * var) • π := by
  have hocc := occ_le M original ho _ hf var hb
  refine le_trans ?_ (hocc.trans ((smul_le_smul' le_rfl hμ).trans (scalar_le bp var hbp hvar π)))
  simp only [exteriorOccurrences, List.map_map]
  apply flatMap_measure_sum_le
  intro h hh
  set tv := SignedMeasure.totalVariation (M.withDensityᵥ (rankContrast D.s k d h)) with htv
  have heq : ∀ b, (tv.prod
      (reverseSelectorRank D rankBand C d h j b)).map (original ∘ Prod.fst) =
      reverseSelectorRank D rankBand C d h j b univ • tv.map original := by
    intro b
    have : SFinite (reverseSelectorRank D rankBand C d h j b) := by
      unfold reverseSelectorRank freeRanks; infer_instance
    rw [← Measure.map_map ho measurable_fst, Measure.map_fst_prod,
      Measure.map_smul (hf := ho.aemeasurable)]
  simp only [heq]
  rw [list_range_sum, ← Finset.sum_smul]
  simp only [Function.comp_apply]
  calc _ ≤ (1 : ℝ≥0∞) • tv.map original :=
        smul_le_smul' (rank_mass_le D rankBand C d h j _ (hS h hh)) le_rfl
    _ = _ := one_smul _ _

theorem sections_good {I : Type} [MeasurableSpace I] (s : ℝ) (k : I → ℝ → ℝ)
    (hk : Measurable (Function.uncurry k)) (d : Option ℕ) (order : ReceivingOrder)
    (B : ChronologyChoice I) (j : ℕ) (var : ℝ)
    (hcs : ∀ i, ((rankCells d).map (fun h => |rankContrast s k d h i|)).sum ≤ var)
    (hmask : order = .forward → ∀ h ∈ rankCells d, ∀ b,
      MeasurableSet {i | B.exterior d h j i = some b}) :
    (∀ f ∈ selectorSections s k d order B j, Measurable f) ∧
      ∀ i, ((selectorSections s k d order B j).map (fun f => |f i|)).sum ≤ var := by
  have base : (∀ f ∈ (rankCells d).map (rankContrast s k d), Measurable f) ∧
      ∀ i, (((rankCells d).map (rankContrast s k d)).map (fun f => |f i|)).sum ≤ var := by
    refine ⟨fun f hf => ?_, fun i => ?_⟩
    · obtain ⟨h, _, rfl⟩ := List.mem_map.1 hf
      exact measurable_contrast s k hk d h
    · rw [List.map_map]; exact hcs i
  cases order with
  | unprojected => rw [sections_unprojected]; exact base
  | reverse => rw [sections_reverse]; exact base
  | forward =>
    constructor
    · intro f hf
      simp only [selectorSections, ↓reduceIte, List.mem_flatMap, List.mem_map] at hf
      obtain ⟨h, hh, b, _, rfl⟩ := hf
      exact Measurable.ite (hmask rfl h hh b) (measurable_contrast s k hk d h) measurable_const
    · intro i
      refine le_trans ?_ (hcs i)
      simp only [selectorSections, ↓reduceIte]
      exact flatMap_abs_sum_le _ _ i _ (fun h _ => masked_sum_le _ _ _ i)

end SKUpper.K4065855ace6f

open SKUpper.K4065855ace6f in
theorem SKUpper.receiveProjectionEstimatesJointSelectorPrice_of_deps : SKUpper.III.Portable.RankContrastVariationSumStatement → SKUpper.III.Portable.SelectedDensityVariationSumStatement → SKUpper.III.Portable.ReverseSelectorProductVariationStatement → SKUpper.III.Portable.DiagonalVariationMarginalsStatement → SKUpper.ReceiveProjectionEstimatesJointSelectorPriceStatement := by
  intro hRC _ _ _ D I _ k A _ π bp var payBand rankBand tied order C hbp hRV hk _ _ hfw hrv happ
    occ μ μev ν hμ h1 h2
  obtain ⟨S, V0, hS0, hV0, hSV, hSb, hVb⟩ := id hRV
  have hvar : 0 ≤ var := by linarith
  have hs : 0 < 1 - D.s := by have := D.floorRange.2; linarith
  have ho := A.originalMeasurable
  have hcs : ∀ d i, ((rankCells d).map
      (fun h => |rankContrast D.s A.coefficient d h i|)).sum ≤ var := fun d i =>
    (contrast_sum_le hRC D.s hs A.coefficient hk S V0 hS0 hV0 hSb hVb d i).trans hSV
  refine ⟨hbp, by positivity, by nlinarith, ho, hμ, hk, ?_, hRV, hfw, hrv, happ, fun d j => ?_⟩
  · intro i w hw
    unfold TwoAppendChart.coefficient
    split_ifs with hc
    · exact absurd hc.2 hw
    · rfl
  intro Cz eval sections base
  have hmaskE : order = .forward → ∀ h ∈ rankCells d, ∀ b,
      MeasurableSet {i | Cz.exterior d h j i = some b} := fun ho' h hh b =>
    measurableSet_block _ (hfw ho') _ (happ d h hh) j b
  have hmaskR : order = .reverse → ∀ h ∈ rankCells d, ∀ b,
      MeasurableSet {w | Cz.rank d h j w = some b} := fun ho' h hh b =>
    measurableSet_block _ (hrv ho') _ (happ d h hh) j b
  have hsec := sections_good D.s A.coefficient hk d order Cz j var (hcs d) hmaskE
  have hbase := sections_good D.s A.coefficient hk d .unprojected Cz j var (hcs d) nofun
  have gsec := good_of_bound A.base sections var hsec.1 hsec.2
  have gbase := good_of_bound A.base base var hbase.1 hbase.2
  have heval : Measurable eval := measurable_eval tied A.original ho
  refine ⟨fun h hh b _ => ⟨fun ho' => hmaskE ho' h hh b, fun ho' => hmaskR ho' h hh b⟩,
    ?_, ?_, ?_⟩
  · intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact gsec f hf
    · exact gbase f hf
  · intro fs hfs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfs
    rcases hfs with rfl | rfl
    · exact triple D payBand A.base A.original eval ho heval π bp var hbp hvar _ gsec hsec.2
        hμ h1 h2
    · exact triple D payBand A.base A.original eval ho heval π bp var hbp hvar _ gbase hbase.2
        hμ h1 h2
  · intro ho'
    have hbe : base = (rankCells d).map (rankContrast D.s A.coefficient d) :=
      sections_unprojected _ _ _ _ _
    rw [hbe] at gbase
    have hb' := hbase.2
    rw [sections_unprojected] at hb'
    exact reverse_le D rankBand A.base A.original ho π bp var hbp hvar A.coefficient d j Cz
      (hmaskR ho') gbase hb' hμ
