module
public import SKUpper.Definitions.Tree
public import SKUpper.MarkedAdapters.SourceNormalizerAssemblyV2
import SKUpper.Marked.ComparisonJetPair
import QuantitativeFollowup.VectorSupportContact

noncomputable section

open MeasureTheory Set
open scoped Topology ENNReal BigOperators

namespace SKUpper.Marked.RootCovariance

open FourPapersCommon QuantitativePaper

public theorem rootNormalizer_pos_from_rawNormalization
    (normalization : RawNormalizationStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (hN : 2 ≤ D.N) (hSection : SectionFive D K tag)
    (ζ : SourceParameters) (color : Fin 2) (x : ℝ) :
    0 < rootNormalizer (twoProbeRow D (sourceAxis ζ color x)) :=
  (normalization D K tag hN hSection (sourceAxis ζ color x)).1

public theorem pairGraft_eq_terminalTest (D : Trial) (ζ : SourceParameters)
    (color : Fin 2) (G : OriginalTree 2) :
    graftValue D ζ color (pairGraft G) (fun _ => 1) =
      originalTestValue D ζ G
        (fun σ => sourcePairTest D color (sourceDefect D)
          (meetLevel G.level (G.labels 0) (G.labels 1)) (σ 0) (σ 1)) := by
  simp only [graftValue, pairGraft, originalTestValue, sourcePairTest, sourceDefect,
    sourceProbeFeature, sourceRestOverlap, probeSite, one_mul]
  rfl

public theorem independent_pair_integrable (normalization : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {choices : SourceChoices D} (realized : RealizedSourceChoices D choices)
    {k : ℕ} {H : HistoryTree k} (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) :
    Integrable (fun w => graftValue D ζ color
      (pairGraft ((choices k H).independent w).original) (fun _ => 1)) (freeRanks D.s) := by
  have := (normalization D K tag domain.2.1 domain.2.2 ζ).2
    H.original.depth H.original.level H.original.tree H.original.schedule.2.1
    H.original.schedule.1 H.original.schedule.2.2
  have h := ((realized k H hk).2 ζ color (fun _ => 1)).2.2.2.2
  simpa [rankedSourceTests, originalTestValue] using h

public theorem abs_independent_pair_le (normalization : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (G : OriginalTree 2) :
    |graftValue D ζ color (pairGraft G) (fun _ => 1)| ≤ 2 := by
  have := (normalization D K tag domain.2.1 domain.2.2 ζ).2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  rw [pairGraft_eq_terminalTest]
  unfold originalTestValue
  rw [← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (C := (2 : ℝ))
    (μ := rawLaw (twoProbeRow D ζ) G.level G.tree) (f := fun y =>
      sourcePairTest D color (sourceDefect D) (meetLevel G.level (G.labels 0) (G.labels 1))
        (spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (G.labels 0) y.2)
        (spinAt (E := VectorBrownianSample ((D.N - 1) + 2)) (G.labels 1) y.2))
    (Filter.Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact Marked.abs_sourcePairTest_le _ _ _ _ _))

public theorem rootHeat_iff_logRootHeat (normalization : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (charge : ℝ) :
    let Z := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))
    HasDerivWithinAt Z (-(Z (ζ color : ℝ)) * (incidentVariance D / 2 * charge))
        (Icc 0 1) (ζ color : ℝ) ↔
      HasDerivWithinAt (fun x => Real.log (Z x)) (-(incidentVariance D / 2 * charge))
        (Icc 0 1) (ζ color : ℝ) := by
  intro Z
  have hp (x : ℝ) : 0 < Z x :=
    rootNormalizer_pos_from_rawNormalization normalization D K tag domain.2.1 domain.2.2 ζ color x
  constructor
  · intro h
    refine (h.log (hp _).ne').congr_deriv ?_
    field_simp [(hp (ζ color)).ne']
  · intro h
    have he : (fun x => Real.exp (Real.log (Z x))) = Z :=
      funext fun x => Real.exp_log (hp x)
    have hd := h.exp
    rw [he, Real.exp_log (hp _)] at hd
    exact hd.congr_deriv (by ring)

public theorem extendedMean_eq_level_of_ordinary {D : Trial} (hD : Ordinary D)
    (hρ : 0 < D.ρ) (q : Level) : extendedMean D q = (q : ℝ) := by
  classical
  have hs : D.s ∈ Ico (0 : ℝ) 1 :=
    ⟨D.floorRange.1.le, D.floorRange.2.trans_lt (by norm_num)⟩
  have ht : oldTime D < 1 := by unfold oldTime; linarith
  have hcontact (r : Level) (hr : r ∈ freeSupport D) :
      expectedSelfOverlap D r = (r : ℝ) :=
    (QuantitativeFollowup.vector_free_support_contact D.positiveSize D.profile.val D.s hs
      D.profile.property D.β (oldTime D) D.s D.positiveBeta.ne' ht hs.1
      (fun μ hμ => hD ⟨μ, hμ⟩) r hr).2
  have hanchor (x : ℝ) (hx : x ∈ clockAnchors D) : anchorMean D x = x := by
    rcases hx with ⟨r, hr, rfl⟩ | hx
    · unfold anchorMean
      split_ifs with h₁ h₀
      · exact h₁.symm
      · exact h₀.symm
      · rw [projIcc_of_mem _ r.property, hcontact r hr]
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> simp [anchorMean]
  have hclosed : IsClosed (clockAnchors D) :=
    ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedMap_subtype_val _
      (freeMeasure D).isClosed_support).union (isClosed_singleton.union isClosed_singleton)
  have hsub : clockAnchors D ⊆ Icc (0 : ℝ) 1 := by
    rintro x (⟨r, _, rfl⟩ | hx)
    · exact r.property
    · simp only [mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> norm_num
  have hc := isCompact_Icc.of_isClosed_subset hclosed hsub
  let l := sSup (clockAnchors D ∩ Iic (q : ℝ))
  let r := sInf (clockAnchors D ∩ Ici (q : ℝ))
  have hl : IsGreatest (clockAnchors D ∩ Iic (q : ℝ)) l :=
    (hc.inter_right isClosed_Iic).isGreatest_sSup ⟨0, by simp [clockAnchors], q.property.1⟩
  have hr : IsLeast (clockAnchors D ∩ Ici (q : ℝ)) r :=
    (hc.inter_right isClosed_Ici).isLeast_sInf ⟨1, by simp [clockAnchors], q.property.2⟩
  change (if (q : ℝ) ∈ clockAnchors D then anchorMean D q else
    anchorMean D l + ((q : ℝ) - l) / (r - l) * (anchorMean D r - anchorMean D l)) = (q : ℝ)
  split_ifs with hq
  · exact hanchor _ hq
  · have hne : r - l ≠ 0 := by
      intro he
      have hlo : l ≤ (q : ℝ) := hl.1.2
      have hhi : (q : ℝ) ≤ r := hr.1.2
      have heq : l = (q : ℝ) := by linarith
      exact hq (heq ▸ hl.1.1)
    rw [hanchor l hl.1.1, hanchor r hr.1.1, div_mul_cancel₀ _ hne]
    ring

private theorem probeClock (D : Trial) (ζ : SourceParameters) (color : Fin 2) (q : Level) :
    (twoProbeRow D ζ).clock (probeSite D color) q =
      fieldSpeed D.β D.ρ * (q : ℝ) +
        (1 - (ζ color : ℝ)) * incidentVariance D * extendedMean D q := by
  fin_cases color <;> simp [twoProbeRow, probeSite]

private theorem incidentBondVar (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (i : Fin (D.N - 1)) :
    (twoProbeRow D ζ).bondVar (sourceEdge D color i) =
      (ζ color : ℝ) * incidentVariance D / (D.N - 1 : ℕ) := by
  fin_cases color <;> simp [twoProbeRow, sourceEdge, i.isLt]

private theorem axis_at (ζ : SourceParameters) (color : Fin 2) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) : (sourceAxis ζ color x color : ℝ) = x := by
  simp [sourceAxis, sourceParameter, projIcc_of_mem _ hx]

public theorem sourceAxis_covarianceDifference (D : Trial) (ζ : SourceParameters)
    (color : Fin 2) (x y : ℝ) (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (q : Level) (σ τ : SourceSpin D) :
    let R := twoProbeRow D (sourceAxis ζ color x)
    let S := twoProbeRow D (sourceAxis ζ color y)
    (∑ i : Fin (D.N - 1), (S.bondVar (sourceEdge D color i) - R.bondVar (sourceEdge D color i)) *
      sourceIncidentFeature D color i σ * sourceIncidentFeature D color i τ) +
    (S.clock (probeSite D color) q - R.clock (probeSite D color) q) *
      sourceProbeFeature D color σ * sourceProbeFeature D color τ =
    (y - x) * incidentVariance D * sourcePairTest D color (sourceDefect D) q σ τ := by
  dsimp only
  simp_rw [incidentBondVar, probeClock, axis_at ζ color x hx, axis_at ζ color y hy]
  unfold sourceIncidentFeature sourcePairTest sourceDefect sourceRestOverlap overlap sourceProbeFeature
  have hterm (i : Fin (D.N - 1)) :
      (y * incidentVariance D / (D.N - 1 : ℕ) - x * incidentVariance D / (D.N - 1 : ℕ)) *
          (Paper.spinSign (σ (probeSite D color)) * Paper.spinSign (σ ⟨i.val, by omega⟩)) *
          (Paper.spinSign (τ (probeSite D color)) * Paper.spinSign (τ ⟨i.val, by omega⟩)) =
        ((y - x) * incidentVariance D * Paper.spinSign (σ (probeSite D color)) *
          Paper.spinSign (τ (probeSite D color)) * (1 / (D.N - 1 : ℕ))) *
          (Paper.spinSign (σ ⟨i.val, by omega⟩) * Paper.spinSign (τ ⟨i.val, by omega⟩)) := by
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

public theorem abs_independent_charge_le (normalization : RawNormalizationStatement)
    {D : Trial} {K : Constants D.β} {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2) :
    |D.s * ∫ w, graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1)
      ∂freeRanks D.s| ≤ D.s * (2 * (1 - D.s)) := by
  have hfinite : IsFiniteMeasure (freeRanks D.s) :=
    ⟨by rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hmass : (freeRanks D.s).real univ = 1 - D.s := by
    rw [measureReal_def, freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (D.floorRange.2.trans (by norm_num)))]
  rw [abs_mul, abs_of_pos D.floorRange.1, ← Real.norm_eq_abs, ← hmass]
  apply mul_le_mul_of_nonneg_left _ D.floorRange.1.le
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs]
    exact abs_independent_pair_le normalization domain ζ color (A.independent w).original)

public theorem sourcePairTest_terminal_self (D : Trial) (hN : 2 ≤ D.N)
    (color : Fin 2) (σ : SourceSpin D) :
    sourcePairTest D color (sourceDefect D) 1 σ σ = 0 := by
  have hsign (b : Bool) : Paper.spinSign b * Paper.spinSign b = 1 := by
    cases b <;> norm_num [Paper.spinSign]
  have hn : ((D.N - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (show D.N - 1 ≠ 0 by omega)
  have hrest : sourceRestOverlap D σ σ = 1 := by
    simp [sourceRestOverlap, overlap, hsign, hn]
  have hmean : extendedMean D 1 = 1 := by
    simp [extendedMean, clockAnchors, anchorMean]
  simp [sourcePairTest, sourceDefect, hrest, hmean]

end SKUpper.Marked.RootCovariance
