module
public import SKUpper.Definitions.Tree
public import SKUpper.MarkedAdapters.SourceNormalizerAssemblyV2

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SKUpper.Marked.NumeratorCovariance

open FourPapersCommon QuantitativePaper

private def probeColor (D : Trial) (i : Fin ((D.N - 1) + 2)) : Fin 2 :=
  if i.val = D.N - 1 then 0 else 1

private theorem probeSite_probeColor (D : Trial) (i : Fin ((D.N - 1) + 2))
    (hi : D.N - 1 ≤ i.val) : probeSite D (probeColor D i) = i := by
  apply Fin.ext
  have hib := i.isLt
  by_cases he : i.val = D.N - 1
  · simp [probeSite, probeColor, he]
  · have he' : i.val = D.N - 1 + 1 := by omega
    simp [probeSite, probeColor, he']

private theorem probeSite_injective (D : Trial) : Function.Injective (probeSite D) := by
  intro c d h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

private theorem sourceAxis_apply_here (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : (sourceAxis ζ color x color : ℝ) = x := by
  simp [sourceAxis, sourceParameter, projIcc_of_mem _ hx]

private theorem sourceAxis_at_base (ζ : SourceParameters) (color : Fin 2) :
    sourceAxis ζ color (ζ color : ℝ) = ζ := by
  simp [sourceAxis, sourceParameter, projIcc_of_mem _ (ζ color).property]

private theorem probeCoordinate (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin ((D.N - 1) + 2))
    (hi : D.N - 1 ≤ i.val) :
    (sourceAxis ζ color x (probeColor D i) : ℝ) - (ζ (probeColor D i) : ℝ) =
      if i = probeSite D color then x - (ζ color : ℝ) else 0 := by
  have eq_iff : probeColor D i = color ↔ i = probeSite D color := by
    constructor
    · intro h
      exact (probeSite_probeColor D i hi).symm.trans (congrArg (probeSite D) h)
    · intro h
      exact probeSite_injective D ((probeSite_probeColor D i hi).trans h)
  by_cases h : probeColor D i = color
  · rw [ite_eq_left (eq_iff.mp h), h, sourceAxis_apply_here ζ color hx]
  · rw [ite_eq_right (fun e => h (eq_iff.mpr e))]
    simp [sourceAxis, Function.update_of_ne h]

private theorem probeValue (D : Trial) (ζ : SourceParameters) (i : Fin ((D.N - 1) + 2)) :
    (if i.val = D.N - 1 then (ζ 0 : ℝ) else (ζ 1 : ℝ)) = ζ (probeColor D i) := by
  by_cases h : i.val = D.N - 1 <;> simp [probeColor, h]

public theorem axis_bondVar_sub (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (e : Edge ((D.N - 1) + 2)) :
    (twoProbeRow D (sourceAxis ζ color x)).bondVar e - (twoProbeRow D ζ).bondVar e =
      if e.val.1.val < D.N - 1 ∧ e.val.2 = probeSite D color then
        (x - (ζ color : ℝ)) * incidentVariance D / ((D.N - 1 : ℕ) : ℝ)
      else 0 := by
  by_cases hr : e.val.2.val < D.N - 1
  · have hne : e.val.2 ≠ probeSite D color := by
      intro h
      rw [h] at hr
      change D.N - 1 + color.val < D.N - 1 at hr
      omega
    simp [twoProbeRow, hr, hne]
  by_cases hl : e.val.1.val < D.N - 1
  · simp only [twoProbeRow, hr, hl, ite_false, ite_true, true_and, probeValue]
    rw [← sub_div, ← sub_mul, probeCoordinate D ζ color hx e.val.2 (Nat.le_of_not_lt hr)]
    split <;> simp
  · simp [twoProbeRow, hr, hl]

public theorem axis_clock_sub (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (i : Fin ((D.N - 1) + 2)) (q : Level) :
    (twoProbeRow D (sourceAxis ζ color x)).clock i q - (twoProbeRow D ζ).clock i q =
      if i = probeSite D color then
        -(x - (ζ color : ℝ)) * incidentVariance D * extendedMean D q
      else 0 := by
  by_cases hi : i.val < D.N - 1
  · have hne : i ≠ probeSite D color := by
      intro h
      rw [h] at hi
      change D.N - 1 + color.val < D.N - 1 at hi
      omega
    simp [twoProbeRow, hi, hne]
  calc
    _ = -((sourceAxis ζ color x (probeColor D i) : ℝ) - (ζ (probeColor D i) : ℝ)) *
        incidentVariance D * extendedMean D q := by
          simp only [twoProbeRow, hi, ite_false, probeValue]
          ring
    _ = _ := by
      rw [probeCoordinate D ζ color hx i (Nat.le_of_not_lt hi)]
      split <;> simp

private theorem sum_incident_edges (D : Trial) (color : Fin 2)
    (f : Edge ((D.N - 1) + 2) → ℝ) :
    (∑ e, if e.val.1.val < D.N - 1 ∧ e.val.2 = probeSite D color then f e else 0) =
      ∑ i, f (sourceEdge D color i) := by
  classical
  rw [← Finset.sum_filter]
  have hfilter :
      Finset.univ.image (sourceEdge D color) =
        Finset.univ.filter (fun e : Edge ((D.N - 1) + 2) =>
          e.val.1.val < D.N - 1 ∧ e.val.2 = probeSite D color) := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.isLt, rfl⟩
    · rintro ⟨h, hc⟩
      refine ⟨⟨e.val.1.val, h⟩, ?_⟩
      apply Subtype.ext
      exact Prod.ext (Fin.ext rfl) hc.symm
  rw [← hfilter]
  apply Finset.sum_image
  intro i _ j _ h
  exact Fin.ext (congrArg (fun e : Edge ((D.N - 1) + 2) => e.val.1.val) h)

@[expose] public def rowEnergyCovariance {m : ℕ} (R : CascadeRow m) (q : Level)
    (σ τ : Configuration m) : ℝ :=
  (∑ e : Edge m, R.bondVar e *
    (Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2) *
      (Paper.spinSign (τ e.val.1) * Paper.spinSign (τ e.val.2)))) +
  ∑ i : Fin m, R.clock i q * (Paper.spinSign (σ i) * Paper.spinSign (τ i))

private theorem sub_axis_covariance (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (q : Level) (σ τ : SourceSpin D) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    rowEnergyCovariance (twoProbeRow D (sourceAxis ζ color x)) q σ τ -
        rowEnergyCovariance (twoProbeRow D ζ) q σ τ =
      (x - (ζ color : ℝ)) * (incidentVariance D * sourcePairTest D color (sourceDefect D) q σ τ) := by
  classical
  unfold rowEnergyCovariance
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, axis_bondVar_sub D ζ color hx, axis_clock_sub D ζ color hx,
    ite_mul, zero_mul]
  rw [sum_incident_edges D color]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  let A := (x - (ζ color : ℝ)) * incidentVariance D
  let S := sourceProbeFeature D color σ * sourceProbeFeature D color τ
  let f := fun i : Fin (D.N - 1) =>
    Paper.spinSign (σ ⟨i.val, by omega⟩) * Paper.spinSign (τ ⟨i.val, by omega⟩)
  have hsum :
      (∑ i : Fin (D.N - 1), A / ((D.N - 1 : ℕ) : ℝ) *
        (Paper.spinSign (σ (sourceEdge D color i).val.1) *
          Paper.spinSign (σ (sourceEdge D color i).val.2) *
          (Paper.spinSign (τ (sourceEdge D color i).val.1) *
            Paper.spinSign (τ (sourceEdge D color i).val.2)))) =
        (A / ((D.N - 1 : ℕ) : ℝ) * S) * ∑ i, f i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [sourceEdge, S, f, sourceProbeFeature, probeSite]
    ring
  rw [hsum]
  unfold sourcePairTest sourceDefect sourceRestOverlap overlap
  change A / ((D.N - 1 : ℕ) : ℝ) * S * (∑ i, f i) +
      (-(x - (ζ color : ℝ)) * incidentVariance D * extendedMean D q) * S =
    (x - (ζ color : ℝ)) * (incidentVariance D *
      (S * (1 / ((D.N - 1 : ℕ) : ℝ) * (∑ i, f i) - extendedMean D q)))
  dsimp only [A]
  ring

public theorem axis_covariance_heat (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (q : Level) (σ τ : SourceSpin D) :
    HasDerivWithinAt (fun x => rowEnergyCovariance (twoProbeRow D (sourceAxis ζ color x)) q σ τ)
      (incidentVariance D * sourcePairTest D color (sourceDefect D) q σ τ)
      (Icc 0 1) (ζ color : ℝ) := by
  let C := rowEnergyCovariance (twoProbeRow D ζ) q σ τ
  let V := incidentVariance D * sourcePairTest D color (sourceDefect D) q σ τ
  have h := ((hasDerivAt_id (ζ color : ℝ)).sub_const (ζ color : ℝ)).mul_const V |>.const_add C
  simp only [id_eq, one_mul] at h
  apply h.hasDerivWithinAt.congr_of_mem _ (ζ color).property
  intro x hx
  exact (sub_eq_iff_eq_add.mp (sub_axis_covariance D ζ color q σ τ hx)).trans (add_comm _ _)

public theorem sourcePairTest_diagonal_one (D : Trial) (hN : 2 ≤ D.N)
    (color : Fin 2) (σ : SourceSpin D) :
    sourcePairTest D color (sourceDefect D) 1 σ σ = 0 := by
  have hn : (((D.N - 1 : ℕ) : ℝ)) ≠ 0 := by exact_mod_cast (show D.N - 1 ≠ 0 by omega)
  have hmean : extendedMean D 1 = 1 := by
    have hanchor : (1 : ℝ) ∈ clockAnchors D := by simp [clockAnchors]
    simp [extendedMean, anchorMean, hanchor]
  have hoverlap : sourceRestOverlap D σ σ = 1 := by
    unfold sourceRestOverlap overlap
    simp only [← pow_two, Paper.spinSign_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, one_div]
    exact inv_mul_cancel₀ hn
  simp [sourcePairTest, sourceDefect, hmean, hoverlap]

private theorem row_eq_of_incidentVariance_eq_zero (D : Trial) (h : incidentVariance D = 0)
    (ζ η : SourceParameters) : twoProbeRow D ζ = twoProbeRow D η := by
  simp [twoProbeRow, h]

public theorem numerator_heat_of_incidentVariance_eq_zero
    (D : Trial) (h : incidentVariance D = 0) {k : ℕ} (H : HistoryTree k)
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    let Z := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))
    let F := { rankedSourceTests D A ζ color P with independent := fun _ => 0 }
    HasDerivWithinAt (fun x => Z x * originalTestValue D (sourceAxis ζ color x) H.original P)
      (Z (ζ color : ℝ) * (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton F))
      (Icc 0 1) (ζ color : ℝ) := by
  dsimp only
  simp only [h, zero_div, zero_mul, mul_zero]
  unfold originalTestValue
  simp_rw [row_eq_of_incidentVariance_eq_zero D h (sourceAxis ζ color _) ζ]
  exact hasDerivWithinAt_const (ζ color : ℝ) (Icc (0 : ℝ) 1) _

public theorem abs_within_source_evaluation_le (normalize : RawNormalizationStatement)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    {k : ℕ} {H : HistoryTree k} (hk : 0 < k) (A : AddressedSource D H)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) {B : ℝ}
    (hB : 0 ≤ B) (hP : ∀ σ, |P σ| ≤ B) :
    |rankedSourceEvaluation D H.skeleton
      { rankedSourceTests D A ζ color P with independent := fun _ => 0 }| ≤
        (4 * (k : ℝ)^2 + 2 * (k : ℝ) + 1) * (B * 2) := by
  have hG (G : Graft k) : |graftValue D ζ color G P| ≤ B * 2 := by
    let _ := (normalize D K tag domain.2.1 domain.2.2 ζ).2
      G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
    unfold graftValue
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := B * 2) (.of_forall fun y => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]
      dsimp only
      rw [mul_assoc, abs_mul]
      exact mul_le_mul (hP _) (Marked.abs_sourcePairTest_le D color _ _ _) (abs_nonneg _) hB
    · rw [probReal_univ, mul_one]
  apply Marked.abs_rankedSourceEvaluation_le _ _ hk _ (B * 2) (by positivity)
  · intro i j
    simp only [rankedSourceTests]
    split_ifs
    · exact hG _
    · simpa using mul_nonneg hB (by norm_num : (0 : ℝ) ≤ 2)
  · exact fun _ _ => hG _
  · exact fun _ _ => hG _
  · exact fun _ => hG _
  · exact fun _ _ => hG _
  · intro _
    simpa using mul_nonneg hB (by norm_num : (0 : ℝ) ≤ 2)

private theorem eval_split_independent (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedSource D H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    let F := rankedSourceTests D A ζ color P
    rankedSourceEvaluation D H.skeleton F =
      rankedSourceEvaluation D H.skeleton { F with independent := fun _ => 0 } +
        originalTestValue D ζ H.original P *
          (D.s * ∫ w, graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1)
            ∂freeRanks D.s) := by
  simp only [rankedSourceTests, rankedSourceEvaluation, integral_zero, mul_zero, add_zero]
  rw [integral_const_mul]
  ring

public theorem numerator_heat_of_raw_and_root (raw : Marked.SourceAxisRawDerivativeV2)
    (root : Marked.SourceRootNormalizerHeatV2) :
    Marked.SourceUnnormalizedMomentHeatV2 := by
  intro D K tag domain choices realized k H hk ζ color P
  let x₀ : ℝ := ζ color
  let A := choices k H
  let Z := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))
  let M := fun x => originalTestValue D (sourceAxis ζ color x) H.original P
  let α := incidentVariance D / 2
  let c := D.s * ∫ w, graftValue D ζ color (pairGraft (A.independent w).original) (fun _ => 1)
    ∂freeRanks D.s
  let F := rankedSourceTests D A ζ color P
  let L := rankedSourceEvaluation D H.skeleton { F with independent := fun _ => 0 }
  have hZ : HasDerivWithinAt Z (-Z x₀ * (α * c)) (Icc 0 1) x₀ :=
    root D K tag domain choices realized k H hk ζ color
  have hM : HasDerivWithinAt M (α * rankedSourceEvaluation D H.skeleton F) (Icc 0 1) x₀ :=
    raw D K tag domain choices realized k H hk ζ color P
  have hbase : M x₀ = originalTestValue D ζ H.original P := by
    dsimp only [M, x₀]
    rw [sourceAxis_at_base]
  have heval : rankedSourceEvaluation D H.skeleton F = L + M x₀ * c := by
    rw [hbase]
    exact eval_split_independent D A ζ color P
  change HasDerivWithinAt (fun x => Z x * M x) (Z x₀ * (α * L)) (Icc 0 1) x₀
  apply (hZ.mul hM).congr_deriv
  rw [heval]
  ring

public theorem hasDerivWithinAt_of_bounded_slope_limits (fⱼ gⱼ : ℕ → ℝ → ℝ)
    (f g : ℝ → ℝ) (bound : ℝ)
    (hderiv : ∀ j x, x ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt (fⱼ j) (gⱼ j x) (Icc 0 1) x)
    (hcont : ∀ j, ContinuousOn (gⱼ j) (Icc 0 1))
    (hbound : ∀ j x, x ∈ Icc (0 : ℝ) 1 → ‖gⱼ j x‖ ≤ bound)
    (hlim : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun j => fⱼ j x) atTop (𝓝 (f x)))
    (hslopes : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun j => gⱼ j x) atTop (𝓝 (g x)))
    (hg : ContinuousOn g (Icc 0 1)) {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt f (g x₀) (Icc 0 1) x₀ := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hinterval {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : uIcc 0 x ⊆ Icc 0 1 := by
    rw [uIcc_of_le hx.1]
    exact Icc_subset_Icc_right hx.2
  have increment (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      f x - f 0 = ∫ y in (0 : ℝ)..x, g y := by
    have hsub : Icc (0 : ℝ) x ⊆ Icc 0 1 := Icc_subset_Icc_right hx.2
    have incrementⱼ (j : ℕ) : (∫ y in (0 : ℝ)..x, gⱼ j y) = fⱼ j x - fⱼ j 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      · intro y hy
        exact (hderiv j y (hsub hy)).continuousWithinAt.mono hsub
      · intro y hy
        have hy1 : y < 1 := hy.2.trans_le hx.2
        exact (hderiv j y ⟨hy.1.le, hy1.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy1)
      · exact ((hcont j).mono (hinterval hx)).intervalIntegrable
    have hint : Tendsto (fun j => ∫ y in (0 : ℝ)..x, gⱼ j y) atTop
        (𝓝 (∫ y in (0 : ℝ)..x, g y)) := by
      apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => bound)
      · exact Eventually.of_forall fun j => ((hcont j).mono
          (uIoc_subset_uIcc.trans (hinterval hx))).aestronglyMeasurable measurableSet_uIoc
      · exact Eventually.of_forall fun j => Eventually.of_forall fun y hy =>
          hbound j y (hinterval hx (uIoc_subset_uIcc hy))
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun y hy => hslopes y (hinterval hx (uIoc_subset_uIcc hy))
    simp only [incrementⱼ] at hint
    exact tendsto_nhds_unique ((hlim x hx).sub (hlim 0 h0)) hint
  let _ : Fact (x₀ ∈ Icc (0 : ℝ) 1) := ⟨hx₀⟩
  have primitive := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 1)
    ((hg.mono (hinterval hx₀)).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x₀) (hg x₀ hx₀)
  apply (primitive.const_add (f 0)).congr_of_mem _ hx₀
  intro x hx
  linarith only [increment x hx]

public theorem numerator_heat_of_bounded_slope_limits
    (D : Trial) {k : ℕ} (H : HistoryTree k) (A : AddressedSource D H)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    (numerator slope : ℕ → ℝ → ℝ) (bound : ℝ) :
    let N := fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x)) *
      originalTestValue D (sourceAxis ζ color x) H.original P
    let L := fun ξ : SourceParameters => rootNormalizer (twoProbeRow D ξ) *
      (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton
        { rankedSourceTests D A ξ color P with independent := fun _ => 0 })
    (∀ j x, x ∈ Icc (0 : ℝ) 1 → HasDerivWithinAt (numerator j) (slope j x) (Icc 0 1) x) →
    (∀ j, ContinuousOn (slope j) (Icc 0 1)) →
    (∀ j x, x ∈ Icc (0 : ℝ) 1 → ‖slope j x‖ ≤ bound) →
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun j => numerator j x) atTop (𝓝 (N x))) →
    (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun j => slope j x) atTop (𝓝 (L (sourceAxis ζ color x)))) →
    ContinuousOn (fun x => L (sourceAxis ζ color x)) (Icc 0 1) →
    HasDerivWithinAt N (L ζ) (Icc 0 1) (ζ color : ℝ) := by
  intro N L hderiv hcont hbound hlim hslopes hL
  have h := hasDerivWithinAt_of_bounded_slope_limits numerator slope N
    (fun x => L (sourceAxis ζ color x)) bound hderiv hcont hbound hlim hslopes hL (ζ color).property
  simpa only [sourceAxis_at_base] using h

end SKUpper.Marked.NumeratorCovariance
