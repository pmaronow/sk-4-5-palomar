module
public import SKUpper.Statements.III.CompensatedSourceV2
public import SKUpper.Assemblies.III.RawPositiveComparisonV2

public section
noncomputable section
open MeasureTheory
open scoped BigOperators Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

private theorem source_overlap_change (D : Trial) (hsize : 2 ≤ D.N) (color : Fin 2)
    (σ τ : SourceSpin D) : |sourceRestOverlap D σ τ - sourceFullOverlap D color σ τ| ≤ 2/(D.N : ℝ) := by
  let R := sourceRestOverlap D σ τ
  let e := sourceProbeFeature D color σ * sourceProbeFeature D color τ
  have hN : (0 : ℝ) < (D.N : ℝ) := by exact_mod_cast (by omega : 0 < D.N)
  have hcast : ((D.N-1 : ℕ) : ℝ) = (D.N : ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D.N), Nat.cast_one]
  have hdiff : R - sourceFullOverlap D color σ τ = (R-e)/(D.N : ℝ) := by
    unfold sourceFullOverlap
    rw [hcast]
    change R - (((D.N : ℝ)-1)*R+e)/(D.N : ℝ) = _
    field_simp
    ring
  change |R - sourceFullOverlap D color σ τ| ≤ _
  rw [hdiff, abs_div, abs_of_pos hN]
  apply (div_le_div_iff_of_pos_right hN).mpr
  have hR : |R| ≤ 1 := by
    change |overlap (D.N-1) _ _| ≤ 1
    exact abs_vectorOverlap_le_one (by omega) _ _
  have he : |e| = 1 := by simp [e, sourceProbeFeature, abs_mul]
  exact (abs_sub R e).trans (by linarith)

private theorem source_moment_change (a b c t : ℝ) (ht : 0 ≤ t) (h : |a-b| ≤ 2*t) (r : ℕ) :
    |a-c|^r ≤ 3^r * (|b-c|^r + t^r) := by
  have htriangle : |a-c| ≤ |a-b| + |b-c| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (a-b) (b-c)
  have hmax : |a-c| ≤ 3 * max |b-c| t := by
    linarith [le_max_left |b-c| t, le_max_right |b-c| t]
  have hpow : (max |b-c| t)^r ≤ |b-c|^r + t^r := by
    rcases le_total |b-c| t with hle | hle
    · rw [max_eq_right hle]
      exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left hle]
      exact le_add_of_nonneg_right (pow_nonneg ht _)
  calc
    _ ≤ (3 * max |b-c| t)^r := pow_le_pow_left₀ (abs_nonneg _) hmax r
    _ = 3^r * (max |b-c| t)^r := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem source_test_integrable (D : Trial) {l : ℕ} (G : OriginalTree l) (ζ : SourceParameters)
    (hprob : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree)) (P : SourceTest D l) :
    Integrable (fun y => P (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2))
      (rawLaw (twoProbeRow D ζ) G.level G.tree) := by
  let := hprob
  let K := ∑ σ : Fin l → SourceSpin D, ‖P σ‖
  have hP : Measurable P := measurable_of_finite P
  have hspin : Measurable (fun y : Couplings ((D.N-1)+2) ×
      FiniteTerminalGenealogy.Records (VectorBrownianSample ((D.N-1)+2)) (SourceSpin D) G.tree =>
        fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2) :=
    Measurable.of_eval (fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd)
  apply Integrable.of_bound (hP.comp hspin).aestronglyMeasurable K
  exact Filter.Eventually.of_forall fun y => Finset.single_le_sum (fun σ _ => norm_nonneg (P σ)) (Finset.mem_univ _)

private theorem source_integral_moment_change (D : Trial) {l : ℕ} (G : OriginalTree l)
    (ζ : SourceParameters) (hprob : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree))
    (F G' : SourceTest D l) (c e : ℝ) (h : ∀ σ, F σ ≤ c * (G' σ + e)) :
    originalTestValue D ζ G F ≤ c * (originalTestValue D ζ G G' + e) := by
  let := hprob
  have hF := source_test_integrable D G ζ hprob F
  have hG := source_test_integrable D G ζ hprob G'
  unfold originalTestValue
  calc
    _ ≤ ∫ y, c * (G' (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels i) y.2) + e)
          ∂rawLaw (twoProbeRow D ζ) G.level G.tree :=
      integral_mono hF ((hG.add (integrable_const e)).const_mul c) (fun _ => h _)
    _ = _ := by
      rw [integral_const_mul, integral_add hG (integrable_const e), integral_const]
      simp

theorem positiveFullOverlapMoment_from_source :
    CompensatedSourceLabelledRowLikelihoodStatement → CompensatedSourcePositiveTreeComparisonStatement →
    PositiveFullOverlapMomentStatement := by
  intro likelihood comparison β hβ l r hl _
  obtain ⟨C, hC, bound⟩ := comparison β hβ l hl
  refine ⟨Real.exp (2*C) * 3^r, by positivity, ?_⟩
  intro D K tag hβD domain H i j color ζ b
  let η := sourceAxis (fun _ => 0) color 1
  let rest : SourceTest D l := fun σ => |sourceRestOverlap D (σ i) (σ j)-b|^r
  let full : SourceTest D l := fun σ => |sourceFullOverlap D color (σ i) (σ j)-b|^r
  let e := (D.N : ℝ)⁻¹^r
  let E := Real.exp (2*C)
  have hprob := (likelihood D K tag domain l H hl η).2.2.2.1
  have hpair (σ : Fin l → SourceSpin D) := source_overlap_change D domain.2.1 color (σ i) (σ j)
  have hsize := domain.2.1
  have hN : 0 < (D.N : ℝ) := by exact_mod_cast (by omega : 0 < D.N)
  have hc (σ : Fin l → SourceSpin D) :
      |sourceRestOverlap D (σ i) (σ j)-sourceFullOverlap D color (σ i) (σ j)| ≤ 2*((D.N : ℝ)⁻¹) := by
    simpa [div_eq_mul_inv] using hpair σ
  have hrest (σ : Fin l → SourceSpin D) : rest σ ≤ (3 : ℝ)^r * (full σ + e) :=
    source_moment_change _ _ _ _ (by positivity) (hc σ) r
  have hfull (σ : Fin l → SourceSpin D) : full σ ≤ (3 : ℝ)^r * (rest σ + e) :=
    source_moment_change _ _ _ _ (by positivity) (by simpa only [abs_sub_comm] using hc σ) r
  have hrestη := source_integral_moment_change D H.original η hprob rest full ((3 : ℝ)^r) e hrest
  have hfullη := source_integral_moment_change D H.original η hprob full rest ((3 : ℝ)^r) e hfull
  have hcomp := (bound D K tag hβD domain H rest (by intro σ; positivity)).2.2
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  change originalTestValue D ζ H.original rest ≤ E * 3^r * (originalTestValue D η H.original full + e) ∧
    originalTestValue D η H.original full ≤ E * 3^r * (originalTestValue D ζ H.original rest + e)
  constructor
  · calc
      _ ≤ E * originalTestValue D η H.original rest := hcomp ζ η
      _ ≤ E * (3^r * (originalTestValue D η H.original full + e)) :=
        mul_le_mul_of_nonneg_left hrestη (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ 3^r * (originalTestValue D η H.original rest + e) := hfullη
      _ ≤ 3^r * (E * originalTestValue D ζ H.original rest + E * e) :=
        mul_le_mul_of_nonneg_left (add_le_add (hcomp η ζ) (le_mul_of_one_le_left (by positivity) hE)) (by positivity)
      _ = _ := by ring

theorem rawPositiveComparison_from_source_clauses :
    CompensatedSourceLabelledRowLikelihoodStatement →
    CompensatedSourcePositiveTreeComparisonStatement → RawPositiveComparisonStatement :=
  fun likelihood comparison => ⟨comparison, positiveFullOverlapMoment_from_source likelihood comparison⟩

theorem rawPositiveComparisonV2_from_realized_source :
    CompensatedSourceV2Statement → PhysicalSourceEndpointStatement → RawPositiveComparisonV2Statement := by
  intro source endpoint
  obtain ⟨_, likelihood, _, _, _, _, _, _, _, _, _, comparison⟩ := source
  exact rawPositiveComparisonV2_of_deps (rawPositiveComparison_from_source_clauses likelihood comparison) endpoint

end SKUpper
