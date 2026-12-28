module
public import SKUpper.Marked.GenealogySourceSections

public section
noncomputable section
open MeasureTheory Set
namespace SKUpper.Marked
open FourPapersCommon QuantitativePaper
open scoped BigOperators Classical

private theorem abs_integral_probability_le {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (F : Ω → ℝ)
    (B : ℝ) (hB : ∀ z, |F z| ≤ B) : |∫ z, F z ∂μ| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := F) (C := B)
    (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hB z)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h

private theorem graftValue_bound {D : Trial} (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} (G : Graft k) (P : SourceTest D k)
    (hprob : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree))
    (B : ℝ) (hB : 0 ≤ B) (hP : ∀ σ, |P σ| ≤ B) :
    |graftValue D ζ color G P| ≤ B*2 := by
  let _ := hprob
  unfold graftValue
  apply abs_integral_probability_le
  intro y
  dsimp only
  rw [mul_assoc, abs_mul]
  apply mul_le_mul (hP _) _ (abs_nonneg _) hB
  exact abs_sourcePairTest_le D color _ _ _

private theorem sourceRanked_bound {D : Trial} (ζ : SourceParameters) (color : Fin 2)
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H) (P : SourceTest D k)
    (hprob : ∀ (j : ℕ) (q : ℕ → Level) (T : FiniteTerminalGenealogy j),
      q 0 = 1 → Antitone q → q j = 0 → IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) q T))
    (B : ℝ) (hB : 0 ≤ B) (hP : ∀ σ, |P σ| ≤ B) :
    let F := rankedSourceTests D A ζ color P
    (∀ i b, |F.oldFresh i b| ≤ B*2) ∧ (∀ b c, |F.separate b c| ≤ B*2) ∧
      (∀ b, |F.same b| ≤ B*2) ∧ (∀ b w, |F.branch b w| ≤ B*2) ∧
      (∀ w, |F.independent w| ≤ B*2) := by
  have hG (G : Graft k) : |graftValue D ζ color G P| ≤ B*2 :=
    graftValue_bound ζ color G P (hprob _ _ _ G.schedule.2.1 G.schedule.1 G.schedule.2.2) B hB hP
  refine ⟨fun _ _ => hG _, fun _ _ => hG _, fun _ => hG _, fun _ _ => hG _, ?_⟩
  intro w
  let G := H.original
  let J := (A.independent w).original
  let _ := hprob _ _ G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hg : |originalTestValue D ζ G P| ≤ B := abs_integral_probability_le _ B (fun _ => hP _)
  have hj : |graftValue D ζ color (pairGraft J) (fun _ => 1)| ≤ 2 := by
    simpa only [one_mul] using graftValue_bound ζ color (pairGraft J) (fun _ => 1)
      (hprob _ _ J.tree J.schedule.2.1 J.schedule.1 J.schedule.2.2) 1 zero_le_one (fun _ => by simp)
  change |originalTestValue D ζ G P * graftValue D ζ color (pairGraft J) (fun _ => 1)| ≤ _
  rw [abs_mul]
  exact mul_le_mul hg hj (abs_nonneg _) hB

private theorem integrable_of_abs_bound {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {F : Ω → ℝ}
    (hF : AEStronglyMeasurable F μ) (B : ℝ) (hB : ∀ z, |F z| ≤ B) :
    Integrable F μ :=
  (integrable_const B).mono' hF (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hB z)

theorem rankedSourceIntegrable_of_sections {D : Trial} (K : Constants D.β) (tag : TrialClass)
    (hD : sourceTestDomain D K tag) (norm : RawNormalizationStatement)
    {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    (h : RankedSourceSections D H.skeleton (rankedSourceTests D A ζ color P)) :
    RankedSourceIntegrable D H.skeleton (rankedSourceTests D A ζ color P) := by
  let B := ∑ σ, |P σ|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hP (σ) : |P σ| ≤ B :=
    Finset.single_le_sum (f := fun s => |P s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
  obtain ⟨hb₁,hb₂,hb₃,hb₄,hb₅⟩ :=
    sourceRanked_bound ζ color A P (norm D K tag hD.2.1 hD.2.2 ζ).2 B hB hP
  obtain ⟨hm₁,hm₂,hm₃,hm₄,hm₅⟩ := h
  let _ := finite_addressRankMeasure D H.skeleton
  let _ := freeRanks_finite D
  refine ⟨fun i => integrable_of_abs_bound (hm₁ i) (B*2) (hb₁ i),
    integrable_of_abs_bound hm₂ (B*2) (fun a => hb₂ a.1 a.2),
    integrable_of_abs_bound hm₃ (B*2) ?_, integrable_of_abs_bound hm₄ (B*2) ?_,
    integrable_of_abs_bound hm₅ (B*2) hb₅⟩
  · intro a
    have nonneg := Paper.parisiCDF_nonneg D.profile.val (choiceAddress D H.skeleton a).2
    have leOne := Paper.parisiCDF_le_one D.profile.val (choiceAddress D H.skeleton a).2
    rw [abs_mul, abs_of_nonneg (show 0 ≤ cdf D (choiceAddress D H.skeleton a).2 from nonneg)]
    exact (mul_le_mul (show cdf D (choiceAddress D H.skeleton a).2 ≤ 1 from leOne)
      (hb₃ a) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · intro a
    split_ifs
    · exact hb₄ a.1 a.2
    · rw [abs_zero]
      positivity

theorem protectedMixedSourceInputs_of_charts (norm : RawNormalizationStatement)
    (charts : ChosenSourceChartsStatement) : ProtectedMixedSourceInputStatement := by
  intro D K tag hD
  obtain ⟨A,hA,hExterior⟩ := charts D K tag hD
  refine ⟨A, ?_, ?_⟩
  · intro k H hk
    obtain ⟨geom,hSections⟩ := hA k H hk
    exact ⟨geom,fun ζ color P =>
      rankedSourceIntegrable_of_sections K tag hD norm (A k H) ζ color P (hSections ζ color P)⟩
  · intro π Z w hw ζ moves hlen
    have he : w * protectedJet A Z (fun _ => 1) ζ moves = protectedJet A Z w ζ moves := by
      funext z
      simp only [Pi.mul_apply, protectedJet, one_mul]
    exact he ▸ hw.aestronglyMeasurable.mul (hExterior Z ζ moves hlen).aestronglyMeasurable

theorem sourceRealization_of_protectedInputs (inputs : ProtectedMixedSourceInputStatement) :
    SourceRealizationStatement := by
  intro D K tag hb hn hs k H hk
  obtain ⟨A,hA,_⟩ := inputs D K tag ⟨hb,hn,hs⟩
  exact ⟨A k H,hA k H hk⟩

end SKUpper.Marked
