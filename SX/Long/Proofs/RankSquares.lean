module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

open MeasureTheory Set SKUpper SKSharp.UpperFlank SKSharp.Long

private theorem slice_measurable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (F : α → β → γ) (hF : Measurable (Function.uncurry F)) (ω : β) :
    Measurable (fun a => F a ω) :=
  hF.comp (measurable_id.prodMk measurable_const)

public theorem RankSquares : SKSharp.Long.RankSquaresStatement := by
  intro hFresh D hMom hR b a hsq
  obtain ⟨-, -, hmap, hae, -⟩ := hR
  have hg : Measurable (fullFreeRank D) := fullFreeRank_measurable D
  have hm : Measurable (Function.uncurry (ranked D b)) := (hFresh D hMom b).2.2.1
  have hslice : ∀ ω, Measurable (fun r : ℝ => ranked D b r ω) := fun ω =>
    slice_measurable (ranked D b) hm ω
  unfold SKSharp.Long.Squares at hsq ⊢
  intro ι _ S hS
  obtain ⟨hSm, hSd⟩ := hS
  have hT : SKSharp.Long.Pieces (fun j => fullFreeRank D ⁻¹' S j) := by
    unfold SKSharp.Long.Pieces
    exact ⟨fun j => hg (hSm j), fun i j hij => (hSd hij).preimage _⟩
  have key : ∀ ω j, (∫ x in S j, ranked D b x ω ∂freeRanks D.s) =
      ∫ q in fullFreeRank D ⁻¹' S j, longFreshObservation D b q ω ∂freeMeasure D := by
    intro ω j
    have hae' : ∀ᵐ q ∂freeMeasure D,
        ranked D b (fullFreeRank D q) ω = longFreshObservation D b q ω := by
      filter_upwards [hae] with q hq
      simp only [ranked, hq]
    rw [← hmap, Measure.restrict_map hg (hSm j),
      integral_map hg.aemeasurable (hslice ω).aestronglyMeasurable]
    exact integral_congr_ae (ae_restrict_of_ae hae')
  have h := hsq ι (fun j => fullFreeRank D ⁻¹' S j) hT
  refine ⟨fun j => ?_, ?_⟩
  · simp only [key]
    exact h.1 j
  · simp only [key]
    exact h.2

end SKSharp.Long.Proofs
