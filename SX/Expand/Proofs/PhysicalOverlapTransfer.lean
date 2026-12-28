module
public import SX.Expand.Statements.PhysicalSpine

namespace SKSharp.Expand.Proofs

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper

private theorem measPreserving_id_completion {Ω : Type} [m₀ : MeasurableSpace Ω] (P : Measure Ω) :
    @MeasurePreserving (NullMeasurableSpace Ω P) Ω NullMeasurableSpace.instMeasurableSpace m₀
      id P.completion P := by
  have hm : @Measurable (NullMeasurableSpace Ω P) Ω NullMeasurableSpace.instMeasurableSpace m₀ id :=
    fun A hA => by
      change NullMeasurableSet A P
      exact hA.nullMeasurableSet
  refine ⟨hm, ?_⟩
  refine @Measure.ext Ω m₀ _ _ ?_
  intro A hA
  rw [Measure.map_apply hm hA]
  rfl

private theorem pathPairRead_one (D : Trial) (p : Level) (ω : Sample D) :
    SKSharp.Heat.pathPairRead D p (fun _ => (1 : ℝ)) ω = 1 := by
  have key : ∀ x : SKSharp.Path.Point D, SKSharp.Heat.pathPairRead D p (fun _ => (1 : ℝ)) x = 1 := by
    intro x
    unfold SKSharp.Heat.pathPairRead
    rw [integral_const, probReal_univ, one_smul]
  exact key ω

private theorem pathPairRead_overlap_eq (D : Trial) (p : Level) (ω : Sample D) :
    SKSharp.Heat.pathPairRead D p (fun z => overlap D.N z.1 z.2) ω =
      SKSharp.Heat.pathPairRead D p (SKSharp.Heat.centeredDrawOverlap D p) ω +
        expectedSelfOverlap D p := by
  have key : ∀ x : SKSharp.Path.Point D,
      SKSharp.Heat.pathPairRead D p (fun z => overlap D.N z.1 z.2) x =
        SKSharp.Heat.pathPairRead D p (SKSharp.Heat.centeredDrawOverlap D p) x +
          expectedSelfOverlap D p := by
    intro x
    unfold SKSharp.Heat.pathPairRead SKSharp.Heat.centeredDrawOverlap
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul]
    ring
  exact key ω

public theorem PhysicalOverlapTransfer : SKSharp.ExpPhysOverlapTransferStatement := by
  intro D ht p H hH Y X hYi hXi B
  have hY1 : ∀ ω : Sample D, Y ω = H ω := fun ω => by
    simp only [Y, pathPairRead_one, mul_one]
  have hK : ∀ ω : Sample D, X ω - expectedSelfOverlap D p * Y ω =
      H ω * SKSharp.Heat.pathPairRead D p (SKSharp.Heat.centeredDrawOverlap D p) ω := by
    intro ω
    simp only [X, Y, pathPairRead_one, pathPairRead_overlap_eq]
    ring
  have hL : (fun ω : Sample D =>
      SKSharp.Heat.pathPairRead D p (SKSharp.Heat.centeredDrawOverlap D p) ω) =ᵐ[physicalLaw D]
        (fun ω : Sample D => centeredSelf D p ω) :=
    SKSharp.Heat.pathPairRead_centered D ht p
  have hXY : (fun ω : Sample D => X ω - expectedSelfOverlap D p * Y ω) =ᵐ[physicalLaw D]
      (fun ω : Sample D => H ω * centeredSelf D p ω) := by
    filter_upwards [hL] with ω hω
    show X ω - expectedSelfOverlap D p * Y ω = H ω * centeredSelf D p ω
    rw [hK ω, hω]
  have hHi : Integrable H (physicalLaw D) := hYi.congr (ae_of_all _ hY1)
  have hBi : Integrable (fun ω : Sample D => H ω * centeredSelf D p ω) (physicalLaw D) :=
    (hXi.sub (hYi.const_mul (expectedSelfOverlap D p))).congr hXY
  have hmp := measPreserving_id_completion (physicalLaw D)
  refine ⟨hmp.integrable_comp_of_integrable hHi, hmp.integrable_comp_of_integrable hBi, ?_, ?_⟩
  · calc (∫ ω, Y ω ∂physicalLaw D) = ∫ ω, H ω ∂physicalLaw D :=
          integral_congr_ae (ae_of_all _ hY1)
      _ = ∫ ω, H ω ∂(physicalLaw D).completion :=
          (SKSharp.Thermal.integralCompletion (physicalLaw D) hH).symm
  · obtain ⟨g, hg, hfg⟩ := hBi.aestronglyMeasurable
    calc (∫ ω, X ω ∂physicalLaw D) - expectedSelfOverlap D p * (∫ ω, Y ω ∂physicalLaw D)
        = ∫ ω, (X ω - expectedSelfOverlap D p * Y ω) ∂physicalLaw D := by
          rw [integral_sub hXi (hYi.const_mul _), integral_const_mul]
      _ = ∫ ω, H ω * centeredSelf D p ω ∂physicalLaw D := integral_congr_ae hXY
      _ = ∫ ω, g ω ∂physicalLaw D := integral_congr_ae hfg
      _ = ∫ ω, g ω ∂(physicalLaw D).completion :=
          (SKSharp.Thermal.integralCompletion (physicalLaw D) hg.measurable).symm
      _ = ∫ ω, H ω * centeredSelf D p ω ∂(physicalLaw D).completion :=
          integral_congr_ae hfg.symm

end SKSharp.Expand.Proofs
