module
public import SKUpper.Route.TaylorProtectedExterior
public import SKUpper.Route.RestorationNativeConsumer

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper.Route

theorem singleQuadratic_on_taylorDomain {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {j : ℕ} {d : ℝ} {π : Measure (Level × Level)}
    (priced : TaylorPriceDomain D .oneOriginal j d π) (t : ℝ) :
    AEStronglyMeasurable (fun z => activeQuadratic D .oneOriginal z.1 z.2 t) π := by
  have emb := MeasurableEmbedding.subtype_coe (measurableSet_Ioo (a := (0 : Level)) (b := 1))
  obtain ⟨f,hf,he⟩ := emb.exists_measurable_extend (RestorationNative.singleQuadratic_measurable dom t)
    (fun _ => ⟨(0 : ℝ)⟩)
  refine (hf.comp measurable_fst).aestronglyMeasurable.congr (priced.2.1.mono ?_)
  intro z h
  rcases (show prescribedOriginal D z.1 ∧ z.1 = z.2 from h) with ⟨hInterior,hdiag⟩
  have h₀ : (0 : Level) < z.1 := hInterior.1.1
  have h₁ : z.1 < (1 : Level) := hInterior.1.2
  exact (congrFun he ⟨z.1,h₀,h₁⟩).trans (congrArg (fun v => activeQuadratic D .oneOriginal z.1 v t) hdiag)

theorem quadraticEndpoint_on_taylorDomain (D : Trial) (K : Constants D.β) (trial : TrialClass)
    (domain : sourceTestDomain D K trial) (tag : MarkedTest) (j : ℕ) (d : ℝ) (π : Measure (Level × Level))
    (priced : TaylorPriceDomain D tag j d π) :
    AEStronglyMeasurable (fun z => activeQuadratic D tag z.1 z.2 1) π := by
  cases tag with
  | oneOriginal => exact singleQuadratic_on_taylorDomain domain priced 1
  | protectedPair => exact protectedQuadratic_on_taylorDomain domain priced

theorem restoredTaylorEndpoint_from_cubicSections
    (cubic : TaylorThirdEndpointSectionsV2Statement) : TaylorRestoredEndpointSectionsV2Statement :=
  taylorRestoredEndpointSections_of_quadratic_and_cubicV2 cubic quadraticEndpoint_on_taylorDomain

end SKUpper.Route
