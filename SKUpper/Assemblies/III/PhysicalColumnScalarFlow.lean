module
public import SKUpper.Statements.III.PhysicalColumnScalarFlow

@[expose] public section
namespace SKUpper

theorem physicalColumnScalarFlowProduct_of_deps :
    PhysicalColumnScalarForwardStatement →
    PhysicalColumnScalarBackwardJetsStatement →
    PhysicalColumnScalarGradientSquareStatement →
    PhysicalColumnScalarFlowProductStatement := by
  intro forward backwardJets gradientSquare
  exact ⟨forward, backwardJets, gradientSquare⟩

end SKUpper
