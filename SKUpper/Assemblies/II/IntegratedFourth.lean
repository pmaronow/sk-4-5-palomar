module
public import SKUpper.Statements.II.IntegratedFourth

@[expose] public section
namespace SKUpper

theorem integratedFourth_of_deps :
    IntegratedFourthBandStatement → IntegratedFourthFullStatement →
    IntegratedFourthCreationStatement → IntegratedFourthOrdinaryWidthStatement →
    IntegratedFourthStatement :=
  fun band full creation width => ⟨band, full, creation, width⟩

end SKUpper
