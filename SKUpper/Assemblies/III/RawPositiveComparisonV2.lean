module
public import SKUpper.Statements.III.RawPositiveComparisonV2

public section
namespace SKUpper

theorem rawPositiveComparisonV2_of_deps :
    RawPositiveComparisonStatement → PhysicalSourceEndpointStatement → RawPositiveComparisonV2Statement :=
  fun comparison endpoint => ⟨comparison, endpoint⟩

end SKUpper
