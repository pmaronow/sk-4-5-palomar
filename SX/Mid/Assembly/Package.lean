module
public import SX.Mid.Assembly.Trial
public import SX.Mid.Assembly.Width
public import SX.Mid.Assembly.Band
public import SX.Mid.Assembly.Cone
public import SX.Mid.Assembly.Geometry

@[expose] public section

namespace SKSharp

section
variable (phys : MidPhysicalStatement) (release : MidReleaseStatement)
  (scales : MidScalesStatement) (moment : MidMomentStatement)
  (inflate : MidInflationStatement) (envelope : MidEnvelopeStatement)
  (keep : MidRestrictionStatement) (meanRange : MidMeanRangeStatement)
  (cells : MidRegularCellsStatement) (integrals : MidConeIntegralsStatement)
  (cost : MidConeCostStatement)
include phys release scales moment inflate envelope keep meanRange cells integrals cost

theorem midUniformGeometry_of_leaves : MidUniformGeometryStatement :=
  midUniformGeometry_of_parts
    (midPreparedTrial_of_parts
      (midNative_of_parts phys release scales)
      (midComparison_of_parts moment inflate envelope))
    (midGeneration_of_parts
      (midBand_of_parts keep meanRange cells)
      (midCone_of_parts integrals cost))

theorem midPreparation_of_leaves : MidPreparationStatement :=
  midPreparation_of_uniform
    (midUniformGeometry_of_leaves phys release scales moment inflate envelope
      keep meanRange cells integrals cost)

theorem midRows_of_leaves (long : LongStatement) : MidRowsStatement :=
  midRows_of_geometry long
    (midPreparation_of_leaves phys release scales moment inflate envelope
      keep meanRange cells integrals cost)

theorem mid_of_leaves (long : LongStatement) : MidStatement :=
  mid_of_rows
    (midRows_of_leaves phys release scales moment inflate envelope
      keep meanRange cells integrals cost long)

end
end SKSharp
