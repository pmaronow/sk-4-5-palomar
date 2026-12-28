module
public import SKUpper.Statements.II.CommonRootWidthParts
public import SKUpper.Statements.II.VarianceMapTransportParts

@[expose] public section

namespace SKUpper

theorem commonRootWidthMeanSupport_of_deps :
    VarianceMapTransportTrialInputsStatement → CommonRootWidthMeanSupportStatement := by
  intro hinputs D K tag hD q hq
  have h := hinputs D K tag hD
  cases tag with
  | ordinary =>
    rw [h.2 q hq]
    linarith [q.property.1]
  | hard => exact (h.1.2.2.2.2.1 q hq).2.2.1
  | middle => exact (h.1.2.2.2.2.1 q hq).2.2.1

end SKUpper
