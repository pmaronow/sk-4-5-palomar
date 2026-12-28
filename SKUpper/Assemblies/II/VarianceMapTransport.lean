module
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Statements.II.VarianceMapTransportParts

@[expose] public section
noncomputable section

namespace SKUpper

theorem varianceMapTransport_of_deps :
    VarianceMapTransportTrialInputsStatement →
    VarianceMapTransportAnchorExtensionStatement →
    VarianceMapTransportWholeProfileTransportStatement →
    VarianceMapTransportStatement := by
  intro hinputs hextend htransport D K tag hD
  have h := hinputs D K tag hD
  cases tag with
  | ordinary => exact hextend.2 D h.1 h.2
  | hard =>
    have hgeometry := hextend.1 D h.1
    exact ⟨hgeometry, htransport D hgeometry h.2⟩
  | middle =>
    have hgeometry := hextend.1 D h.1
    exact ⟨hgeometry, htransport D hgeometry h.2⟩

end SKUpper
