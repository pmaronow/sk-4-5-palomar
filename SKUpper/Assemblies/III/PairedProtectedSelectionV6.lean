module
public import SKUpper.Assemblies.III.PairedProtectedRawCornerV5
public import SKUpper.Marked.GenealogyProtected
public import SKUpper.MarkedAdapters.ProtectedSourceChoicesV2
import all SKUpper.Marked.GenealogyProtected
import all SKUpper.MarkedAdapters.ProtectedSourceChoicesV2

public section
noncomputable section

namespace SKUpper

def protectedReuseSelectionOfRealizedV6 (D : Trial) (source : SourceChoices D)
    (realized : RealizedSourceChoices D source) : ProtectedReuseSelectionV2 D :=
  fun _ _ hq hqp hp =>
    ⟨Marked.strictProtectedChoice D hq hqp hp source realized,
      Marked.tiedProtectedChoice D hq (hqp.trans hp) source realized,
      ProtectedGenealogy.collapse protectedLabels hq hqp hp,
      ProtectedGenealogy.collapse_spin protectedLabels hq hqp hp⟩

theorem protectedReuseSelectionOfRealizedV6_binds {D : Trial} {source : SourceChoices D}
    (realized : RealizedSourceChoices D source) (p q : Level)
    (hq : 0 < q) (hqp : q < p) (hp : p < 1) :
    let A := protectedReuseSelectionOfRealizedV6 D source realized p q hq hqp hp
    A.strict.val = Marked.connectedAppendsOfRealized A.strict.val.base (by decide) source realized ∧
    A.tied.val = Marked.connectedAppendsOfRealized A.tied.val.base (by decide) source realized := by
  exact ⟨rfl, rfl⟩

end SKUpper
