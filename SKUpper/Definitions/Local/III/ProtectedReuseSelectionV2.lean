module
public import SKUpper.Definitions.Local.III.ProtectedReuseChoiceV2

@[expose] public section
noncomputable section

namespace SKUpper

abbrev ProtectedReuseSelectionV2 (D : Trial) :=
  ∀ p q : Level, 0 < q → q < p → p < 1 → ProtectedReuseChoiceV2 D p q

def protectedReuseOnV2 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (pay : ∀ {p q : Level}, ProtectedReuseChoiceV2 D p q → ℝ) (p q : Level) : ℝ :=
  if h : 0 < q ∧ q < p ∧ p < 1 then pay (selection p q h.1 h.2.1 h.2.2) else 0

def pairedCrossingReuseDifferenceV2 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (p q : Level) (second : Bool) : ℝ :=
  protectedReuseOnV2 selection (fun choice => choice.crossing second) p q

def pairedFusionReuseDifferenceV2 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (p q : Level) : ℝ :=
  protectedReuseOnV2 selection ProtectedReuseChoiceV2.fusion p q

def pairedMatchedReuseDifferenceV2 {D : Trial} (selection : ProtectedReuseSelectionV2 D)
    (p q : Level) : ℝ :=
  protectedReuseOnV2 selection ProtectedReuseChoiceV2.matched p q

end SKUpper
