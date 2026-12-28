module
public import SKUpper.Assemblies.III.PairedSignedPartition
public import SKUpper.Definitions.Local.VI.ReservedPairedPhaseExhaustionV3

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Classical

namespace SKUpper

def ReservedPairedAppendsV3.ofSelection {D : Trial} {exterior : Set (Level × Level)}
    (selection : ProtectedReuseSelectionV2 D)
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1) :
    ReservedPairedAppendsV3 D exterior where
  ordered := ordered
  strict z :=
    let h := ordered z z.property
    (selection z.1.1 z.1.2 h.1 h.2.1 h.2.2).strict
  tied z :=
    let h := ordered z z.property
    (selection z.1.1 z.1.2 h.1 h.2.1 h.2.2).tied
  collapse z :=
    let h := ordered z z.property
    (selection z.1.1 z.1.2 h.1 h.2.1 h.2.2).collapse
  spin_eq z :=
    let h := ordered z z.property
    (selection z.1.1 z.1.2 h.1 h.2.1 h.2.2).keepsOriginal

theorem reservedPairedReplacementPhaseV3_ofSelection {D : Trial} {exterior : Set (Level × Level)}
    (selection : ProtectedReuseSelectionV2 D)
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (a : ℝ) (rawError tied : Bool) (z : Level × Level) (hz : z ∈ exterior) :
    reservedPairedReplacementPhaseV3 (ReservedPairedAppendsV3.ofSelection selection ordered)
      a rawError tied z =
    (if tied then 1 else -1) * responseWeight D z *
      protectedReuseOnV2 selection (fun A =>
        reservedReplacementWith D z.2 a (if tied then A.tied.val else A.strict.val) rawError) z.1 z.2 := by
  simp only [reservedPairedReplacementPhaseV3, protectedReuseOnV2, dite_eq_left hz, dite_eq_left (ordered z hz),
    ReservedPairedAppendsV3.appends, ReservedPairedAppendsV3.ofSelection]

theorem pairedSignedClassV2_eq_reservedAppends_ofSelection {D : Trial}
    {π : Measure (Level × Level)} {exterior : Set (Level × Level)}
    (selection : ProtectedReuseSelectionV2 D)
    (ordered : ∀ z ∈ exterior, 0 < z.2 ∧ z.2 < z.1 ∧ z.1 < 1)
    (hExterior : MeasurableSet exterior) (hπ : π.restrict exterior = π)
    (c : Fin 13) (hcross : c ≠ 11) (hmatch : c ≠ 12) :
    (fun z => responseWeight D z * pairedSignedClassV2 selection c z) =ᵐ[π]
      fun z => if hz : z ∈ exterior then
        let P := ReservedPairedAppendsV3.ofSelection selection ordered
        responseWeight D z *
          (componentClassValueWith D z.2 (P.appends true ⟨z, hz⟩) false c -
           componentClassValueWith D z.2 (P.appends false ⟨z, hz⟩) true c)
      else 0 := by
  have he := ae_restrict_mem (μ := π) hExterior
  rw [hπ] at he
  filter_upwards [he] with z hz
  simp only [pairedSignedClassV2, protectedReuseOnV2, dite_eq_left (ordered z hz), dite_eq_left hz,
    ProtectedReuseChoiceV2.signedClass, hcross, hmatch, ite_false,
    ReservedPairedAppendsV3.appends, ReservedPairedAppendsV3.ofSelection,
    Bool.false_eq_true, ite_true]

end SKUpper
