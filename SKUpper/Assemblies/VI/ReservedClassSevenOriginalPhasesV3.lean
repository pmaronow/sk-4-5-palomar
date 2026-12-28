module
public import SKUpper.Statements.VI.ReservedClassSevenOccupiedExhaustionV3

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper

theorem reservedClassSevenOccupiedOriginal_of_phasesV3
    {D : Trial} {π : Measure (Level × Level)} {i : ℕ} {C V a : ℝ}
    (cover : ReservedReceiverCoverV2 D π i C V a)
    (reference : ∀ᵐ z ∂π, ∀ (hz : z ∈ cover.exterior) (tied : Bool),
      componentClassValue D (if tied then z.2 else z.1) z.2 6 =
        componentClassValueWith D z.2 (cover.paired.appends tied ⟨z,hz⟩) (!tied) 6)
    (phases : ∀ᵐ z ∂π, ∀ tied : Bool,
      reservedClassSevenPairedOriginalPhaseV3 cover.paired tied z =
        ∑ key ∈ reservedClassSevenCoverKeysV3 cover, if key.tied = tied then
          ∫ w, reservedClassSevenOccupiedOriginalV3 cover.paired key (z,w)
            ∂Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s)
        else 0) :
    ∀ᵐ z ∂π, responseWeight D z * signedClassIntegrand D 6 z =
      ∑ key ∈ reservedClassSevenCoverKeysV3 cover,
        ∫ w, reservedClassSevenOccupiedOriginalV3 cover.paired key (z,w)
          ∂Measure.pi (fun _ : Fin key.rankCount => freeRanks D.s) := by
  have aeExterior : ∀ᵐ z ∂π, z ∈ cover.exterior := by
    have he := ae_restrict_mem (μ := π) cover.exteriorMeasurable
    rwa [cover.exteriorLaw] at he
  filter_upwards [aeExterior, reference, phases] with z hz hRef hPhase
  have hstrict := (cover.paired.ordered z hz).2.1
  have h₁ : z.1 ≠ z.2 := hstrict.ne.symm
  have h₁₁ : (6 : Fin 13) ≠ 11 := by decide
  have h₁₂ : (6 : Fin 13) ≠ 12 := by decide
  calc
    _ = reservedClassSevenPairedOriginalPhaseV3 cover.paired true z +
        reservedClassSevenPairedOriginalPhaseV3 cover.paired false z := by
      have ht := hRef hz true
      have hs := hRef hz false
      simp only [Bool.false_eq_true, ite_true, ite_false] at ht hs
      simp only [signedClassIntegrand, h₁, h₁₁, h₁₂, ite_false, ht, hs,
        reservedClassSevenPairedOriginalPhaseV3, dite_eq_left hz, Bool.false_eq_true,
        ite_true, ite_false, one_mul, neg_one_mul]
      ring
    _ = _ := by
      rw [hPhase true, hPhase false, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro key _
      cases key.tied <;> simp

end SKUpper
