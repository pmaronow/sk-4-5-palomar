module
public import SX.Long.Statements.Projection
public import SKUpper.Assemblies.II.DepartureProjectionV2
public import SKUpper.W.K_II_11_2V2_4cdcd1ca8319.Main

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set SKUpper

private theorem precision_pos_le_one (D : Trial) :
    0 < SKSharp.Long.precision D ∧ SKSharp.Long.precision D ≤ 1 := by
  unfold SKSharp.Long.precision
  constructor
  · positivity
  · apply inv_le_one_of_one_le₀
    exact one_le_pow₀ (by norm_num)

public theorem Chronology : SKSharp.Long.ChronologyStatement := by
  intro D i t hBud χ hList L f hTest F hF hBnd hAbs hMask w hw Z V hT
  have : IsFiniteMeasure χ := hList.finite
  obtain ⟨hUP, hPast⟩ := hF
  obtain ⟨hBm, -, -⟩ := hBnd
  obtain ⟨hZm, hZB, -, -, hVm, hVB, hVae⟩ := hT
  have hL : 0 ≤ 4 * L := by have := hTest.pos; linarith
  have hB : 0 ≤ 4 * L * χ.real univ := mul_nonneg hL measureReal_nonneg
  obtain ⟨hε0, hε1⟩ := precision_pos_le_one D
  have hVae' : ∀ q, V q =ᵐ[Path.law D] (Path.law D)[Z | F q] := fun q => by
    rw [hPast q]
    exact hVae q
  obtain ⟨G, hG, hEst⟩ :=
    SKUpper.W.K_II_11_2V2_4cdcd1ca8319.main departureGridChronologyV2
      SKSharp.LongList (Path.Point D) χ (Path.law D) F hUP
      (SKSharp.longCenteredTest D f) (SKSharp.Long.pinRadius D i t χ L) (4 * L)
      hBm hL hAbs hMask Z (4 * L * χ.real univ) (precision D) hZm hB hZB hε0 hε1
      V hVm hVB hVae'
  refine ⟨G, hG, ?_⟩
  obtain ⟨-, -, hW⟩ := hEst (atList w) hw
  obtain ⟨-, hbd⟩ := hW (fun _ => 1) 1 measurable_const
    (Filter.Eventually.of_forall fun _ => by norm_num)
  simp only [one_mul] at hbd
  unfold SKSharp.Long.bill
  exact hbd

end SKSharp.Long.Proofs
