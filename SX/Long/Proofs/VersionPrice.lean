module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Filter Set SKUpper
open UpperFlank

private lemma average_ae_eq_of_versions {D : Trial} {χ : Measure LongList} [IsFiniteMeasure χ]
    {f : LongTest} {w : Option (LongList → Level)}
    {P P' : LongList → Path.Point D → ℝ}
    (hP : LongVersion D χ f w P) (hP' : LongVersion D χ f w P') :
    ∀ᵐ ω ∂Path.law D, average χ P ω = average χ P' ω := by
  obtain ⟨hPm, _, hPa⟩ := hP
  obtain ⟨hP'm, _, hP'a⟩ := hP'
  have hpt : ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, P z ω = P' z ω := by
    filter_upwards [hPa, hP'a] with z h1 h2
    exact h1.trans h2.symm
  have hmeas : MeasurableSet {q : LongList × Path.Point D | P q.1 q.2 = P' q.1 q.2} :=
    measurableSet_eq_fun hPm hP'm
  have hswap : ∀ᵐ ω ∂Path.law D, ∀ᵐ z ∂χ, P z ω = P' z ω :=
    (MeasureTheory.Measure.ae_ae_comm hmeas).1 hpt
  filter_upwards [hswap] with ω hω
  show ∫ z, P z ω ∂χ = ∫ z, P' z ω ∂χ
  exact integral_congr_ae hω

public theorem VersionPrice : SKSharp.Long.VersionPriceStatement := by
  unfold SKSharp.Long.VersionPriceStatement SKSharp.Long.Local
  intro D i t _ χ hL L f hT hA w hw P hP
  have hχfin : IsFiniteMeasure χ := hL.finite
  obtain ⟨P', hP', hS⟩ := hA χ hL L f hT w hw
  have hae := average_ae_eq_of_versions hP hP'
  have hsq : (fun ω => average χ P' ω ^ 2) =ᵐ[Path.law D]
      (fun ω => average χ P ω ^ 2) := by
    filter_upwards [hae] with ω hω
    simp only [hω]
  obtain ⟨hint, hle⟩ := hS
  refine ⟨hint.congr hsq, ?_⟩
  have heq : ∫ ω, average χ P ω ^ 2 ∂Path.law D =
      ∫ ω, average χ P' ω ^ 2 ∂Path.law D :=
    integral_congr_ae hsq.symm
  rw [heq]
  exact hle

end SKSharp.Long.Proofs
