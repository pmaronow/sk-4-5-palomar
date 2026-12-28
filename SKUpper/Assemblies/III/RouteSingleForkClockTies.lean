module
public import SKUpper.Assemblies.III.RouteSingleForkFinalClock

@[expose] public section
noncomputable section
open Set

namespace SKUpper.Route
open Marked.NativeSchedule

theorem singleForkFinalClock_tied
    {D : Trial} {choices : SourceChoices D} (g : AllGeometry choices)
    (J : Marked.NativeSchedule.RowIndex choices singleForkFamily)
    (nonempty : J.occupied.Nonempty) (w v : ℝ × ℝ)
    (i j : Fin (J.secondCell.output.ref.vertices + 1))
    {c : Level}
    (moving : EqOn (fun q => (J.secondCell.output.history (singleForkFinalFiberAt J w v q)).skeleton.level i)
      Subtype.val (singleForkScheduledClockCell J w v))
    (fixed : EqOn (fun q => (J.secondCell.output.history (singleForkFinalFiberAt J w v q)).skeleton.level j)
      (fun _ => c) (singleForkScheduledClockCell J w v))
    (tie : ∃ q ∈ singleForkScheduledClockCell J w v, q.val = c) :
    (singleForkScheduledClockCell J w v).Subsingleton := by
  obtain ⟨q,hq,eq⟩ := tie
  have value (b : SingleForkExterior) (hb : b ∈ singleForkScheduledClockCell J w v) : b.val = c := by
    have h₁ := singleForkFinalVertex_comparison J w v g nonempty i j hq hb
    have h₂ := singleForkFinalVertex_comparison J w v g nonempty j i hq hb
    let level (a : SingleForkExterior) (k : Fin (J.secondCell.output.ref.vertices + 1)) :=
      (J.secondCell.output.history (singleForkFinalFiberAt J w v a)).skeleton.level k
    have m {a} (ha : a ∈ singleForkScheduledClockCell J w v) : level a i = a.val := moving ha
    have f {a} (ha : a ∈ singleForkScheduledClockCell J w v) : level a j = c := fixed ha
    change level q i ≤ level q j ↔ level b i ≤ level b j at h₁
    change level q j ≤ level q i ↔ level b j ≤ level b i at h₂
    rw [m hq, f hq, m hb, f hb, eq] at h₁ h₂
    exact le_antisymm (h₁.mp le_rfl) (h₂.mp le_rfl)
  exact fun a ha b hb => Subtype.ext ((value a ha).trans (value b hb).symm)

end SKUpper.Route
