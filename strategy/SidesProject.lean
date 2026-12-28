module
public import SidesWeighted

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {D : Trial} {a b t q : Level} {n k : ℕ} {B C w : ℝ} {H : Point D → ℝ}

open Flank
variable {l r : Level} {π σ : ProbabilityMeasure Level} {W A : ℝ}

open Moving Energy
variable {T : Type*} [MeasurableSpace T] {χ : Measure T} [IsFiniteMeasure χ]
  {p : T → Level} {L v : ℝ} {U : Point D → ℝ} {F : T → Point D → ℝ}

lemma project_peak (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (hu : MomentBound (law D) 2 U B) (hr : ∀ ω, U ω ∈ Icc (0:ℝ) C) :
    ∃ G, MomentBound (law D) 2 G (2*B) ∧ (∀ ω, G ω ∈ Icc (0:ℝ) C) ∧
      ∀ q : Level, (law D)[U|past D q] ≤ᵐ[law D] G := by
  let g (q) := (law D)[U|past D q]
  let f (q : Level) := fun ω => max 0 (min C (g q ω))
  have hc : 0 ≤ C :=
    le_trans (by simp) (integral_mono (μ := law D) (integrable_const 0)
      (integrable_const C) (fun ω => (hr ω).1.trans (hr ω).2) |>.trans_eq (by simp))
  have hf (q) : Measurable[past D q] (f q) :=
    measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)
  have hb (q) (ω) : f q ω ∈ Icc (0:ℝ) C :=
    ⟨le_max_left _ _,max_le hc (min_le_left _ _)⟩
  have he (q) : f q =ᵐ[law D] g q := by
    have h₁ : 0 ≤ᵐ[law D] g q := condExp_nonneg (.of_forall fun ω => (hr ω).1)
    have h₂ : g q ≤ᵐ[law D] (fun _ => C) := by
      have ha := condExp_mono (m := past D q) (hu.bounded.integrable le_top)
        (integrable_const C) (.of_forall fun ω => (hr ω).2)
      rw [condExp_of_stronglyMeasurable (pastLe hN ht _) stronglyMeasurable_const
        (integrable_const C)] at ha
      exact ha
    filter_upwards [h₁,h₂] with ω h h'
    exact (congrArg (max (0:ℝ)) (min_eq_right h')).trans (max_eq_right h)
  have hd (q) : Tested (law D) (past D q) (f q) U := by
    intro V hm hv _
    rw [Delay.pull (pastLe hN ht q) hm.stronglyMeasurable hv hu.bounded]
    exact (integral_congr_ae ((he q).mono fun ω hω => congrArg (V ω * ·) hω)).le
  obtain ⟨G,hG,hg,hp⟩ := maximal_ae (n := 0) (pastMono D)
    (pastLe hN ht) hf hb hu hd
  exact ⟨G,hG,hg,fun q => (he q).symm.le.trans (hp q)⟩

def projected (D : Trial) (a : Level) (w : ℝ) (n : ℕ) (F : Point D → ℝ) : Prop :=
  F =ᵐ[law D] sidePair D a w n ∨
    ∃ q : Level, F =ᵐ[law D] (law D)[sidePair D a w n|past D q]

lemma projected.cut (hN : 2 ≤ D.N) (ht : 0 < D.ρ)
    (h : projected D a w n H) : ∃ q : Level, H =ᵐ[law D] (law D)[sidePair D a w n|past D q] := by
  rcases h with h|h
  · refine ⟨a,h.trans (.of_eq ?_)⟩
    exact (condExp_of_stronglyMeasurable (pastLe hN ht a)
      (side_known hN ht a w n).stronglyMeasurable
      (Integrable.of_bound ((side_known hN ht a w n).mono (pastLe hN ht a) le_rfl).aestronglyMeasurable
        ((2/|w|)^n) (.of_forall fun ω => (Real.norm_of_nonneg (sidePair_nonneg D _ _ _ ω)).trans_le
          (sidePair_bound D _ _ _ ω)))).symm
  exact h

end
end SKSharp.Sides
