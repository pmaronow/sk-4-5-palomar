module
public import MovingSum

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {F G Z : Ω → ℝ} {l r m : MeasurableSpace Ω} {Q : ℝ}

def Projected (P : Measure Ω) (F : Ω → ℝ) (l r m : MeasurableSpace Ω) (G : Ω → ℝ) : Prop :=
  G =ᵐ[P] F ∨ G =ᵐ[P] P[F|m] ∨ ∃ p, l ≤ p ∧ p ≤ r ∧ G =ᵐ[P] P[F|p]

lemma Projected.bounded (h : Projected P F l r m G)
    (hf : MemLp F ⊤ P) (hn : 0 ≤ᵐ[P] F) : MemLp G ⊤ P ∧ 0 ≤ᵐ[P] G := by
  rcases h with h|h|⟨p,_,_,h⟩
  · exact ⟨hf.ae_eq h.symm,hn.trans h.symm.le⟩
  · exact ⟨(hf.condExp le_top).ae_eq h.symm,(condExp_nonneg hn).trans h.symm.le⟩
  · exact ⟨(hf.condExp le_top).ae_eq h.symm,(condExp_nonneg hn).trans h.symm.le⟩

lemma Projected.covered (h : Projected P F l r m G) (d : Delay.Covers P Z F l r m Q) :
    Delay.markTest P Z G ≤ Q := by
  have he {K : Ω → ℝ} (hk : G =ᵐ[P] K) :
      Delay.markTest P Z G = Delay.markTest P Z K :=
    integral_congr_ae (hk.mono fun _ hh => congrArg (· * _) hh)
  rcases h with h|h|⟨p,hl,hr,h⟩
  · exact (he h).trans_le d.raw
  · exact (he h).trans_le d.still
  · exact (he h).trans_le (d.moving p hl hr)

end
end SKSharp.Moving
