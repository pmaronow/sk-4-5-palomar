module
public import MovingApplication
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {ι : Type*} [Fintype ι] {n : ℕ}

theorem gramPower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (hn : 0 < n) :
    (Matrix.of fun i j => ⟪v i,v j⟫_ℝ^n).PosSemidef := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp only [Nat.zero_add,pow_one]
      exact Matrix.posSemidef_gram ℝ v
    have he := (ih (by omega)).hadamard (Matrix.posSemidef_gram ℝ v)
    simp only [pow_succ]
    exact he

variable {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {f g a b K : Ω → ℝ}

lemma entry_mixed (hm : m ≤ m₀)
    (ha : MemLp a ⊤ P) (hb : MemLp b ⊤ P) (hf : MemLp f ⊤ P) (hg : MemLp g ⊤ P)
    (hk : MemLp K ⊤ P) (hK : StronglyMeasurable[m] K)
    (h₁ : P[a|m] =ᵐ[P] f) (h₂ : P[b|m] =ᵐ[P] g)
    (mf : StronglyMeasurable[m] f) (mg : StronglyMeasurable[m] g) :
    (∫ ω, (a ω-f ω) * (b ω-g ω) * K ω ∂P) =
      (∫ ω, a ω*b ω*K ω ∂P) - ∫ ω, f ω*g ω*K ω ∂P := by
  have h₃ : (∫ ω, f ω*K ω*b ω ∂P) = ∫ ω, f ω*K ω*g ω ∂P := by
    refine (Delay.pull hm (mf.mul hK) (hf.fun_mul hk) hb).trans ?_
    exact integral_congr_ae (h₂.mono fun ω he => congrArg (fun r => f ω*K ω*r) he)
  have h₄ : (∫ ω, g ω*K ω*a ω ∂P) = ∫ ω, g ω*K ω*f ω ∂P := by
    refine (Delay.pull hm (mg.mul hK) (hg.fun_mul hk) ha).trans ?_
    exact integral_congr_ae (h₁.mono fun ω he => congrArg (fun r => g ω*K ω*r) he)
  have h₅ : (fun ω => (a ω-f ω) * (b ω-g ω) * K ω) = fun ω =>
      a ω*b ω*K ω - f ω*K ω*b ω - g ω*K ω*a ω + f ω*g ω*K ω := by ext; ring
  have hi := (Delay.bounded_mul (Delay.bounded_mul ha hb) hk).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  have hj := (Delay.bounded_mul (Delay.bounded_mul hf hk) hb).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  have hl := (Delay.bounded_mul (Delay.bounded_mul hg hk) ha).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  have hu := (Delay.bounded_mul (Delay.bounded_mul hf hg) hk).integrable (show 1 ≤ (⊤:ENNReal) from le_top)
  rw [h₅]
  refine (integral_add' ((hi.sub hj).sub hl) hu).trans ?_
  rw [integral_sub' (hi.sub hj) hl,integral_sub' hi hj,h₃,h₄,show (fun ω => f ω*K ω*g ω) = (fun ω => f ω*g ω*K ω)
    by ext; ring,show (fun ω => g ω*K ω*f ω) = (fun ω => f ω*g ω*K ω) by ext; ring]
  ring

end
end SKSharp.Sides
