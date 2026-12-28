module
public import FlankMax
public import PathAverage

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

variable {Ω : Type*} {m l m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {F G L R : Ω → ℝ} {B C W : ℝ} {p : ℕ}

def cover (W : ℝ) (L R : Ω → ℝ) (ω : Ω) := W + |L ω| + |R ω|

lemma cover_bound (hp : 0 < p) (hW : 0 ≤ W) (hl : MomentBound P p L B)
    (hr : MomentBound P p R C) : MomentBound P p (cover W L R) (W+B+C) := by
  simpa only [abs_of_nonneg hW] using!
    (((MomentBound.const P p W).add hl.abs hp).add hr.abs hp)

lemma cover_cond (hm : m ≤ m₀) (hl : MemLp L ⊤ P) (hr : MemLp R ⊤ P) (W : ℝ) :
    ∀ᵐ ω ∂P, cover W P[L|m] P[R|m] ω ≤ P[cover W L R|m] ω := by
  have ha := (hl.abs.integrable (show 1 ≤ (⊤ : ENNReal) from le_top))
  have hb := (hr.abs.integrable (show 1 ≤ (⊤ : ENNReal) from le_top))
  have hL : ∀ᵐ ω ∂P, |P[L|m] ω| ≤ P[(fun z => |L z|)|m] ω := by
    simpa only [Real.norm_eq_abs] using! norm_condExp_le (μ := P) (m := m) L
  have hR : ∀ᵐ ω ∂P, |P[R|m] ω| ≤ P[(fun z => |R z|)|m] ω := by
    simpa only [Real.norm_eq_abs] using! norm_condExp_le (μ := P) (m := m) R
  filter_upwards [hL,hR,condExp_add ((integrable_const W).add ha) hb m,
    condExp_add (integrable_const W) ha m] with ω h₁ h₂ h₃ h₄
  change _ ≤ P[((fun _ => W) + |L| + |R|)|m] ω
  rw [h₃,Pi.add_apply,h₄,Pi.add_apply,condExp_const hm]
  exact add_le_add (add_le_add le_rfl h₁) h₂

lemma tested_of_cond (hm : m ≤ m₀) (hf : MemLp F ⊤ P) (hg : MemLp G ⊤ P)
    (h : ∀ᵐ ω ∂P, F ω ≤ P[G|m] ω) : Tested P m F G := by
  intro V hvm hv hn
  rw [Delay.pull hm hvm.stronglyMeasurable hv hg]
  exact integral_mono_ae ((Delay.bounded_mul hv hf).integrable le_top)
    ((Delay.bounded_mul hv (hg.condExp le_top)).integrable le_top)
    (h.mono fun ω hω => mul_le_mul_of_nonneg_left hω (hn ω))

lemma two_times (hm : m ≤ m₀) (hl : l ≤ m) (hg : MemLp G ⊤ P) :
    ∀ᵐ ω ∂P, 2*(P[G|m] ω + P[G|l] ω) =
      P[fun z => 2 * (G z + P[G|l] z)|m] ω := by
  have ht : MemLp P[G|l] ⊤ P := hg.condExp le_top
  have h : StronglyMeasurable[m] P[G|l] := stronglyMeasurable_condExp.mono hl
  filter_upwards [condExp_smul (2:ℝ) (G + P[G|l]) m (μ:=P),
    condExp_add (hg.integrable le_top) (ht.integrable le_top) m] with ω h₁ h₂
  rw [Pi.smul_apply,h₂,Pi.add_apply,condExp_of_stronglyMeasurable hm h (ht.integrable le_top)] at h₁
  exact h₁.symm

lemma two_times_bound (hp : 0 < p) (hg : MomentBound P p G B) :
    MomentBound P p (fun z => 2 * (G z + P[G|l] z)) (4*B) := by
  have h := (hg.add (hg.cond (m := l) hp) hp).scale 2
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2),show 2*(B+B) = 4*B by ring] at h
  exact h

end
end SKSharp.Flank
