module
public import MovingProduct

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {s : Finset ι} {n d : ℕ} {B : ℝ} {F : Ω → ℝ} {x : ι → Ω → ℝ} {g : ι → ℝ}

lemma square_average (hf : Integrable F P) {G : Ω → ℝ}
    (hg : Integrable G P) (h : ∀ᵐ ω ∂P, F ω^2 ≤ G ω) :
    (∫ ω, F ω ∂P)^2 ≤ ∫ ω, G ω ∂P := by
  let c := ∫ ω, F ω ∂P
  have h' : (∫ ω, (2*c)*F ω-c^2 ∂P) ≤ ∫ ω, G ω ∂P := by
    refine integral_mono_ae ((hf.const_mul _).sub (integrable_const _)) hg ?_
    filter_upwards [h] with ω hω
    linarith only [hω,sq_nonneg (F ω-c)]
  rw [integral_sub (hf.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul] at h'
  change 2*c*c-c^2 ≤ _ at h'
  exact (show c^2 = 2*c*c-c^2 by ring).trans_le h'

theorem average_product (hf : Integrable F P)
    (hd : ∀ᵐ ω ∂P, |F ω| ≤ B * ∏ i ∈ s, (1+|x i ω|)^d)
    (hx : ∀ i ∈ s, Integrable (fun ω => |x i ω|^n) P)
    (hg : ∀ i ∈ s, (∫ ω, |x i ω|^n ∂P) ≤ g i)
    (hn : 2*d*s.card ≤ n) :
    (∫ ω, F ω ∂P)^2 ≤ (B^2*2^n)*(1 + ∑ i ∈ s, g i) := by
  let S := fun ω => ∑ i ∈ s, |x i ω|^n
  have hs : Integrable S P := integrable_finsetSum s hx
  have hp := ((integrable_const (1:ℝ)).add hs).const_mul (B^2*2^n)
  refine (square_average hf hp ?_).trans ?_
  · filter_upwards [hd] with ω hω
    have hm := prod_moment_sq (fun i => x i ω) hn
    calc
      _ ≤ (B * ∏ i ∈ s, (1+|x i ω|)^d)^2 := by
        rw [← sq_abs (F ω)]
        exact pow_le_pow_left₀ (abs_nonneg _) hω 2
      _ = _ := mul_pow _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hm (sq_nonneg B)).trans_eq (mul_assoc _ _ _).symm
  · change (∫ ω, (B^2*2^n) * (1 + S ω) ∂P) ≤ _
    rw [integral_const_mul,integral_add (integrable_const _) hs,integral_const,
      probReal_univ,one_smul]
    unfold S
    rw [integral_finsetSum _ hx]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Finset.sum_le_sum hg)) (by positivity)

end
end SKSharp.Moving
