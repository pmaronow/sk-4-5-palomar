module
public import SidesGram

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Sides
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

variable {ι Ω : Type*} [Fintype ι] {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {f g : ι → Ω → ℝ} {K : ι → ι → Ω → ℝ}

def pairForm (K : ι → ι → Ω → ℝ) (f : ι → Ω → ℝ) (ω : Ω) :=
  ∑ i, ∑ j, f i ω * f j ω * K i j ω

lemma pair_integral (hf : ∀ i, MemLp (f i) ⊤ P) (hk : ∀ i j, MemLp (K i j) ⊤ P) :
    (∫ ω, pairForm K f ω ∂P) = ∑ i, ∑ j, ∫ ω, f i ω*f j ω*K i j ω ∂P := by
  have hi (i j) : Integrable (fun ω => f i ω*f j ω*K i j ω) P :=
    (Delay.bounded_mul (Delay.bounded_mul (hf i) (hf j)) (hk i j)).integrable le_top
  unfold pairForm
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

theorem pair_growth (hm : m ≤ m₀)
    (hf : ∀ i, MemLp (f i) ⊤ P) (hg : ∀ i, MemLp (g i) ⊤ P)
    (hk : ∀ i j, MemLp (K i j) ⊤ P)
    (hK : ∀ i j, StronglyMeasurable[m] (K i j)) (hp : ∀ i, P[g i|m] =ᵐ[P] f i)
    (hF : ∀ i, StronglyMeasurable[m] (f i))
    (hs : ∀ ω, (Matrix.of fun i j => K i j ω).PosSemidef) :
    (∫ ω, pairForm K f ω ∂P) ≤ ∫ ω, pairForm K g ω ∂P := by
  let d := fun i ω => g i ω-f i ω
  have hd (i) : MemLp (d i) ⊤ P := (hg i).sub (hf i)
  have he : (∫ ω, pairForm K d ω ∂P) =
      (∫ ω, pairForm K g ω ∂P) - ∫ ω, pairForm K f ω ∂P := by
    rw [pair_integral hd hk,pair_integral hg hk,pair_integral hf hk,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      entry_mixed hm (hg i) (hg j) (hf i) (hf j) (hk i j) (hK i j) (hp i) (hp j) (hF i) (hF j)
  apply sub_nonneg.mp
  rw [← he]
  refine integral_nonneg fun ω => ?_
  have ha := (hs ω).dotProduct_mulVec_nonneg (fun i => d i ω)
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Matrix.of_apply,Finset.mul_sum] at ha
  exact ha.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)

end
end SKSharp.Sides
