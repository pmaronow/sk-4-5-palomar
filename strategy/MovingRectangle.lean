module
public import MovingEnvelope

@[expose] public section

open MeasureTheory Set Filter
namespace SKSharp.Moving
noncomputable section

open SKUpper QuantitativePaper QuantitativeFollowup SKSharp.Path
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

open scoped Topology NNReal
variable {L : StieltjesFunction Level} {ν : Measure Level} [IsFiniteMeasure ν]
  {B : ℝ} {a f : Level → ℝ}

variable {R : StieltjesFunction Level} {μ : Measure Level} [IsFiniteMeasure μ]
  {g : Level → ℝ} {A : Level → Level → ℝ} {l r c d : Level}

structure Rectangle (L R : StieltjesFunction Level) (B : ℝ) (A : Level → Level → ℝ) : Prop where
  slice : ∀ y, Change L B (fun x => A x y)
  increment : ∀ y z, y ≤ z → Change L (B*(R z-R y)) (fun x => A x z-A x y)

theorem Rectangle.integrate (h : Rectangle L R B A) (hl : l ≤ r) (hf : Integrable f ν) :
    Change R (B * envelope L ν f l r)
      (fun y => ∫ x in Ioc l r, A x y*f x ∂ν) := by
  refine ⟨mul_nonneg (h.slice ⊥).pos (envelope_nonneg _ _ _ _ _),
    fun y => (h.slice y).interval_bound hl hf,?_⟩
  intro y z hyz
  have h₁ : IntegrableOn (fun x => A x z*f x) (Ioc l r) ν := ((h.slice z).int hf).integrableOn
  have h₂ : IntegrableOn (fun x => A x y*f x) (Ioc l r) ν := ((h.slice y).int hf).integrableOn
  rw [← integral_sub h₁ h₂]
  simp_rw [← sub_mul]
  exact ((h.increment y z hyz).interval_bound hl hf).trans_eq (mul_right_comm _ _ _)

theorem Rectangle.bound (h : Rectangle L R B A) (hl : l ≤ r) (hc : c ≤ d)
    (hf : Integrable f ν) (hg : Integrable g μ) :
    |∫ y in Ioc c d, (∫ x in Ioc l r, A x y*f x ∂ν)*g y ∂μ| ≤
      B * envelope L ν f l r * envelope R μ g c d :=
  (h.integrate hl hf).interval_bound hc hg

end
end SKSharp.Moving
