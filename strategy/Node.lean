module
public import Signed

@[expose] public section

open Multiset MeasureTheory
namespace SKSharp.Signed
noncomputable section

variable {T : Type} {L : SumFn T}

theorem FiniteSum.derivative (h : FiniteSum L) (f : ℝ → T → ℝ)
    (d : T → ℝ) (x : ℝ) (hd : ∀ a, HasDerivAt (fun t => f t a) (d a) x) :
    HasDerivAt (fun t => L (f t)) (L d) x := by
  induction h with
  | point a => exact hd a
  | scale r _ ih => exact ih.const_mul r
  | plus _ _ ih ik => exact ih.add ik

theorem FiniteSum.integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (h : FiniteSum L) (f : Ω → T → ℝ) (hi : ∀ a, Integrable (fun z => f z a) μ) :
    Integrable (fun z => L (f z)) μ ∧
      ∫ z, L (f z) ∂μ = L (fun a => ∫ z, f z a ∂μ) := by
  induction h with
  | point a => exact ⟨hi a,rfl⟩
  | scale r _ ih =>
    exact ⟨ih.1.const_mul r, (integral_const_mul r _).trans (congrArg (r * ·) ih.2)⟩
  | plus _ _ ih ik =>
    exact ⟨ih.1.add ik.1, (integral_add ih.1 ik.1).trans (congrArg₂ (·+·) ih.2 ik.2)⟩

def node (U : ℝ) (H : T → ℝ) (v u : ℝ) (A : Multiset T) :=
  Real.exp ((u - A.card * v) * U) * (A.map H).prod

lemma node_empty (U : ℝ) (H : T → ℝ) (v u : ℝ) :
    node U H v u 0 = Real.exp (u*U) := by simp [node]

lemma node_cons (U : ℝ) (H : T → ℝ) (v u : ℝ) (b : T) (A : Multiset T) :
    node U H v u (b ::ₘ A) = H b * node U H v (u-v) A := by
  simp only [node,card_cons,Nat.cast_add,Nat.cast_one,map_cons,prod_cons]
  rw [show u - (A.card + 1 : ℝ) * v = u-v-A.card*v by ring]
  ring

theorem node_derivative {U : ℝ → ℝ} {H : ℝ → T → ℝ} {D : T → SumFn T} {K : SumFn T}
    {t v : ℝ} (hD : ∀ b, FiniteSum (D b)) (hK : FiniteSum K)
    (hu : HasDerivAt U (Real.exp (-v * U t) * K (H t)) t)
    (hh : ∀ b, HasDerivAt (fun z => H z b) (D b (H t)) t)
    (A : Multiset T) (u : ℝ) :
    HasDerivAt (fun z => node (U z) (H z) v u A)
      (liftNode D K v A u (node (U t) (H t) v u)) t := by
  induction A using Multiset.induction_on generalizing u with
  | empty =>
    simp only [node_empty]
    change HasDerivAt _ (u * K (fun b => node (U t) (H t) v u (b ::ₘ 0))) _
    simp only [node_cons,node_empty]
    rw [show (fun b => H t b * Real.exp ((u-v)*U t)) =
        (fun b => Real.exp ((u-v)*U t) * H t b) by funext b; ring, hK.mul]
    convert (hu.const_mul u).exp using 1
    rw [show (u-v)*U t = u*U t + -v*U t by ring,Real.exp_add]
    ring
  | cons b A ih =>
    rw [lift_cons]
    simp only [node_cons]
    have hL := finite_lift D K v A (u-v) hD hK
    rw [hL.mul,show (fun c => H t c * node (U t) (H t) v (u-v) A) =
      (fun c => node (U t) (H t) v (u-v) A * H t c) by funext c; ring,(hD b).mul]
    convert (hh b).mul (ih (u-v)) using 1
    ring

theorem heat_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : ℝ → ℝ} {x : ℝ} (h : FiniteSum L) (f : Ω → T → ℝ)
    (hi : ∀ a, Integrable (fun z => f z a) μ)
    (heat : HasDerivAt G (∫ z, L (f z) ∂μ) x) :
    HasDerivAt G (L (fun a => ∫ z, f z a ∂μ)) x := by
  rw [← (h.integral f hi).2]
  exact heat

end
end SKSharp.Signed
