module
public import FlankPatch

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

variable {D : Trial} {a b : Level} {π σ : ProbabilityMeasure Level}
  {W B C : ℝ} {p n : ℕ}

variable {k : ℕ} {A H K E : ℝ} {q t : Level}

namespace Chain

theorem prices (d : Chain D W C) (hA : 0 ≤ A)
    (hk : ∀ i, d.K i ≤ K*2^i) (hh : ∀ i, d.H i ≤ H*2^i)
    (h : (1+((n:ℝ)+2)^2)*(4*(K*(H*E))) ≤ A*W)
    (he : ∀ i, MomentBound (law D) (n+2) (mass D (d.l (i+1)) (d.r (i+1)))
      (E*2^i*d.sizeAt (n+2) (i+2))) : d.Prices n A := by
  refine ⟨hA,fun i => ⟨_,he i,?_⟩⟩
  have h₁ := (d.before i).nonneg
  have h₂ := (d.before i).pos
  have h₃ := (he i).nonneg
  have h₄ := d.active.le.trans (d.lower (n+2) (i+2))
  have h₅ := mul_le_mul (hk i) (hh i) h₂ (h₁.trans (hk i))
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₅ h₃)
    (by positivity : 0 ≤ (1+((n:ℝ)+2)^2)*4)
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h
    (by positivity : 0 ≤ (8:ℝ)^i)) h₄
  rw [show (8:ℝ)^i = (2^i)^3 by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num] at hc ⊢
  linarith only [hc,hm]

theorem Prices.patch {d : Chain D W C} (h : d.Prices n A) (i : ℕ)
    (hq : q ∈ Icc (d.l i) (d.r i)) (ht : t ∈ Icc (d.l i) (d.r i)) (hqt : q < t)
    (hk : 2 ≤ k) (hp : 2*k ≤ n+2) (hb : 0 < B)
    (hw : C*W+6*bound W C A i ≤ B) (hR : 2*riskRadius D q t k ≤ B) :
    Patch D q t k B :=
  (d.frame i).patch hq ht hqt hk ((h.local i).1.lower hp) ((h.local i).2.lower hp) hb hw hR

theorem Prices.endpoint {d : Chain D W C} (h : d.Prices n A) (i : ℕ)
    (hq : q ∈ Icc (d.l i) (d.r i)) (ht : t ∈ Icc (d.l i) (d.r i)) (hqt : q < t)
    (hk : 2 ≤ k) (hp : 2*k ≤ n+2) (hb : 0 < B)
    (hw : C*W+6*bound W C A i ≤ B) (hR : 2*riskRadius D q t k ≤ B) (w : ℝ) :
    MomentBound (law D) k (fun ω => Y D q ω / w) (|w⁻¹| * (36*B)) ∧
    replicaMoment D q w k ≤ (|w⁻¹| * (36*B))^k :=
  let e := h.patch i hq ht hqt hk hp hb hw hR
  ⟨e.score w,e.replica w⟩

end Chain

end
end SKSharp.Flank
