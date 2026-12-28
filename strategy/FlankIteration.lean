module
public import FlankRadius

@[expose] public section

open MeasureTheory Set ProbabilityTheory QuantitativePaper QuantitativeFollowup SKUpper
open scoped InnerProductSpace
namespace SKSharp.Flank
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

open SKSharp.Path

structure Chain (D : Trial) (W C : ℝ) where
  l : ℕ → Level
  r : ℕ → Level
  left : ℕ → ProbabilityMeasure Level
  right : ℕ → ProbabilityMeasure Level
  K : ℕ → ℝ
  H : ℕ → ℝ
  active : 0 < W
  frame : ∀ i, Frame D (l i) (r i) (left i) (right i) (C*W)
  before : ∀ i, DensityPair D (l (i+1)) (r (i+1)) (left i) (K i) (H i)
  after : ∀ i, DensityPair D (l (i+1)) (r (i+1)) (right i) (K i) (H i)

variable {D : Trial} {a b : Level} {π σ : ProbabilityMeasure Level}
  {W B C : ℝ} {p n : ℕ}

variable {A : ℝ}

namespace Chain
variable (d : Chain D W C)

def sizeAt (d : Chain D W C) (p i : ℕ) := radius D W p (d.l i) (d.r i)

lemma lower (d : Chain D W C) (p i : ℕ) : W ≤ d.sizeAt p i := le_radius _ _ _ _ _

lemma upper (d : Chain D W C) (hp : 0 < p) (i : ℕ) : d.sizeAt p i ≤ W+4+1 :=
  radius_upper (d.frame i).size (d.frame i).active (d.frame i).ordered hp W

theorem shrink (d : Chain D W C) (i : ℕ) {E : ℝ}
    (he : MomentBound (law D) (n+2) (mass D (d.l (i+1)) (d.r (i+1))) E) :
    d.sizeAt (n+2) i ≤ (1+10*C)*W +
      20 * deviation (4*(d.K i*(d.H i*E))) (n+1) := by
  have h := d.frame i
  have hl := ((d.before i).average h.size h.active he).lower (p := n+2) (by omega)
  have hr := ((d.after i).average h.size h.active he).lower (p := n+2) (by omega)
  unfold sizeAt radius
  have h₁ := (h.distance hl hr).norm (by omega)
  have h₂ := (h.deviation hl hr).norm (by omega)
  exact le_trans (add_le_add (add_le_add le_rfl h₁) h₂) (le_of_eq (by ring))

def factor (C A : ℝ) := 2*(1+10*C)^2 + 800*A

structure Prices (d : Chain D W C) (n : ℕ) (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  pay : ∀ i, ∃ E : ℝ,
    MomentBound (law D) (n+2) (mass D (d.l (i+1)) (d.r (i+1))) E ∧
      (1 + ((n:ℝ)+2)^2) * (4*(d.K i*(d.H i*E))) ≤ A*W*8^i*d.sizeAt (n+2) (i+2)

theorem Prices.step {d : Chain D W C} (h : d.Prices n A) (i : ℕ) :
    d.sizeAt (n+2) i ^ 2 ≤ factor C A*W*8^i*d.sizeAt (n+2) (i+2) := by
  obtain ⟨E,he,hE⟩ := h.pay i
  let U := deviation (4*(d.K i*(d.H i*E))) (n+1)
  let X := (1+10*C)*W
  have hW := d.active.le
  have hK := (d.before i).nonneg
  have hH := (d.before i).pos
  have hQ := he.nonneg
  have hu : U^2 ≤ A*W*8^i*d.sizeAt (n+2) (i+2) := by
    unfold U deviation
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rwa [show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
  have hx : W^2 ≤ W*8^i*d.sizeAt (n+2) (i+2) := by
    rw [sq]
    exact mul_le_mul (le_mul_of_one_le_right hW (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)))
      (d.lower _ _) hW (by positivity)
  calc
    _ ≤ (X + 20*U)^2 := pow_le_pow_left₀ (hW.trans (d.lower _ _)) (d.shrink i he) _
    _ ≤ 2*(1+10*C)^2*W^2 + 800*U^2 := by
      unfold X
      linarith only [sq_nonneg ((1+10*C)*W - 20*U)]
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*(1+10*C)^2)
      unfold factor
      linarith only [hm,hu]

def bound (W C A : ℝ) (i : ℕ) := factor C A*W*8^2*8^i

theorem Prices.close {d : Chain D W C} (h : d.Prices n A) (i : ℕ) :
    d.sizeAt (n+2) i ≤ bound W C A i := by
  have hW := d.active.le
  have hA := h.nonneg
  exact Power.windows (d := d.sizeAt (n+2)) (A := factor C A*W) (C := 8)
    (by unfold factor; positivity) (fun j => hW.trans (d.lower _ _))
    (d.upper (by omega)) (by norm_num) h.step i

theorem Prices.local {d : Chain D W C} (h : d.Prices n A) (i : ℕ) :
    MomentBound (law D) (n+2) (disp D (d.l i) (d.r i)) (bound W C A i) ∧
    MomentBound (law D) (n+2) (devPeak D (d.l i) (d.r i)) (bound W C A i) :=
  radius_bounds (d.frame i).size (d.frame i).active (d.frame i).ordered
    (by omega) d.active.le (h.close i)

end Chain

end
end SKSharp.Flank
