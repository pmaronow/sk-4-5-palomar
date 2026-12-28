module
public import WeakClock
public import SitesMixed

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal
variable {X : Type}

open SpinGlass.Targets CompactRow
variable {M : Finset X}

open Cavity MarkedNames SKRow.Schedule
variable {O : Type} (Q : CompactRow n) (μ : Paper.ParisiMeasure)

open Spine
variable (D : Trial)

open SKSharp.Path SKSharp.Energy
variable {x y : O} {p q : Level}

variable (ht : 0 < D.ρ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
  (i : ℕ) (T U : CompactTree (Name O))

variable (b : Fin 4 → O)
local instance : DecidableEq (Name O) := Classical.decEq _

variable (P : CompactForest FourNames) (H : PairSpin D → ℝ)

variable {Λ : Type} [MeasurableSpace Λ] [Fintype Λ] [MeasurableSingletonClass Λ]
  {Ω : Type} [MeasurableSpace Ω] {Γ : Type} [MeasurableSpace Γ] [Fintype Γ] [MeasurableSingletonClass Γ]
  (U₀ : Option Level) (t : Level)
open scoped InnerProductSpace ProbabilityTheory

open CompactTree
variable {k m l r d c v : Name O} {R : CompactForest (Name O)}

variable {b : Fin 4 → O} {i : ℕ} {ε : ℝ}
  (h : Oriented b i r m d k ε)

lemma twin_bound {a b c e P : ℝ} (ha : 0 ≤ a) (hb : |b-c| ≤ 4*P)
    (he : |e-c| ≤ 4*P) : |a/2 * ((b+e)/2) - a/2*c| ≤ 2*a*P := by
  rw [← mul_sub,abs_mul,abs_of_nonneg (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))]
  have h : |(b+e)/2-c| ≤ 4*P := by
    rw [abs_le] at hb he ⊢
    constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left h (div_nonneg ha (by norm_num : (0:ℝ) ≤ 2))).trans (le_of_eq (by ring))

theorem mixed_row [Fintype O] (hn : 0<n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ z, freeMeasure D {z} = 0)
    (hb : Function.Injective b) (hxy : x ≠ y) (hx : ∀ j, x ≠ b j) (hy : ∀ j, y ≠ b j)
    (hl : (sideTree b x y p q).labels = (emptyNames O).val)
    {w B : ℝ} (hw : 0<w) (he : siteStep n w ≤ 1) (j : ℕ)
    (hA : ∀ i, armEstimate D hρ.1 (ofTrial D hn hρ clock) b i x y p q w j B) :
    let Q := ofTrial D hn hρ clock
    let H := localPower D q w j
    |(∫ z, projectedSidePair D p q H z * covarianceForm D p (Path.x D p z) z ∂law D) -
        Q.alpha/2 * prefixRun D clock hρ.1 p q w j| ≤
      heatError D Q b (weightedDelta b x y (expectedSelfOverlap D q) w j) (sideTree b x y p q) +
      restorationFactor D.β * (weightPrice n D.β w j * (1 + replicaMoment D q w j)) +
      2*Q.alpha*mixedPrice D p q w j B := by
  intro Q H
  have hlp (i : ℕ) := linear_prefix D hn hN hρ clock hν hb hxy hx hy hl (hA i)
  have hsite := six_row D hn hρ clock hN hν b hb hxy p q hl hw he j
  refine (abs_sub_le _ (thermalComparison D hρ.1 Q (withSide b x y H) (b 0) (b 1) (sideTree b x y p q)) _).trans
    (add_le_add hsite ?_)
  exact twin_bound Q.alpha_pos.le (hlp 0) (hlp 1)

end
end SKSharp.Heat.Sites
