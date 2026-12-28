module
public import WeakClock
public import SitesPower
public import SitesDelta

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

abbrev weightedDelta (a : Fin 4 → O) (x y : O) (g w : ℝ) (m : ℕ) :=
  withSide (n := n) a x y (overlapPower g w m)

lemma weight_invariant (a : Fin 4 → O) (x y : O) (g w : ℝ) (m : ℕ) :
    Invariant (weightedDelta (n := n) a x y g w m) := by
  intro π z
  simp only [weightedDelta,withSide,overlapPower,delta,overlap_eq]

lemma weight_cast (hN : D.N=n+1) (a : Fin 4 → O) (x y : O) (q : Level) (w : ℝ) (m : ℕ) :
    Casts D hN (weightedDelta a x y (expectedSelfOverlap D q) w m) (withSide a x y (localPower D q w m)) := by
  intro z
  simp only [weightedDelta,withSide,overlapPower,localPower,delta,Function.comp_apply,overlap_cast]

def weightPrice (n : ℕ) (β w : ℝ) (m : ℕ) := 2*powerLoss m (siteStep n w) + spinPrice n β

lemma weightPrice_nonneg (β : ℝ) {w : ℝ} (hw : 0<w) (m : ℕ) : 0 ≤ weightPrice n β w m := by
  unfold weightPrice powerLoss siteStep spinPrice
  positivity

theorem weight_error (a : Fin 4 → O) (x y : O) (g : ℝ)
    {w : ℝ} (hw : 0<w) (he : siteStep n w ≤ 1) (m : ℕ) (z : O → Configuration (n+1)) :
    errorTest Q (weightedDelta a x y g w m) (weightedDelta a x y g w m) z ≤
      weightPrice n Q.beta w m * (1 + onSide x y g w m z) := by
  let H := onSide x y g w m (SKRow.restConfiguration ∘ z)
  let G := onSide x y g w m z
  have hg : 0 ≤ G := pow_nonneg (abs_nonneg _) _
  have hd : |H-G| ≤ powerLoss m (siteStep n w)*(1+G) :=
    overlapPower_diff Q.n_pos (z x) (z y) g hw he m
  refine (side_error Q a z H G hg).trans ?_
  change |H-G| * 2 + G * spinPrice n Q.beta ≤ (2*powerLoss m (siteStep n w)+spinPrice n Q.beta)*(1+G)
  linarith only [hd,spinPrice_nonneg Q]

variable [Fintype O]

theorem weighted_cost (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hN : D.N=n+1) (a : Fin 4 → O) (ha : Function.Injective a) (hxy : x≠y)
    (p q : Level) (ht : (sideTree a x y p q).labels = (emptyNames O).val)
    {w : ℝ} (hw : 0<w) (he : siteStep n w ≤ 1) (m : ℕ) :
    siteError (ofTrial D hn hρ clock) D.profile.val
        (weightedDelta a x y (expectedSelfOverlap D q) w m)
        (weightedDelta a x y (expectedSelfOverlap D q) w m) (sideTree a x y p q) ≤
      weightPrice n D.β w m * (1 + replicaMoment D q w m) := by
  let Q := ofTrial D hn hρ clock
  let T := sideTree a x y p q
  let H := onSide (n:=n+1) x y (expectedSelfOverlap D q) w m
  refine (original_mono Q D.profile.val T (G := fun z => weightPrice n D.β w m * (1+H z))
    (weight_error Q a x y _ hw he m)).trans_eq ?_
  rw [original_affine]
  exact congrArg (fun u => weightPrice n D.β w m * (1+u))
    (original_side D hn hρ clock hN a ha hxy p q ht w m)

end
end SKSharp.Heat.Sites
