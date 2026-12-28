module
public import WeakClock
public import SitesSquarePath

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

variable (a : Fin 4 → O) (T : CompactTree (Name O)) (H : (O → Configuration n) → ℝ)
local instance : DecidableEq (Name O) := Classical.decEq _

variable (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)

open SKSharp.Moving

include hN in
theorem unweighted_square (ha : Function.Injective a) (p : Level) :
    (ofTrial D hn hρ clock).originalThermal D.profile.val (fun _ => 1)
      (delta a) (starTree a p) ≤
      4*(squareCost D p (fun _ => 1) + squareOffset n) := by
  have h := thermal_le (ofTrial D hn hρ clock) D.profile.val a (starTree a p) (fun _ => 1)
    (fun _ => 1) (fun _ => zero_le_one) (fun _ => le_rfl)
  simp only [one_mul,original_one,mul_one] at h
  rw [star_square D a hn hN hρ clock ha] at h
  exact h.trans_eq (by ring)

def firstFactor (n : ℕ) (w : ℝ) (m : ℕ) := 4*(1+powerLoss m (siteStep n w))

lemma firstFactor_nonneg {w : ℝ} (hw : 0<w) (m : ℕ) : 0 ≤ firstFactor n w m := by
  unfold firstFactor powerLoss siteStep
  positivity

variable [Fintype O]

include hN in
theorem weighted_square (ha : Function.Injective a) (hxy : x ≠ y)
    (p q : Level) (hl : (sideTree a x y p q).labels = (emptyNames O).val)
    {w : ℝ} (hw : 0<w) (he : siteStep n w ≤ 1) (m : ℕ) :
    let Q := ofTrial D hn hρ clock
    let H := onSide (n:=n) x y (expectedSelfOverlap D q) w m
    let K := projectedSidePair D p q (localPower D q w m)
    Q.originalThermal D.profile.val H (delta a) (sideTree a x y p q) ≤
      firstFactor n w m * (squareCost D p (fun _ => 1) + squareCost D p K +
        squareOffset n * (1 + replicaMoment D q w m)) := by
  intro Q H K
  let T := sideTree a x y p q
  let g := expectedSelfOverlap D q
  let R := onSide (n:=n+1) x y g w m
  let c := 1+powerLoss m (siteStep n w)
  let L (z : O → Configuration (n+1)) := (delta a z)^2
  have h := thermal_le Q D.profile.val a T H (fun z => c*(1+R z))
    (fun _ => pow_nonneg (abs_nonneg _) _) (power_upper Q x y g hw he m)
  have hp := side_square D a hn hN hρ clock ha hxy p q hl (fun _ => 1) (fun _ => 1)
    (fun _ => rfl)
  rw [project_one D (by omega) hρ.1] at hp
  simp only [one_mul] at hp
  have hc := side_square D a hn hN hρ clock ha hxy p q hl (overlapPower g w m)
    (localPower D q w m) (fun t => by simp only [overlapPower,localPower,overlap_cast,g])
  have hm := original_side D hn hρ clock hN a ha hxy p q hl w m
  have heq : (fun z => c*(1+R z)*(delta a z)^2) =
      (fun z => c*L z + c*(R z*L z)) := by funext z; unfold L; ring
  rw [heq,original_linear,original_affine] at h
  change original Q D.profile.val L T = _ at hp
  change original Q D.profile.val (fun z => R z*L z) T = squareCost D p K at hc
  change original Q D.profile.val R T = _ at hm
  rw [hp,hc,hm] at h
  exact h.trans_eq (by unfold firstFactor c; ring)

end
end SKSharp.Heat.Sites
