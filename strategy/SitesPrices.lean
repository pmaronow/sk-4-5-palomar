module
public import SitesSide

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

open scoped Nat

theorem scalarRate_le : Q.scalarRate ≤ Q.beta^2 := by
  have ha : Q.alpha ≤ Q.time*Q.beta^2 := by
    unfold CompactRow.alpha
    rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_nonneg Q.time_range.1.le (sq_nonneg Q.beta)]
  unfold CompactRow.scalarRate CompactRow.fieldRate
  linarith

theorem alpha_le : Q.alpha ≤ Q.beta^2 := by
  have h : Q.alpha ≤ Q.scalarRate := le_add_of_nonneg_left Q.fieldRate_pos.le
  exact h.trans (scalarRate_le Q)

def restorationFactor (β : ℝ) : ℝ := 3 + 3*8^2*(3*10^2*(16*(2*(1+2*β^2))))

lemma restorationFactor_nonneg (β : ℝ) : 0 ≤ restorationFactor β := by
  unfold restorationFactor
  positivity

lemma siteBudget_one (ν : Measure ClockLevel) (z : ℕ) (hz : z ≤ 8)
    (hm : Q.floor + ν.real univ = 1) {E : ℝ} (hE : 0 ≤ E) :
    siteBudget Q ν 1 z E ≤ restorationFactor Q.beta * E := by
  let K := 1+(‖Q.floor‖+ν.real univ)+ν.real univ
  have hK : 0 ≤ K := by unfold K; positivity
  have hk : K ≤ 3 := by
    unfold K
    rw [Real.norm_of_nonneg Q.floor_range.1.le,hm]
    linarith [Q.floor_range.1]
  have hz' : z+2 ≤ 10 := by omega
  have hR := restoreRate_ge Q
  have hr : restoreRate Q ≤ 1 + 2*Q.beta^2 := by
    unfold restoreRate
    linarith [scalarRate_le Q]
  have he : siteBudget Q ν 1 z E =
      E+(2*E + K*z^2*(K*((z+2:ℕ):ℝ)^2*(16*(2*restoreRate Q*E)))) := by
    unfold siteBudget siteAllowance markedLoss K
    norm_num [Finset.sum_range_succ,compactRunEnvelope]
  rw [he]
  calc
    _ ≤ E+(2*E + 3*8^2*(3*10^2*(16*(2*(1+2*Q.beta^2)*E)))) := by
      have hR₀ := zero_le_one.trans hR
      have hu : (z:ℝ) ≤ 8 := by exact_mod_cast hz
      have hv : ((z+2:ℕ):ℝ) ≤ 10 := by exact_mod_cast hz'
      gcongr
    _ = _ := by unfold restorationFactor; ring

theorem freeMass : D.s + (freeMeasure D).real univ = 1 := by
  rw [freeMeasure,measureReal_def,parisiFreeMeasure_univ,
    ENNReal.toReal_ofReal (by linarith [D.floorRange.2])]
  ring

lemma star_size (a : Fin 4 → O) (p : Level) : (starTree a p).size = 5 := rfl

lemma side_size (a : Fin 4 → O) (x y : O) (p q : Level) :
    (sideTree a x y p q).size ≤ 8 := by
  unfold sideTree chart
  split_ifs
  · exact le_rfl
  · exact le_rfl
  · exact (show 7 ≤ 8 by decide)

end
end SKSharp.Heat.Sites
