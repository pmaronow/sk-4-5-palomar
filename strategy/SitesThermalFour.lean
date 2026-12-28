module
public import SitesFour
public import HeatL6FirstPrice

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

def sharedProduct (τ : FourSpins D) := fourForkTest D τ * overlap D.N τ.1.1 τ.1.2

lemma symm_overlap (u v : Configuration n) :
    overlap n u v = overlap n v u := by
  simp only [overlap, mul_comm (Paper.spinSign (u _))]

theorem shared_product (p : Level) (ω : Sample D) (g : ℝ) :
    conditionalFour D p (sharedProduct D) ω =
      conditionalFour D p (fun t => (overlap D.N t.1.1 t.1.2 - g) * fourForkTest D t) ω := by
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  let P := terminalKernel D p ω
  have h := fourSharedVariance P (overlap D.N) symm_overlap
  have e := (h 0).trans (h g).symm
  unfold conditionalFour sharedProduct fourForkTest
  simp only [Kernel.prod_apply]
  simpa only [P, sub_zero, mul_comm (overlap D.N _ _) (_-_)] using e

theorem four_zero (p : Level) (ω : Sample D) : conditionalFour D p (fourForkTest D) ω = 0 := by
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  have e := (shared_product D p ω 0).symm.trans (shared_product D p ω 1)
  unfold conditionalFour at e ⊢
  simp only [sub_zero,sub_mul,one_mul,integral_sub Integrable.of_finite Integrable.of_finite] at e
  exact (sub_eq_self.mp e.symm)

theorem shared_projected (ht : 0<D.ρ) (p : Level) :
    conditionalFour D p (sharedProduct D) =ᵐ[physicalLaw D]
      (physicalLaw D)[fun z => centeredScore D p z ^ 2 | brownianPast D p] := by
  filter_upwards [sharedLeafStatistic_conditional D ht p] with ω h
  exact (shared_product D p ω (expectedSelfOverlap D p)).trans h

end
end SKSharp.Heat.Sites
