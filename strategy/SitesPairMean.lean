module
public import WeakClock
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

theorem side_mean (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p q : Level) (w : ℝ) (m : ℕ) :
    (∫ z, rawSidePair D p q (localPower D q w m) z ∂physicalLaw D) = replicaMoment D q w m := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (SKUpper.oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  let H := localPower D q w m
  obtain ⟨r,hr⟩ := Sides.projected.cut hN ht (projectedSidePair_power D p q w m)
  have hp : rawSidePair D p q H =ᵐ[law D] projectedSidePair D p q H :=
    rawSidePair_projected D hN ht p q H
  have hi : Integrable (fun z : Branch D => H (z.1.2,z.2)) (branchLaw D q) :=
    (finiteObservable (branch_pair D) H).integrable le_top
  rw [← integral_measure_completion (physicalLaw D) _ (rawSidePair_measurable D p q H),
    integral_congr_ae (hp.trans hr),integral_condExp (pastLe hN ht r),
    integral_congr_ae (sidePair_cond hN ht q w m),integral_condExp (pastLe hN ht q)]
  exact (Measure.integral_compProd hi).symm.trans (branch_replica hN ht q H)

def overlapPower (g w : ℝ) (m : ℕ) (τ : Configuration n × Configuration n) :=
  |(overlap n τ.1 τ.2-g)/w|^m

def onSide (x y : O) (g w : ℝ) (m : ℕ) (z : O → Configuration n) :=
  overlapPower g w m (z x,z y)

variable [Fintype O]

theorem original_side (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hN : D.N=n+1) (a : Fin 4 → O) (ha : Function.Injective a) (hxy : x≠y)
    (p q : Level) (ht : (sideTree a x y p q).labels = (emptyNames O).val) (w : ℝ) (m : ℕ) :
    original (ofTrial D hn hρ clock) D.profile.val (onSide x y (expectedSelfOverlap D q) w m)
      (sideTree a x y p q) = replicaMoment D q w m := by
  have hC : Casts D hN (onSide x y (expectedSelfOverlap D q) w m)
      (fun z => localPower D q w m (z x,z y) * (1:ℝ)) := by
    intro z
    simp only [onSide,overlapPower,Function.comp_apply,overlap_cast,mul_one,localPower]
  refine (chart_read D hn hρ clock hN a ha hxy p q ht _ (localPower D q w m) (fun _ => 1) hC).trans ?_
  let _ : IsMarkovKernel (terminalKernel D p) := vectorConditionalTerminalSpinKernel_markov _ _ _ _ _ _
  simp only [conditionalFour,integral_const,probReal_univ,one_smul,mul_one]
  exact side_mean D (by omega) hρ.1 p q w m

end
end SKSharp.Heat.Sites
