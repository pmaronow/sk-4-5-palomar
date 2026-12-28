module
public import WeakClock
public import SitesCenter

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

def linearResponse (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ) (T : CompactTree (Name O)) (i : ℕ) :=
  T.run (.ofFree D.s (freeMeasure D)) 0 [mark i false,mark i true]
    (fun U => if U.shareLeaf (mark i false) (mark i true) then 0 else
      scalarFactor Q D.profile.val L {i} U * response D ht G i U)

theorem restored_empty (w : CompactWeights) (G : (O → Configuration (n+1)) → ℝ)
    (L : (O → Bool) → ℝ) (T : CompactTree (Name O)) :
    restoredCoefficient Q μ w G L T ∅ = Q.m μ L true ∅ T * original Q μ G T := by
  simp only [restoredCoefficient,tags,Finset.toList_empty,List.flatMap_nil,CompactTree.run,
    scalarFactor,cumulant_empty,restored,original,endpointValue,compactRestPart,Finset.prod_empty,mul_one]

local instance : DecidableEq (Name O) := Classical.decEq _
variable [Fintype O]

theorem restored_response [Nonempty O] (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1) (hν : ∀ q, freeMeasure D {q} = 0)
    (G : (O → Configuration (n+1)) → ℝ) (G' : (O → Configuration D.N) → ℝ)
    (hG : Casts D hN G G') (L : (O → Bool) → ℝ)
    (T : CompactTree (Name O)) (ht : T.labels = (emptyNames O).val) (ho : T.orderedForks)
    (hz : original (ofTrial D hn hρ clock) D.profile.val G T = 0) (i : ℕ) :
    let Q := ofTrial D hn hρ clock
    restoredCoefficient Q D.profile.val (.ofFree D.s (freeMeasure D)) G L T {i} =
      Q.alpha/2 * linearResponse D hρ.1 Q G' L T i := by
  intro Q
  have hl : tags (marks (O := O)) {i} = [mark i false,mark i true] := by simp [tags,marks]
  unfold restoredCoefficient linearResponse
  rw [← hl,← run_mul]
  apply run_congr _ (avoids_old {i}) 0 T ho
  intro U hu he hU
  rw [ht,tags_labels] at hU
  have hZ : original Q D.profile.val G U = 0 :=
    (original_marginal Q D.profile.val D.profile.property hν G ht ho hu he hU).trans hz
  rw [restored_one D hn hρ clock hN G G' hG U hu hZ i]
  split <;> ring

end
end SKSharp.Heat.Sites
