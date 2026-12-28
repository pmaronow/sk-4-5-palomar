module
public import SitesRestore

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

def scalarFactor (L : (O → Bool) → ℝ) (A : Labels) (T : CompactTree (Name O)) : ℝ :=
  cumulant (fun b U => Q.m μ L b U T) A

abbrev cumulantBound (A : Labels) : ℝ := 2 ^ (A.card+1)^2

lemma abs_scalarFactor (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (A : Labels)
    (T : CompactTree (Name O)) : |scalarFactor Q μ L A T| ≤ cumulantBound A := by
  simpa only [one_mul,scalarFactor,cumulantBound] using abs_cumulant_le (fun b U => Q.m μ L b U T) zero_le_one (A := A)
    (fun U _ => Q.abs_m μ L le_rfl hL true U T) (fun U _ => Q.abs_m μ L le_rfl hL false U T)

lemma scalar_admissible (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (A : Labels) :
    Admissible (scalarFactor Q μ L A) := by
  refine ⟨?_,cumulantBound A,by unfold cumulantBound; positivity,fun t => by
    rw [Real.norm_eq_abs]; exact abs_scalarFactor Q μ L hL A t⟩
  intro t
  apply cumulant_measurable (m := fun q b U => Q.m μ L b U (CompactShape.realize t q)) A
  intro b U _
  exact (Admissible.endpoint (μ.map Q.levelClock) Q.scalarModel Q.floor Q.levelClock
    Q.levelClock_mono Q.levelClock_zero Q.levelClock_continuous (scalarObservable L b U)
    (continuous_scalarObservable L b U) zero_le_one
    (fun _ _ σ => abs_lastPart L b U (fun x => readName _ σ x 0) le_rfl hL)).meas t

def restoredCoefficient (w : CompactWeights) (G : (O → Configuration (n+1)) → ℝ)
    (L : (O → Bool) → ℝ) (T : CompactTree (Name O)) (A : Labels) : ℝ :=
  T.run w 0 (tags marks A) (fun t => scalarFactor Q μ L A t * restored Q μ G A t)

end
end SKSharp.Heat.Sites
