module
public import WeakClock
public import SitesSix
public import ShortThermalFullSplit
public import ShortThermalPrefixUnit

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

lemma observed_ordered (p : Level) : (observedFour p).orderedForks := by
  simp [observedFour,indexedFork,indexedForest,originalArm,CompactTree.twig,
    CompactTree.orderedForks,CompactTree.orderedForest]

lemma guard_four (clock : WeakClock D) (a p : Level) :
    (observedFour p).run (rowWeights D) a [4,5] (sixNameThermalCharge D clock ht) =
      (observedFour p).run (rowWeights D) a [4,5] (guardedThermalCharge D clock ht) := by
  apply run_congr (keep := fun _ => False) (rowWeights D) (fun _ _ => id) a _ (observed_ordered p)
  intro V hv _ hl
  have hn : V.labels.Nodup := hl.symm ▸ sixLabels_nodup
  rw [guardedThermalCharge,ite_eq_left hn,clippedSixNameThermalCharge_eq D clock ht V hv]

lemma four_linear (hn : 0<n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (p : Level) :
    linearResponse D hρ.1 (ofTrial D hn hρ clock) (delta id) (pair 0 1) (starTree id p) i =
      (observedFour p).run (rowWeights D) 0 [4,5] (guardedThermalCharge D clock hρ.1) :=
  (actualThermalLinearResponse_sixNames D hn hN hρ clock i p).trans (guard_four D hρ.1 clock 0 p)

lemma guard_prefix (clock : WeakClock D) (p : Level) :
    (observedFour p).run (rowWeights D) p [4,5] (guardedThermalCharge D clock ht) =
      (observedFour p).run (rowWeights D) p [4,5] (prefixSixNameThermalCharge D clock ht p (fun _ => 1)) := by
  rw [← guard_four D ht clock p p]
  apply interior_congr
  exact fun P _ _ => (prefixSixNameThermalCharge_one D clock ht p P).symm

theorem four_prefix (hn : 0<n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ z, freeMeasure D {z} = 0) (p : Level) :
    let Q := ofTrial D hn hρ clock
    let w := rowWeights D
    let F := guardedThermalCharge D clock hρ.1
    let A := prefixSixNameThermalCharge D clock hρ.1 p (fun _ => 1)
    |longitudinal D p - Q.alpha/2 *
      ((observedFour p).run w p [4,5] A +
        ((observedFour p).choose w 4 p (fun U => -(∫ z in Ioo 0 p, F (branchAt z 5 U) ∂freeMeasure D))) -
        ∫ z in Ioo 0 p, (observedFour p).choose w 5 p (fun U => F (branchAt z 4 U)) ∂freeMeasure D)| ≤
      heatError D Q id (delta id) (starTree id p) + restorationFactor D.β * spinPrice n D.β := by
  intro Q w F A
  have he : thermalComparison D hρ.1 Q (delta id) 0 1 (starTree id p) =
      Q.alpha/2 * (observedFour p).run w 0 [4,5] F := by
    unfold thermalComparison Q
    dsimp only
    rw [four_linear (i:=0) D hn hN hρ clock p,four_linear (i:=1) D hn hN hρ clock p,add_self_div_two]
  have h := four_row D hn hρ clock hN hν id Function.injective_id p (four_names p)
  dsimp only [id] at h
  rw [he] at h
  have hr := run_unweighted_split D clock hρ.1 hν p
  dsimp only at hr
  rw [hr,guard_prefix D hρ.1 clock p] at h
  exact h

end
end SKSharp.Heat.Sites
