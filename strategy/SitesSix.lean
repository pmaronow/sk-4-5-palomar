module
public import WeakClock
public import SitesArm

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

theorem six_prefix [Fintype O] (hn : 0<n) (hN : D.N = n+1) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ z, freeMeasure D {z} = 0)
    (hb : Function.Injective b) (hxy : x ≠ y) (hx : ∀ j, x ≠ b j) (hy : ∀ j, y ≠ b j)
    (hl : (sideTree b x y p q).labels = (emptyNames O).val)
    {w B : ℝ} (hw : 0<w) (he : siteStep n w ≤ 1) (j : ℕ)
    (hStem : StemBudget D p q w j B) :
    let Q := ofTrial D hn hρ clock
    let H := localPower D q w j
    |(∫ z, projectedSidePair D p q H z * covarianceForm D p (Path.x D p z) z ∂law D) -
        Q.alpha/2 * prefixRun D clock hρ.1 p q w j| ≤
      heatError D Q b (weightedDelta b x y (expectedSelfOverlap D q) w j) (sideTree b x y p q) +
      restorationFactor D.β * (weightPrice n D.β w j * (1 + replicaMoment D q w j)) +
      2*Q.alpha*mixedPrice D p q w j B :=
  mixed_row D hn hN hρ clock hν hb hxy hx hy hl hw he j
    (fun _ => arm_estimate _ D _ (by omega) hν hb hxy hx hy hStem)

abbrev firstFour (i : Fin 4) : Fin 6 := Fin.castLE (by decide) i

lemma firstFour_inj : Function.Injective firstFour := by
  intro a b e
  exact Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) e)

lemma firstFour_four (i : Fin 4) : 4 ≠ firstFour i := by fin_cases i <;> decide
lemma firstFour_five (i : Fin 4) : 5 ≠ firstFour i := by fin_cases i <;> decide

lemma four_names (p : Level) : (starTree id p).labels = (emptyNames (Fin 4)).val := by
  simp only [emptyNames,active,Finset.map_empty,Finset.union_empty,Finset.map_val]
  have he : (Finset.univ : Finset (Fin 4)).val = 2 ::ₘ 1 ::ₘ 0 ::ₘ 3 ::ₘ 0 := by decide
  rw [he]
  simp [starTree,Spine.star,Spine.four,indexedForest,CompactTree.labels,forestLabels,twig,
    fourNames]

lemma six_names (p q : Level) :
    (sideTree firstFour 4 5 p q).labels = (emptyNames (Fin 6)).val := by
  rw [sideTree,chart_labels]
  simp only [emptyNames,active,Finset.map_empty,Finset.union_empty,Finset.map_val]
  have he : (Finset.univ : Finset (Fin 6)).val = 4 ::ₘ 5 ::ₘ 2 ::ₘ 1 ::ₘ 0 ::ₘ 3 ::ₘ 0 := by decide
  rw [he]
  simp [Spine.star,Spine.four,indexedForest,CompactTree.labels,forestLabels,twig,
    fourNames]
  rfl

end
end SKSharp.Heat.Sites
