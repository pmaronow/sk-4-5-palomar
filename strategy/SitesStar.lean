module
public import WeakClock
public import SitesFourPath
public import SitesThermal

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

abbrev fourNames (a : Fin 4 → O) : Fin 4 → Name O := Sum.inl ∘ a
abbrev starTree (a : Fin 4 → O) (p : Level) := star (fourNames a) p
abbrev sideTree (a : Fin 4 → O) (x y : O) (p q : Level) :=
  chart (fourNames a) (.inl x) (.inl y) p q

def delta (a : Fin 4 → O) (w : O → Configuration n) : ℝ :=
  overlap n (w (a 0)) (w (a 2)) - overlap n (w (a 3)) (w (a 2))

lemma delta_invariant (a : Fin 4 → O) : Invariant (delta (n := n) a) := by
  intro π w
  simp only [delta,overlap_eq]

lemma delta_cast (hN : D.N = n+1) (a : Fin 4 → O) :
    Casts D hN (delta a) (delta a) := by
  intro w
  simp only [delta,Function.comp_apply,overlap_cast]

lemma Casts.times {D : Trial} {hN : D.N=n+1} {G : (O → Configuration (n+1)) → ℝ}
    {G' : (O → Configuration D.N) → ℝ} (hG : Casts D hN G G') (a b : O) :
    Casts D hN (timesOverlap G a b) (timesOverlap G' a b) := by
  intro w
  simp only [timesOverlap,hG w,Function.comp_apply,overlap_cast]

lemma star_ordered (a : Fin 4 → O) (p : Level) : (starTree a p).orderedForks := by
  simp [starTree,Spine.star,four,indexedForest,CompactTree.twig,CompactTree.orderedForks,CompactTree.orderedForest]

variable (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)

lemma star_zero (hN : D.N=n+1) (a : Fin 4 → O) (ha : Function.Injective a) (p : Level) :
    original (ofTrial D hn hρ clock) D.profile.val (delta a) (starTree a p) = 0 := by
  rw [original_named D hn hρ clock hN _ _ (delta_cast D hN a) _ (star_ordered a p)]
  refine (star_test D hρ.1 p (fourNames a) (Sum.inl_injective.comp ha) (fourForkTest D)).trans ?_
  simp only [four_zero,integral_zero]

lemma star_longitudinal (hN : D.N=n+1) (a : Fin 4 → O) (ha : Function.Injective a) (p : Level) :
    original (ofTrial D hn hρ clock) D.profile.val
      (timesOverlap (delta a) (a 0) (a 1)) (starTree a p) = longitudinal D p := by
  rw [original_named D hn hρ clock hN _ _ ((delta_cast D hN a).times (a 0) (a 1)) _ (star_ordered a p)]
  refine (star_test D hρ.1 p (fourNames a) (Sum.inl_injective.comp ha) (sharedProduct D)).trans ?_
  have hN' : 2 ≤ D.N := by omega
  rw [← integral_measure_completion (physicalLaw D) _ (conditionalFour_measurable D p (sharedProduct D)),
    integral_congr_ae (shared_path D hN' hρ.1 p)]
  exact (covarianceForm_longitudinal D hN' hρ.1 p).2.2

variable [Fintype O]

theorem star_thermal (hN : D.N=n+1) (hν : ∀ q, freeMeasure D {q}=0)
    (a : Fin 4 → O) (ha : Function.Injective a) (p : Level)
    (ht : (starTree a p).labels = (emptyNames O).val) :
    let Q := ofTrial D hn hρ clock
    let T := starTree a p
    |longitudinal D p - thermalComparison D hρ.1 Q (delta a) (a 0) (a 1) T| ≤
      thermalPrice D Q (delta a) (delta a) (a 0) (a 1) T := by
  have e := thermal_row D hn hρ clock hN hν (a 0) (a 1) (delta a) _ _
    (delta_cast D hN a) (delta_invariant a) _ ht (star_ordered a p) (star_zero D hn hρ clock hN a ha p)
  dsimp only at e
  rw [star_longitudinal D hn hρ clock hN a ha p] at e
  exact e

end
end SKSharp.Heat.Sites
