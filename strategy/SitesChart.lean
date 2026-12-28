module
public import WeakClock
public import SitesStar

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

def withSide (a : Fin 4 → O) (x y : O) (H : Configuration n × Configuration n → ℝ)
    (w : O → Configuration n) := H (w x,w y) * delta a w

local instance : DecidableEq (Name O) := Classical.decEq _
variable [Fintype O]

theorem trial_original (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hN : D.N=n+1)
    (G : (O → Configuration (n+1)) → ℝ) (G' : (O → Configuration D.N) → ℝ)
    (hG : Casts D hN G G') (T : CompactTree (Name O)) :
    original (ofTrial D hn hρ clock) D.profile.val G T =
      namedTrialEndpoint D hρ.1 (emptyNames O) (fun z => G' (fun o => readAssignment z (.inl o))) T := by
  have e := ofTrial_namedEndpoint D hn hN hρ clock T (emptyNames O) (fun w => G (fun o => w (oldName o)))
  refine e.trans ?_
  congr 1
  funext z
  dsimp only
  simp_rw [show ∀ o : O, readAssignment z (Sum.inl o) = z (oldName o) from
    fun o => read_mem z (active_original ∅ o)]
  exact hG _

theorem chart_read (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hN : D.N=n+1) (a : Fin 4 → O) (ha : Function.Injective a) (hxy : x≠y)
    (p q : Level) (ht : (sideTree a x y p q).labels = (emptyNames O).val)
    (G : (O → Configuration (n+1)) → ℝ)
    (H : PairSpin D → ℝ) (R : FourSpins D → ℝ)
    (hc : Casts D hN G (fun w => H (w x,w y) * R (groupFour (w ∘ a)))) :
    original (ofTrial D hn hρ clock) D.profile.val G (sideTree a x y p q) =
      ∫ ω, rawSidePair D p q H ω * conditionalFour D p R ω ∂physicalLaw D := by
  refine (trial_original D hn hρ clock hN _ _ hc _).trans ?_
  have hd : (sideTree a x y p q).labels.Nodup := ht.symm ▸ (emptyNames O).nodup
  exact chartTest_namedEndpoint D (by omega) hρ.1 (fourNames a) (Sum.inl_injective.comp ha)
    (Sum.inl_injective.ne hxy) p q H R (emptyNames O) (active_original ∅ x) (active_original ∅ y)
    (fun i => active_original ∅ (a i)) hd (old_once ht)

end
end SKSharp.Heat.Sites
