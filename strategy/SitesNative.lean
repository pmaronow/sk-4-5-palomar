module
public import WeakClock
public import SitesObserve
public import ShortThermalNamedLaw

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

mutual
  theorem forward (a : ClockLevel) (T : CompactTree X) (h : Deletion.Ordered a T) :
      clockOrdered a (shapeOf T).1 (shapeOf T).2 := by
    cases T with
    | leaf => trivial
    | fork p L => exact ⟨h.1,forwardForest p L h.2⟩
  theorem forwardForest (a : ClockLevel) (L : CompactForest X) (h : Deletion.OrderedForest a L) :
      forestClockOrdered a (forestShapeOf L).1 (forestShapeOf L).2 := by
    cases L with
    | nil => trivial
    | cons t l => exact ⟨forward a t h.1,forwardForest a l h.2⟩
end

theorem as_named (T : CompactTree X) (h : T.orderedForks) (F : (X → Configuration (n+1)) → ℝ) :
    endpointValue Q.physicalModel μ Q.floor id (fun t _ σ => F (readName t σ)) T =
      T.namedEval Q.physicalModel μ Q.floor F := by
  unfold endpointValue CompactTree.namedEval
  dsimp only
  rw [mapClocks_id,CompactShape.clip_eq _ _ _ (forward 0 T (Deletion.from_strict h))]

lemma named_cast (D : Trial) (ht : 0 < D.ρ) (hN : D.N=n) (T : CompactTree X)
    (F : (X → Configuration n) → ℝ) :
    T.namedEval (standardSKAnisotropicModel n D.β (SKUpper.oldTime D) D.positiveBeta.ne'
      (by unfold SKUpper.oldTime; linarith)) D.profile.val D.s F =
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => F (castConfiguration hN ∘ w)) := by
  subst n
  rfl

def Casts (D : Trial) (hN : D.N=n+1) (G : (O → Configuration (n+1)) → ℝ)
    (G' : (O → Configuration D.N) → ℝ) : Prop :=
  ∀ w, G (castConfiguration hN ∘ w) = G' w

theorem original_named (D : Trial) (hn : 0<n) (hρ : D.ρ ∈ Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hN : D.N=n+1)
    (G : (O → Configuration (n+1)) → ℝ) (G' : (O → Configuration D.N) → ℝ)
    (hG : Casts D hN G G') (T : CompactTree (Name O)) (ho : T.orderedForks) :
    original (ofTrial D hn hρ clock) D.profile.val G T =
      T.namedEval (trialCompleted D hρ.1) D.profile.val D.s (fun w => G' (old w)) := by
  let Q := ofTrial D hn hρ clock
  exact (as_named Q D.profile.val T ho (fun z => G (old z))).trans
    ((named_cast D hρ.1 hN T (fun z => G (old z))).trans
      (congrArg (T.namedEval (trialCompleted D hρ.1) D.profile.val D.s) (funext fun w => hG (old w))))

end
end SKSharp.Heat.Sites
