module
public import HeatTwoArms

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators ENNReal InnerProductSpace

namespace SKSharp.Heat.Cubic
noncomputable section

open SKSharp.Thermal CompactShape CompactTree Spine

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {I X : Type} {k : ℕ} (D : Trial)

variable {S : Spine X} {T : Fin k → CompactTree X} {a b : I → X}
  {i j : I} {r s : Fin k} {p p' : Level}

variable (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ)

def twoValue (S : Spine X) (T : Fin k → CompactTree X) (a b : I → X)
    (i j : I) (r s : Fin k) (p p' : Level) : ℝ :=
  ∑ ζ : SideOutcome D.N S, ∫ ω, (trialSideMass D S ζ ω * G (sideSpin D S ζ)) *
    (armDelta D S T r (a i) (b i) (F i) ζ p p' ω *
      armDelta D S T s (a j) (b j) (F j) ζ p p' ω) ∂physicalLaw D

theorem forkPairValue_two (ht : 0 < D.ρ) (S : Spine X) {u p p' : Level} (hS : S.ordered u)
    (hp : S.cut u≤p) (hpp : p≤p') (T : Fin k → CompactTree X)
    (hT : ∀ i,clockOrdered p (shapeOf (T i)).1 (shapeOf (T i)).2)
    (hT' : ∀ i,clockOrdered p' (shapeOf (T i)).1 (shapeOf (T i)).2)
    (hN : (S.plug (.fork p (indexedForest T))).labels.Nodup)
    (hc : ∀ q∈({p,p'} : Finset Level),clockOrdered 0 (shapeOf (S.plug (.fork q (indexedForest T)))).1
      (shapeOf (S.plug (.fork q (indexedForest T)))).2)
    (i j : I) (a b : I → X) (F : I → Configuration D.N → Configuration D.N → ℝ)
    (G : (X → Configuration D.N) → ℝ) (E : Finset X)
    (hG : ∀ v w : X → Configuration D.N,(∀ x∈E,v x=w x) → G v=G w)
    (hE : ∀ x∈E,x∈S.labels)
    (hA : ∀ m∈({i,j}:Finset I),a m∈(S.plug (.fork p (indexedForest T))).labels ∧ b m∈(S.plug (.fork p (indexedForest T))).labels)
    (hOff : Compatible T {i,j} a b) :
    let d := forkPairValue D ht S p' T {i,j} a b F G - forkPairValue D ht S p T {i,j} a b F G
    d = 0 ∨ ∃ r s, TwoUsed T a b i j r s ∧ d = twoValue D F G S T a b i j r s p p' := by
  dsimp only
  rw [forkPairValue_compatible D ht S hS hp hpp T hT hT' hN hc {i,j} a b F G E hG hE hA hOff]
  dsimp only
  by_cases h : ∃ r s, TwoUsed T a b i j r s
  · obtain ⟨r,s,h⟩ := h
    refine Or.inr ⟨r,s,h,?_⟩
    rw [h.power,Finset.sum_singleton]
    exact Finset.sum_congr rfl fun ζ _ =>
      integral_congr_ae (.of_forall (h.summand D F G ζ p p'))
  left
  rw [noTwoUsed h,Finset.sum_empty]

end
end SKSharp.Heat.Cubic
