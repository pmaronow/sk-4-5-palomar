module
public import HeatTwoStable
public import HeatTwoInside

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

theorem compatible_payoff
    (hn : (physicalFork S p T).labels.Nodup)
    (hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S p T).labels ∧
      markRight m∈(physicalFork S p T).labels)
    (hc : Compatible T {i,j} markLeft markRight)
    (p' : Level) (m : ℕ) (hm : m∈({i,j}:Labels)) :
    sitePairPayoff D (physicalFork S p T) m = sitePairPayoff D (physicalFork S p' T) m := by
  have he := compatible_level hc hn hm (hA m hm).1 (hA m hm).2 p'
  funext σ τ
  unfold sitePairPayoff physicalFork
  rw [propext (fork_share_stable S (indexedForest T) p p' (markLeft m) (markRight m)),he]

theorem productMoment_compatible (ht : 0 < D.ρ) (hpp : p≤p')
    (ho : (physicalFork S p T).orderedForks) (ho' : (physicalFork S p' T).orderedForks)
    (hn : (physicalFork S p T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    (hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S p T).labels ∧
      markRight m∈(physicalFork S p T).labels)
    (hc : Compatible T {i,j} markLeft markRight) (h : TwoUsed T markLeft markRight i j r s) :
    productMoment D ht G {i,j} (physicalFork S p' T) - productMoment D ht G {i,j} (physicalFork S p T) =
      twoValue D (sitePairPayoff D (physicalFork S p T)) (G ∘ old) S T markLeft markRight i j r s p p' :=
  productMoment_active D ht hpp ho ho' hn G hG hA (compatible_payoff D hn hA hc p') hc h

end
end SKSharp.Heat.Sites
