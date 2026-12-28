module
public import HeatTwoInside
public import MovingBothLater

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

theorem inside_forecast (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpp : p≤p')
    (ho' : (physicalFork S p' T).orderedForks)
    (hn : (physicalFork S p T).labels.Nodup) (h : Inside T i r)
    (ζ : SideOutcome D.N S) :
    armDelta D S T r (markLeft i) (markRight i) (sitePairPayoff D (physicalFork S p T) i) ζ p p'
      =ᵐ[physicalLaw D] forecastDiff hN ht p p' (internalTime (T r) i) := by
  rw [inside_test D hn h]
  exact laterArmDelta D hN ht hpp S T r ((physical_frame_order S p' T ho').2.2 r)
    (child_ordered ho' r) (child_nodup (forest_nodup hn) r) (forest_nodup hn)
    h.distinct h.first h.second h.split ζ

def laterCovariance (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (p p' : Level)
    (W : Point D → ℝ) (u v : Level) : ℝ :=
  ∫ ω, W ω * (forecastDiff hN ht p p' u ω * forecastDiff hN ht p p' v ω) ∂law D

theorem productMoment_inside (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hpp : p≤p')
    (ho : (physicalFork S p T).orderedForks) (ho' : (physicalFork S p' T).orderedForks)
    (hn : (physicalFork S p T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    (h : BothInside T i j r s) :
    productMoment D ht G {i,j} (physicalFork S p' T) - productMoment D ht G {i,j} (physicalFork S p T) =
      laterCovariance D hN ht p p' (fun ω => rawPrefixRead D S G ω)
        (internalTime (T r) i) (internalTime (T s) j) := by
  have h₀ := physical_frame_order S p T ho
  have hn' : (physicalFork S p' T).labels.Nodup := by
    simpa only [physicalFork,plug_labels,CompactTree.labels] using hn
  have hSame (m) (hm : m∈({i,j}:Labels)) :
      sitePairPayoff D (physicalFork S p T) m = sitePairPayoff D (physicalFork S p' T) m := by
    obtain ⟨t,ht⟩ := h.mark_mem hm
    rw [inside_test D hn ht,inside_test D hn' ht]
  rw [productMoment_active D ht hpp ho ho' hn G hG h.members hSame
    (h.compatible (forest_nodup hn)) (h.used (forest_nodup hn))]
  exact twoValue_path D h₀.1 h₀.2.1 G _ (inside_forecast D hN ht hpp ho' hn h.left)
    (inside_forecast D hN ht hpp ho' hn h.right)

end
end SKSharp.Heat.Sites
