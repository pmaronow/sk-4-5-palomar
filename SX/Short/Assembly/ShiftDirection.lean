module
public import SX.Short.Statements.ShiftDirection
public import SX.Short.Assembly.TwigParts

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open History SKSharp.Path Thermal
open scoped InnerProductSpace

theorem shortShiftRays (h : ShortTwigInputs) (growth : GrowthReady growthPair)
    (dir : Twig.DirectionsStatement) : Twig.RaysStatement := by
  intro Z _ g
  obtain ⟨C,_,hC,_,mom⟩ := twigMoments h.trim h.therm h.shell h.predictor h.cube g
  obtain ⟨w,hw⟩ := h.word g
  obtain ⟨c,hp⟩ := h.pair growth Z g
  obtain ⟨u,hu⟩ := h.cost c C hC
  obtain ⟨l,hl⟩ := h.axial
  obtain ⟨d,hd⟩ := h.drift g w
  obtain ⟨o,ho⟩ := h.remove
  obtain ⟨k,hk⟩ := dir g C u l d o hC
  refine ⟨k,?_⟩
  filter_upwards [mom,hp] with n m p
  intro b hn a s
  obtain ⟨ht,hT,_⟩ := m b hn
  have ready := h.ready g b Z a s
  have word := hw b Z a s ht (h.pruned g b) ready
  exact hk b Z a s hT ready (hu g b Z a s hT ready (p b hn a s ready))
    (hl g b Z a s ready) (hd b Z a s ready ht (h.resolution g b) word)
    (ho g b Z a s ready) (h.trace g b Z a s ready) (h.residual g b Z a s ready (h.resolution g b))

end
end SKSharp
