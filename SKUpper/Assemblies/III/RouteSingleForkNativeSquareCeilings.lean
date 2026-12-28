module
public import SKUpper.Assemblies.III.RouteSingleForkNativeChart
public import SKUpper.Assemblies.III.RouteSingleForkPhysicalAmplitude
import all SKUpper.Route.BothFreshReusedPair
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy

namespace SKUpper.Route
open private replicaSquare_le from SKUpper.Route.BothFreshReusedPair

theorem physicalNativeCut_pairSquare_le
    (endpoint : PhysicalSourceEndpointStatement) {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag) (hρ : 0 < D.ρ)
    {k d : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (anchor mate : Fin k)
    (C : NativeCut d X.history.original.depth) (U : FiniteTerminalGenealogy d)
    (h : X.history.original.tree = C.plug U) (u : SpinAddress U)
    (hPath : NativeCut.observedLabels X.history.original C U h (X.original anchor) = C.suffixLeaf U u)
    (hClock : X.history.original.level d =
      pairMeet X.history.original (X.original anchor,X.original mate))
    (ab : Fin X.arity × Fin X.arity) (distinct : ab.1 ≠ ab.2) :
    let G := X.history.original
    let R := physicalRow D
    let e := NativeCut.observedLabels G C U h
    let law := (rawLaw R G.level C.stem).map (C.stemRead R G.level) ⊗ₘ
      Kernel.prodMkLeft (C.SideSpins D.N)
        ((NativeCut.clockChildProduct R G.level U).map (NativeCut.labelTerminalSamples U))
    (∫ z, physicalRawPair D G ab (C.namedSpins U e z) ^ 2 ∂law) ≤
      singleForkReplicaDefectV4 D (pairMeet G ab) := by
  intro G R e law
  let P := physicalSummandLaw D X anchor mate
  let f (σ : Configuration D.N × Configuration D.N) :=
    (overlap D.N σ.1 σ.2 - expectedSelfOverlap D (pairMeet G ab))^2
  let read (z : ObservedTreeSample D.N X.arity 3) := (z.2.1 ab.1,z.2.1 ab.2)
  let cut := C.observedRead (m := D.N) U e (0 : Fin 3)
  let named (z : C.State D.N × (SpinAddress U → Configuration D.N)) :=
    (C.namedSpins U e z ab.1,C.namedSpins U e z ab.2)
  have cutLaw : P.map cut = law :=
    NativeCut.physicalSummandLaw_eq_clockChildProduct D X anchor mate C U h u hPath hClock
  have hcut := C.observedRead_measurable (m := D.N) U e (0 : Fin 3)
  have hSpins := C.namedSpins_measurable (m := D.N) U e
  have hm : Measurable named :=
    ((measurable_pi_apply ab.1).comp hSpins).prodMk ((measurable_pi_apply ab.2).comp hSpins)
  have readLaw : P.map read = (replicaLaw D (pairMeet G ab)).map Prod.snd :=
    observedPhysical_pair_marginal endpoint domain (Fin.pos ab.1) G _ _ ab.1 ab.2 distinct
  have hn : named ∘ cut = read := by
    funext z
    simp only [named,cut,read,Function.comp_apply,C.namedSpins_observedRead]
  have realLaw : law.map named = (replicaLaw D (pairMeet G ab)).map Prod.snd := by
    rw [← cutLaw,Measure.map_map hm hcut,hn,readLaw]
  change (∫ z, f (named z) ∂law) ≤ _
  rw [← integral_map hm.aemeasurable (measurable_of_finite f).aestronglyMeasurable,realLaw]
  exact replicaSquare_le D hρ (pairMeet G ab)

end SKUpper.Route
