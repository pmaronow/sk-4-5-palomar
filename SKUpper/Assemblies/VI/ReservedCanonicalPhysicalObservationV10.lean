module
public import SKUpper.Assemblies.VI.ReservedCanonicalConnectedTransportV9
public import SKUpper.MarkedAdapters.ObservedRecordSubdivisionV3
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

def reservedObservationOriginalRelabelV10 {k l : ℕ} (e : Fin k ≃ Fin l) (G : OriginalTree l) : OriginalTree k :=
  ⟨G.depth,G.tree,G.level,G.schedule,e.trans G.labels⟩

theorem observedTreeLaw_namedRelabelV10 {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree l)
    (e : Fin k ≃ Fin l) (path : Fin 3 → Fin k) (mark : Fin 3 → Level) :
    (observedTreeLaw R G (e ∘ path) mark).map (reservedObservedRelabelV6 e) =
      observedTreeLaw R (reservedObservationOriginalRelabelV10 e G) path mark := by
  let read := fun z : Couplings m × FiniteTerminalGenealogy.Records
    (VectorBrownianSample m) (Configuration m) G.tree => (z.1,
    (fun i => spinAt (E := VectorBrownianSample m) (G.labels i) z.2),
    fun j => fieldAlong R G.level G.tree (G.labels (e (path j))) 0 z.2 (mark j))
  have hr : Measurable read := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk (Measurable.of_eval fun j => ?_))
    · exact (measurable_observationLeafSpin _ _).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (e (path j))) (mark j)).comp
        (measurable_const.prodMk measurable_snd)
  change ((rawLaw R G.level G.tree).map read).map (reservedObservedRelabelV6 e) = _
  rw [Measure.map_map (measurable_reservedObservedRelabelV6 e) hr]
  rfl

theorem reservedPhysicalSummandLaw_of_namesAndMeetsV10 (D : Trial)
    {H J : HistoryTree 4} (X : ConnectedSummand H) (Y : ConnectedSummand J)
    (e : Fin X.arity ≃ Fin Y.arity)
    (old : ∀ i, e (X.original i) = Y.original i)
    (first : (e X.first.1,e X.first.2) = Y.first)
    (second : (e X.second.1,e X.second.2) = Y.second)
    (meets : ∀ i j, pairMeet X.history.original (i,j) = pairMeet Y.history.original (e i,e j)) :
    (physicalSummandLaw D Y 2 3).map (reservedObservedRelabelV6 e) = physicalSummandLaw D X 2 3 := by
  let GX := X.history.original
  let GY := Y.history.original
  let RX := physicalRow D
  let PX (i : Fin 3) := if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1
  let PY (i : Fin 3) := if i = 0 then Y.original 2 else if i = 1 then Y.first.1 else Y.second.1
  let MX (i : Fin 3) := if i = 0 then pairMeet GX (X.original 2,X.original 3)
    else if i = 1 then pairMeet GX X.first else pairMeet GX X.second
  let MY (i : Fin 3) := if i = 0 then pairMeet GY (Y.original 2,Y.original 3)
    else if i = 1 then pairMeet GY Y.first else pairMeet GY Y.second
  have firstLabel : e X.first.1 = Y.first.1 := congrArg Prod.fst first
  have secondLabel : e X.second.1 = Y.second.1 := congrArg Prod.fst second
  have paths : e ∘ PX = PY := by
    funext j
    fin_cases j
    · exact old 2
    · exact firstLabel
    · exact secondLabel
  have marks : MX = MY := by
    funext j
    fin_cases j
    · change pairMeet GX (X.original 2,X.original 3) = pairMeet GY (Y.original 2,Y.original 3)
      rw [meets,old,old]
    · change pairMeet GX X.first = pairMeet GY Y.first
      calc
        _ = pairMeet GY (e X.first.1,e X.first.2) := meets _ _
        _ = _ := congrArg (pairMeet GY) first
    · change pairMeet GX X.second = pairMeet GY Y.second
      calc
        _ = pairMeet GY (e X.second.1,e X.second.2) := meets _ _
        _ = _ := congrArg (pairMeet GY) second
  have receiv : ∀ i j,
      meetLevel (reservedObservationOriginalRelabelV10 e GY).level
        ((reservedObservationOriginalRelabelV10 e GY).labels i)
        ((reservedObservationOriginalRelabelV10 e GY).labels j) =
      meetLevel GX.level (GX.labels i) (GX.labels j) := fun i j => (meets i j).symm
  change (observedTreeLaw RX GY PY MY).map _ = observedTreeLaw RX GX PX MX
  rw [← paths,← marks,observedTreeLaw_namedRelabelV10]
  exact Marked.observedRecordSubdivisionV3 D.N X.arity 3 RX (physicalSourceRow_admissible D)
    (reservedObservationOriginalRelabelV10 e GY) GX receiv PX MX

theorem reservedCanonicalConnectedTestLaws_of_masksV10 {D : Trial} (A B : ConnectedAppends D 4)
    (R : ReservedSkeletonRelabelV7 A.base.skeleton B.base.skeleton) (oldNames : ∀ i, R.spin i = i)
    (strict : Bool) (c : Fin 13)
    (mask : ∀ (u : A.FirstChoice) (hu : ReservedMoveLegalV4 D A.base u)
      (v : A.SecondChoice u) (_hv : ReservedMoveLegalV4 D (u.apply A.first).after v),
      let first := reservedCanonicalFirstRelabelV9 A B R u hu
      let u' := (R.moveTransport (D := D)).move u
      let v' := (first.geometry.moveTransport (D := D)).move v
      let X := A.summand u v
      let Y := B.summand u' v'
      ∀ a b r, (componentClass strict (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) a b r = some c) ↔
        (componentClass strict (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second) a b r = some c)) :
    ReservedCanonicalConnectedTestLawsV9 A B R strict c := by
  intro u hu v hv
  have names := reservedCanonicalSummand_namesAndMeetsV9 A B R oldNames u hu v hv
  exact ⟨mask u hu v hv,reservedPhysicalSummandLaw_of_namesAndMeetsV10 D _ _ _
    names.1 names.2.1 names.2.2.1 names.2.2.2⟩

end SKUpper
