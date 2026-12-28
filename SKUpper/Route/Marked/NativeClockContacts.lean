module
public import SKUpper.Route.Marked.FiniteContactMeasures
public import SKUpper.Route.Marked.NativeDefectPrice
public import SKUpper.MarkedAdapters.NativeIncidentRankIntegrabilityV5
public import SKUpper.MarkedAdapters.NativeCanonicalFuturePayoffV4

@[expose] public section
noncomputable section
open Set MeasureTheory QuantitativePaper FourPapersCommon
open SKUpper.Marked SKUpper.Marked.IncidentSpatial
namespace SKUpper.Route.MarkedHeat

def clockRecordContacts (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (H : HistoryTree k) (color : Fin 2) (z : RowRecord ((D.N-1)+2) k H) :
    FiveContactValues H.vertices k :=
  let T := H.skeleton
  let V := sourceProbeFeature D color
  let f := fun l => V (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels l) z.2)
  let m := fun a : TreeAddress H.vertices => sourceConditionalMean R z.1 a.2 (sourceAddressField R H a z) V
  let J := fun (a : TreeAddress H.vertices) (r : Level) =>
    sourceFutureSquare R z.1 a.2 r (sourceAddressField R H a z) V
  let τ := fun i => (T.terminal i,(1:Level))
  let w := fun a b => extendedMean D (addressMeet T a b)
  { oldPair := fun i l => (f i*f l)*w (τ i) (τ l)
    oldFresh := fun i a => (f i*m a)*w (τ i) a
    separate := fun a b => (m a*m b)*w a b
    same := fun a => (m a)^2 * extendedMean D a.2
    future := fun a r => J a r * extendedMean D r }

def clockNativeContactIntegral (D E : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (H : HistoryTree k) (P : SourceTest D k) (color : Fin 2) : ℝ :=
  ∫ z : RowRecord ((D.N-1)+2) k H, readTreeTest D H.original P z.2 *
    fivePhysicalContacts E H.skeleton (clockRecordContacts D R H color z)
    ∂rawLaw R H.original.level H.original.tree

end SKUpper.Route.MarkedHeat
