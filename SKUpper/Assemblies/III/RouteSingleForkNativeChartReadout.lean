module
public import SKUpper.Assemblies.III.RouteSingleForkNativeStem
import all SKUpper.Assemblies.III.RouteSingleForkNativeCut
import Batteries.Tactic.OpenPrivate

public section
noncomputable section

open FourPapersCommon QuantitativePaper FiniteTerminalGenealogy
open MeasureTheory ProbabilityTheory SKUpper.Marked
open scoped Classical ENNReal ProbabilityTheory

namespace SKUpper.Route

open NativeCut
open private originalTree_eq_cut from SKUpper.Assemblies.III.RouteSingleForkNativeCut

set_option backward.isDefEq.respectTransparency false

namespace UnaryTail

@[expose] def labels {d : ℕ} :
    {c : ℕ} → (P : UnaryTail d c) → (U : FiniteTerminalGenealogy d) →
    SpinAddress U ≃ SpinAddress (P.plug U)
  | _, .here, _ => Equiv.refl _
  | _, .advance P, U => P.labels U

theorem spinAt_labels {m d c : ℕ} (P : UnaryTail d c) (U : FiniteTerminalGenealogy d)
    (i : SpinAddress U) (z : RowRecords m (P.plug U)) :
    spinAt (P.labels U i) z = spinAt i (P.suffix U z) := by
  induction P with
  | here => rfl
  | advance P ih => exact ih z.2

end UnaryTail

namespace NativeCut

@[expose] def tailNamedSpins {m d c j k : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (e : Fin k ≃ SpinAddress (B.plug (P.plug U)))
    (z : B.State m × (SpinAddress U → Configuration m)) : Fin k → Configuration m :=
  B.namedSpins (P.plug U) e (z.1,z.2 ∘ (P.labels U).symm)

theorem tailNamedSpins_measurable {m d c j k : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (e : Fin k ≃ SpinAddress (B.plug (P.plug U))) :
    Measurable (B.tailNamedSpins (m := m) P U e) :=
  (B.namedSpins_measurable (P.plug U) e).comp (measurable_fst.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply ((P.labels U).symm i)).comp measurable_snd))

@[expose] def tailRawRead {m d c j : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (clock : ℕ → Level)
    (z : RawSample m (B.plug (P.plug U))) : B.State m × (SpinAddress U → Configuration m) :=
  let w := B.rawRead (P.plug U) R clock id z
  let a := P.jointRead U R clock (w.1.2,w.2)
  ((w.1.1,a.1),a.2)

theorem tailRawRead_measurable {m d c j : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (clock : ℕ → Level) :
    Measurable (B.tailRawRead P U R clock) := by
  let read := B.rawRead (P.plug U) R clock id
  have h := B.rawRead_measurable (P.plug U) R clock id measurable_id
  have ha := (P.jointRead_measurable U R clock).comp (h.fst.snd.prodMk h.snd)
  exact (h.fst.fst.prodMk ha.fst).prodMk ha.snd

theorem tailNamedSpins_tailRawRead {m d c j k : ℕ} (B : NativeCut c j) (P : UnaryTail d c)
    (U : FiniteTerminalGenealogy d) (R : CascadeRow m) (clock : ℕ → Level)
    (e : Fin k ≃ SpinAddress (B.plug (P.plug U)))
    (z : RawSample m (B.plug (P.plug U))) :
    B.tailNamedSpins P U e (B.tailRawRead P U R clock z) = fun i => spinAt (e i) z.2 := by
  funext i
  let V := P.plug U
  have h := B.join_classify V (e i)
  unfold tailNamedSpins namedSpins
  cases hc : B.classify V (e i) with
  | inl s =>
    rw [hc] at h
    change B.sideLeaf V s = e i at h
    change B.sideSpins V z.2 s = spinAt (e i) z.2
    rw [← h,B.spinAt_sideLeaf]
  | inr u =>
    rw [hc] at h
    change B.suffixLeaf V u = e i at h
    change spinAt ((P.labels U).symm u) (P.suffix U (B.suffix V z.2)) = spinAt (e i) z.2
    rw [← h,B.spinAt_suffixLeaf,← P.spinAt_labels U,Equiv.apply_symm_apply]

theorem physicalSourceMoment_eq_lastSide_childProduct {k d c : ℕ} {H : HistoryTree k}
    (D : Trial) (X : ConnectedSummand H) (anchor mate : Fin k)
    (B : NativeCut c X.history.original.depth) (P : UnaryTail d c) (U : FiniteTerminalGenealogy d)
    (h : X.history.original.tree = B.plug (P.plug U))
    (F : (Fin X.arity → Configuration D.N) → ℝ) :
    let G := X.history.original
    let R := physicalRow D
    let e := observedLabels G B (P.plug U) h
    let μ := (Kernel.id ∥ₖ rowFieldEndpointV3 R (G.level c) (G.level d)) ∘ₘ
      (rawLaw R G.level B.stem).map (B.stemRead R G.level)
    physicalSourceMoment D X anchor mate F =
      ∫ y, F (B.tailNamedSpins P U e y) * physicalRawPair D G X.first (B.tailNamedSpins P U e y) *
        physicalRawPair D G X.second (B.tailNamedSpins P U e y)
        ∂(μ ⊗ₘ Kernel.prodMkLeft (B.SideSpins D.N)
          ((clockChildProduct R G.level U).map (labelTerminalSamples U))) := by
  intro G R e μ
  let V := P.plug U
  let M := B.tailRawRead P U R G.level
  let f := fun σ => F σ * physicalRawPair D G X.first σ * physicalRawPair D G X.second σ
  let g := f ∘ B.tailNamedSpins P U e
  let hR := physicalSourceRow_admissible D
  have hM : Measurable M := B.tailRawRead_measurable P U R G.level
  have hf : Measurable f := measurable_of_finite _
  have hg : Measurable g := hf.comp (B.tailNamedSpins_measurable P U e)
  have law := B.rawLaw_eq_unaryAdvance_childProduct P U R hR G.level G.schedule.1 G.schedule.2.1 G.schedule.2.2
  change (rawLaw R G.level (B.plug V)).map M =
    μ ⊗ₘ Kernel.prodMkLeft (B.SideSpins D.N) (NativeCut.terminalKernel R G.level U) at law
  rw [terminalKernel_eq_rowSpinKernel R hR G.level G.schedule.1,
    ← clockChildProduct_eq R hR G.level G.schedule.1] at law
  have hSpins : physicalSpinsLaw D G = (rawLaw R G.level (B.plug V)).map
      (fun z => fun i => spinAt (e i) z.2) :=
    congrArg (fun J : OriginalTree X.arity => physicalSpinsLaw D J) (originalTree_eq_cut G B V h)
  have hSpinRead : Measurable (fun z : RawSample D.N (B.plug V) => fun i => spinAt (e i) z.2) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin _ (e i)).comp measurable_snd
  rw [physicalSourceMoment_eq_spinIntegral X anchor mate F,hSpins,← law]
  change (∫ z, f z ∂_) = ∫ z, g z ∂_
  rw [integral_map hSpinRead.aemeasurable hf.aestronglyMeasurable,
    integral_map hM.aemeasurable hg.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with z
  exact congrArg f (B.tailNamedSpins_tailRawRead P U R G.level e z).symm

end NativeCut
end SKUpper.Route
