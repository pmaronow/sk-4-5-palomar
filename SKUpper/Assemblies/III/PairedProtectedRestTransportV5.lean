module
public import SKUpper.Statements.III.PairedProtectedSiteV5
public import SKUpper.Assemblies.III.PhysicalSourceEndpointClosedV3
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section

open MeasureTheory Set FourPapersCommon QuantitativePaper

namespace SKUpper

def protectedPacketRestQuadraticV5 (D : Trial) (q : Level) (A : ConnectedAppends D 4)
    (x : ℝ) : ℝ :=
  connectedQuadraticWith D true A 0 1 (fun X =>
    restCovarianceAt X.history
      (fun σ => rawProtectedTest D q false (σ (X.original 2)) (σ (X.original 3)))
      (appendRestMoment X false) x)

theorem protectedPacketRestQuadraticV5_eq_on_of_jetAndSlope
    {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (domain : sourceTestDomain D K tag) (jets : CompensatedSourceRepeatedSourceJetStatement)
    (corner : ActiveConnectedQuadraticCornerStatement)
    {source : SourceChoices D} (realized : RealizedSourceChoices D source)
    {p q : Level} (originals : orderedOriginals D p q) (packet : protectedAppendsChoice D p q)
    (initial : protectedPacketRestQuadraticV5 D q packet.val 0 =
      activeRowPrefactor D .protectedPair *
        (protectedPacketRawJetV5 source packet.val.base q 0 0 [0, 0] / 2 -
          protectedPacketRawJetV5 source packet.val.base q 0 0 [0, 1]))
    (regular : DifferentiableOn ℝ (protectedPacketRestQuadraticV5 D q packet.val) (Icc 0 1))
    (legacyRegular : DifferentiableOn ℝ (activeQuadratic D .protectedPair p q) (Icc 0 1))
    (slope : EqOn
      (derivWithin (protectedPacketRestQuadraticV5 D q packet.val) (Icc 0 1))
      (derivWithin (activeQuadratic D .protectedPair p q) (Icc 0 1)) (Ico 0 1)) :
    EqOn (protectedPacketRestQuadraticV5 D q packet.val)
      (activeQuadratic D .protectedPair p q) (Icc 0 1) :=
  eq_of_derivWithin_eq regular legacyRegular slope
    (initial.trans
      (activeQuadraticZero_eq_protectedPacketRawJetsV5 domain jets corner realized originals packet).symm)

theorem protectedPacketFullMomentV5_eq_physical {D : Trial} {K : Constants D.β}
    {tag : TrialClass} (domain : sourceTestDomain D K tag)
    {H : HistoryTree 4} (X : ConnectedSummand H) (q : Level) :
    originalTestValue D (sourceFace 0 1) X.history.original
      (fun σ => rawProtectedTest D q true (σ (X.original 2)) (σ (X.original 3)) *
        appendRestMoment X true σ) =
      physicalSourceMoment D X 2 3 (protectedValue q X) := by
  let G := X.history.original
  let pay : (Fin X.arity → Configuration D.N) → ℝ := fun σ =>
    protectedValue q X σ * physicalRawPair D G X.first σ * physicalRawPair D G X.second σ
  let read : Couplings ((D.N-1)+2) × FiniteTerminalGenealogy.Records
      (VectorBrownianSample ((D.N-1)+2)) (SourceSpin D) G.tree →
      Fin X.arity → Configuration D.N := fun y i =>
    sourcePhysicalSpin D 1 (spinAt (G.labels i) y.2)
  have hRead : Measurable read := Measurable.of_eval fun i =>
    (measurable_of_finite (sourcePhysicalSpin D 1)).comp
      ((measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd)
  let R := physicalRow D
  let path : Fin 3 → Fin X.arity := fun i =>
    if i = 0 then X.original 2 else if i = 1 then X.first.1 else X.second.1
  let mark : Fin 3 → Level := fun i =>
    if i = 0 then pairMeet G (X.original 2, X.original 3)
    else if i = 1 then pairMeet G X.first else pairMeet G X.second
  let observe : Couplings D.N × FiniteTerminalGenealogy.Records
      (VectorBrownianSample D.N) (Configuration D.N) G.tree →
      ObservedTreeSample D.N X.arity 3 := fun y =>
    (y.1, fun i => spinAt (G.labels i) y.2,
      fun i => fieldAlong R G.level G.tree (G.labels (path i)) 0 y.2 (mark i))
  have hObs : Measurable observe := by
    refine measurable_fst.prodMk ((Measurable.of_eval fun i => ?_).prodMk
      (Measurable.of_eval fun i => ?_))
    · exact (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
    · exact (measurable_fieldAlong R G.level G.tree (G.labels (path i)) (mark i)).comp
        (measurable_const.prodMk measurable_snd)
  let ζ := sourceAxis (fun _ => 0) 1 1
  have hζ : sourceFace 0 1 = ζ := by
    ext i
    fin_cases i <;> simp [ζ, sourceAxis, sourceFace, sourceParameter, projIcc, Fin.isValue]
  obtain ⟨hOverlap, hLaw, _⟩ := physicalSourceEndpointClosedV3
    D K tag domain X.arity G (Nat.zero_lt_of_lt X.first.1.isLt) 1
  have hPay : Measurable pay := measurable_of_finite pay
  calc
    _ = ∫ y, pay (read y) ∂rawLaw (twoProbeRow D ζ) G.level G.tree := by
      rw [hζ]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by
        simp only [pay, read, rawProtectedTest, ite_true, appendRestMoment, restoredDefect,
          hOverlap, physicalRawPair, protectedValue, centeredPairClip, pairMeet, G]
        ring
    _ = ∫ σ, pay σ ∂sourcePhysicalSpinsLaw D G 1 :=
      (integral_map hRead.aemeasurable hPay.aestronglyMeasurable).symm
    _ = ∫ σ, pay σ ∂physicalSpinsLaw D G := by rw [hLaw]
    _ = ∫ y, pay (observe y).2.1 ∂rawLaw R G.level G.tree :=
      integral_map (measurable_snd.fst.comp hObs).aemeasurable hPay.aestronglyMeasurable
    _ = _ := (integral_map hObs.aemeasurable
      (hPay.comp measurable_snd.fst).aestronglyMeasurable).symm

end SKUpper
