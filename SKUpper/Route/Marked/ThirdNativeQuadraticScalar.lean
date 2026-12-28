module
public import SKUpper.Route.Marked.ThirdNativeQuadraticEndpoint
public import SKUpper.Route.Marked.ThirdNativeColorCut
public import SKUpper.Route.Marked.ThirdNativeForkGeometry
public import SKUpper.Route.ZeroProbeScalarTerminals

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon
namespace SKUpper.Route.MarkedHeat.ThirdNative

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

theorem restoredScalarPair_eq_colorMoment {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (color : Fin 2) :
    restoredScalarPair D B color =
      colorMoment D B.after.original (pairBitProduct [(B.first,B.second)]) := by
  unfold restoredScalarPair colorMoment
  have h := SKUpper.Route.zeroProbe_namedTest dom B.after.original color
    (pairBitProduct [(B.first,B.second)])
  simpa only [pairBitProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    sourceProbeFeature] using h

theorem restoredScalarPair_abs_le_one {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (color : Fin 2) :
    |restoredScalarPair D B color| ≤ 1 := by
  rw [restoredScalarPair_eq_colorMoment dom]
  exact colorMoment_pairs_abs_le_one D clock mass B.after.original [(B.first,B.second)]

theorem restoredScalarPair_abs_le_cut_of_cut {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag)
    (payCut : ∀ {n : ℕ} (G : OriginalTree n) (cut : ForkCut G.tree)
      (P : List (Fin n × Fin n)), P.length ≤ 4 →
      (∀ p ∈ labeledCutPairs G P, (cut.side p.1).isSome = (cut.side p.2).isSome) →
      (-1 : ℝ)^((labeledCutPairs G P).countP fun p => decide (cut.side p.1 ≠ cut.side p.2)) = -1 →
      |colorMoment D G (pairBitProduct P)| ≤ cutCost D 8 * (varianceMap D (G.level cut.index) : ℝ))
    {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (color : Fin 2) :
    |restoredScalarPair D B color| ≤ cutCost D 8 *
      (varianceMap D (pairMeet B.after.original (B.first,B.second)) : ℝ) := by
  let G := B.after.original
  let p := (G.labels B.first,G.labels B.second)
  obtain ⟨cut,hc⟩ := exists_crossing_cut G.tree p.1 p.2 (G.labels.injective.ne B.distinct)
  let P : List (Fin B.arity × Fin B.arity) := [(B.first,B.second)]
  have he : labeledCutPairs G P = [p] := rfl
  have located : ∀ ab ∈ labeledCutPairs G P, (cut.side ab.1).isSome = (cut.side ab.2).isSome := by
    rw [he]
    intro ab hab
    rcases List.mem_singleton.mp hab with rfl
    rw [hc.1,hc.2.1]
  have odd : (-1 : ℝ)^((labeledCutPairs G P).countP fun ab =>
      decide (cut.side ab.1 ≠ cut.side ab.2)) = -1 := by
    simp [he,hc.2.2]
  have hlevel : G.level cut.index = pairMeet G (B.first,B.second) := by
    unfold pairMeet meetLevel
    rw [cut.common_of_crosses p.1 p.2 hc]
  rw [restoredScalarPair_eq_colorMoment dom]
  exact (payCut G cut P (by change 1 ≤ 4; decide) located odd).trans_eq
    (congrArg (fun q : Level => cutCost D 8 * (varianceMap D q : ℝ)) hlevel)

theorem restoredScalarPair_abs_le_cut {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (dom : sourceTestDomain D K tag) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) (color : Fin 2) :
    |restoredScalarPair D B color| ≤ cutCost D 8 *
      (varianceMap D (pairMeet B.after.original (B.first,B.second)) : ℝ) :=
  restoredScalarPair_abs_le_cut_of_cut dom (colorMoment_pairs_abs_le_cut D clock mass) B color

end SKUpper.Route.MarkedHeat.ThirdNative
