module
public import SKUpper.Route.Marked.FiniteSourceGaussianHeat
public import SKUpper.Route.Marked.NativeHeatReceiver
public import SKUpper.Route.Marked.ClockHeatSupport

noncomputable section
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.Marked.IncidentSpatial Set

namespace SKUpper.Route.MarkedHeat

@[expose] public def NativeFiniteTraceBalance (D : Trial) : Prop :=
  ∀ {k : ℕ} (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2)
    (σ : Fin k → SourceSpin D) (j : ℕ) (x : ℝ), x ∈ Ioo 0 1 →
      let M := sourceMesh H.original
      let η := sourceAxis ζ color x
      let R := M.row (twoProbeRow D η) j
      let P := sourceSpinAtomV4 D σ
      ∃ G : OriginalTree k, G.level 1 = 1 ∧
        (∀ i l, meetLevel G.level (G.labels i) (G.labels l) =
          meetLevel (M.tree H.original j).level ((M.tree H.original j).labels i) ((M.tree H.original j).labels l)) ∧
        (∀ i < G.depth, Disjoint (range (M.round j)) (Ioo (G.level (i+1)) (G.level i))) ∧
        finiteIncidentAtomTraceV5 D H η color σ j x + finiteClockAtomTrace D H G η color σ j x =
          rootNormalizer R * (incidentVariance D / 2 * nativeFiveSum (roundedTrialV5 D M j) (gridSource D H j)
            (fun B => graftMeetObservation D R B B.after.original (defectObservation D P color)))

public theorem nativeInteriorAtomHeat_of_traceBalance (D : Trial) (K : Constants D.β) (tag : TrialClass)
    (dom : sourceTestDomain D K tag) (balance : NativeFiniteTraceBalance D) : NativeInteriorAtomHeat D := by
  intro k H hk ζ color σ j x hx
  obtain ⟨G,_,hm,hs,price⟩ := balance H hk ζ color σ j x hx
  have h := finiteSourceGaussianAtom_hasDerivAt D K tag dom H G ζ color σ j hm hs hx
  dsimp only at h ⊢
  rw [price] at h
  exact h

public theorem normalizedResponse_of_nativeTraceBalance
    (balances : ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass),
      sourceTestDomain D K tag → NativeFiniteTraceBalance D) :
    NormalizedMarkedResponseV2Statement ∧ ProtectedMixedComparisonStatement :=
  normalizedResponse_of_nativeInterior fun D K tag dom =>
    nativeInteriorAtomHeat_of_traceBalance D K tag dom (balances D K tag dom)

end SKUpper.Route.MarkedHeat
