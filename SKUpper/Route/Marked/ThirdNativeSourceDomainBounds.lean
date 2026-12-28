module
public import SKUpper.Route.Marked.ThirdNativeFactorEndpoint
public import SKUpper.Route.Marked.ThirdNativeScalarCut

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy
open scoped BigOperators Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

set_option backward.isDefEq.respectTransparency false

private theorem scalarFactor_abs_le_one_of_cutDomain {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (dom : sourceTestDomain D K trial) (law : ScalarCutDomain D)
    {k : ℕ} (H : HistoryTree k) (P : Fin 2 → List (Fin k × Fin k)) :
    |scalarFactorValue D H P| ≤ 1 := by
  unfold scalarFactorValue
  rw [zeroColors_product dom,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (law.pairs_unit H.original (P 1))).trans
    (law.pairs_unit H.original (P 0))

set_option maxHeartbeats 950000 in

theorem factorEndpointOn_of_sourceDomain {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (endpoint : PhysicalSourceEndpointStatement) : FactorEndpointOn D := by
  intro original color ds pay allocated
  let law := scalarCutDomain dom
  let k := fun t : Fin ds.length => (ds.get t).raw.arity
  let H := fun t : Fin ds.length => (ds.get t).raw.history
  let pairs := factorTestsPair ds
  let high := fun t : Fin ds.length => factorTagPairs (ds.get t)
  let P := fun t => allocatedRoster pay t (pairs t) color (high t)
  have payCut : TwoColorCutOn D := ScalarCutDomain.twoColors_cut dom law
  have unit {n : ℕ} (J : HistoryTree n) (Q : Fin 2 → List (Fin n × Fin n)) :
      |scalarFactorValue D J Q| ≤ 1 := scalarFactor_abs_le_one_of_cutDomain dom law J Q
  have read (t : Fin ds.length) :
      originalTestValue D (sourceFace 0 0) (ds.get t).raw.history.original (ds.get t).raw.scalarTest =
        scalarFactorValue D (H t) (P t) := factor_scalar_eq_allocated ds pay allocated t
  apply factorTests_endpoint_of_cut dom endpoint ds pay allocated
  · simp_rw [read]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun t _ => abs_nonneg _) (fun t _ => unit (H t) (P t))
  · intro z low above
    simp_rw [read]
    have higher (t : Fin ds.length) (c : Fin 2) (e : EndPair (k t)) (he : e ∈ high t c) :
        z < pairMeet (H t).original e := (factorTagPairs_level (ds.get t) c he).symm ▸ above
    exact (allocatedFactors_low_or_threeChildren_of_cut payCut unit k H pay pairs color high z
      (factorTestsPair_distinct ds pay allocated) low higher (factorTests_color_length ds pay)).imp_right
      (fun ⟨t,h⟩ => ⟨(ds.get t).raw,List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩,h⟩)

end SKUpper.Route.MarkedHeat.ThirdNative
