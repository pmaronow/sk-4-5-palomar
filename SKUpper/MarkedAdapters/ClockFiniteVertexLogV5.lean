module
public import FourPapersCommon.FiniteCascadeTerminalVertices
public import FourPapersCommon.FiniteCascadeVertexCharges
public import FourPapersCommon.FiniteObservationTerminalList

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy

namespace SKUpper.Marked.ClockRetained

private theorem terminalEnergy_eq_vertex_sum {S : Type} [Fintype S]
    (V : S → ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d) (H : FiniteStateField S)
    (z : Records (FiniteStateField S) S T) :
    finiteCascadeTreeTerminalEnergy V T H z =
      ((finiteCascadeTerminalVertices T (finiteCascadeRecordTerminalSpins T z)).map
        (fun e => (e.1.field H z) e.2 + V e.2)).sum := by
  induction T generalizing H with
  | leaf => simp [finiteCascadeTreeTerminalEnergy,finiteCascadeTerminalVertices,
      finiteCascadeRecordTerminalSpins,FiniteCascadeRecordVertex.field]
  | advance T ih =>
    simp only [finiteCascadeTreeTerminalEnergy,finiteCascadeTerminalVertices,finiteCascadeRecordTerminalSpins,
      List.map_map,Function.comp_def,FiniteCascadeRecordVertex.field]
    exact ih z.1 z.2
  | fork T U ihT ihU =>
    simp only [finiteCascadeTreeTerminalEnergy,finiteCascadeTerminalVertices,finiteCascadeRecordTerminalSpins,
      List.map_append,List.sum_append,List.map_map,Function.comp_def,FiniteCascadeRecordVertex.field]
    exact congrArg₂ (·+·) (ihT H z.1) (ihU H z.2)

theorem finiteClockLogWeight_eq_vertexSumsV5 {S I : Type} [Fintype S] [Fintype I]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    (V : S → ℝ) (a : ℕ → ℝ) (L : ℕ → FiniteStateGaussianInput I →L[ℝ] FiniteStateField S)
    (s : ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d) (H : FiniteStateField S)
    (z : Records (FiniteStateField S) S T) :
    s * finiteStateGaussianTerminalCascade V a L d H + finiteCascadeTreeLogDensity V a L T H z =
      ((observationLeaves T).map (fun i =>
        ((observationLeafVertex T i).field H z) (observationLeafSpin T i z) + V (observationLeafSpin T i z))).sum -
      ((finiteCascadeVertexCharges a s T).map (fun c => c.1 *
        finiteStateGaussianTerminalCascade V a L c.2.depth (c.2.field H z))).sum := by
  rw [finiteCascadeTreeLogDensity_add_root_eq, terminalEnergy_eq_vertex_sum,
    finiteCascadeTerminalVertices_eq_observationLeaves, ← finiteCascadeTreeFieldSum_eq_charge_sum,
    finiteCascadeTreeFieldSum_eq_vertex_sum]
  simp only [List.map_map,Function.comp_def]

end SKUpper.Marked.ClockRetained
