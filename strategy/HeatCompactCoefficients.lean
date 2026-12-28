module
public import HeatCompactRow

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Topology BigOperators Classical Nat

namespace SKSharp.Heat.CompactRow
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} (Q : CompactRow n) {O : Type} [Fintype O]

def coefficient (μ : Paper.ParisiMeasure) (w : CompactWeights) (F : (O → Configuration n) → ℝ)
    (L : (O → Bool) → ℝ) (T : CompactTree (Name O)) (A : Labels) : ℝ :=
  CompactTree.run w 0 (tags marks A) T
    (fun t => cumulant (fun b U => Q.m μ L b U t) A * Q.W μ F L false A ∅ t)

theorem grid_W (grid : GridLaw) (hfloor : grid.floor=Q.floor)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (b : Bool) {A U : Labels} (hU : U ⊆ A)
    (t : GridTree (Name O) (grid.steps+2)) (ht : valid (grid.steps+2) A t.expand) :
    ((Q.schedule grid).normalizer (O := O) 1)⁻¹*(Q.schedule grid).W F L b A U t.expand 1 =
      Q.W grid.profile F L b A U (t.compact grid.clock) := by
  have he := (Q.schedule grid).full_W_compact F L Q.beta_pos.ne' Q.time_range.2 b hU t ht
  change _ = endpointValue Q.physicalModel (Paper.parisiSchemeMeasure grid.scheme) grid.floor id
    (fullObservable Q.alpha Q.center F L b A U) (t.compact (schemeClock grid.scheme)) at he
  rwa [grid.scheme_profile,grid.schemeClock_eq,hfloor] at he

theorem grid_m (grid : GridLaw) (hfloor : grid.floor=Q.floor)
    (L : (O → Bool) → ℝ) (b : Bool) {A U : Labels} (hU : U ⊆ A)
    (t : GridTree (Name O) (grid.steps+2)) (ht : valid (grid.steps+2) A t.expand) :
    (Q.schedule grid).scalarMoment L t.expand b U =
      Q.m grid.profile L b U (t.compact grid.clock) := by
  have he := (Q.schedule grid).scalar_moment_compact L Q.scalarRate_pos b hU t ht
  change _ = endpointValue Q.scalarModel ((Paper.parisiSchemeMeasure grid.scheme).map Q.levelClock) grid.floor Q.levelClock
    (scalarObservable L b U) (t.compact (schemeClock grid.scheme)) at he
  rwa [grid.scheme_profile,grid.schemeClock_eq,hfloor] at he

theorem grid_coefficient (grid : GridLaw) (hfloor : grid.floor=Q.floor)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) (A : Labels)
    (t : GridTree (Name O) (grid.steps+2)) (ht : valid (grid.steps+2) ∅ t.expand) :
    let D := (Q.schedule grid).finiteMarkedNormalized F L Q.n_pos Q.alpha_pos.ne' t.expand ht
    D.K.apply A t.expand (fun s => cumulant (D.m s) A * D.W false A ∅ s 1) =
      Q.coefficient grid.profile grid.weight F L (t.compact grid.clock) A := by
  let P := Q.schedule grid
  let D := P.finiteMarkedNormalized F L Q.n_pos Q.alpha_pos.ne' t.expand ht
  let M (s : P.MarkTree O) := cumulant (D.m s) A * D.W false A ∅ s 1
  let H (u : CompactTree (Name O)) := cumulant (fun b U => Q.m grid.profile L b U u) A * Q.W grid.profile F L false A ∅ u
  have hMass : P.mass = grid.mass := funext (grid.rowSchedule_mass _ _ _ _ _ _ _ _ _)
  have hK : D.K = Cavity.Kernel.ofChoices P.mass P.rootIndex (P.mass P.rootIndex) (marks (O := O)) := rfl
  change D.K.apply A t.expand M = CompactTree.run grid.weight 0 (tags marks A) (t.compact grid.clock) H
  rw [hK,Cavity.apply_choices,hMass,← GridTree.run_expand]
  have hH : grid.steps+2 ≤ grid.compactGrid.height := grid.steps_add_two.le
  have h0 : grid.compactGrid.lower (grid.steps+2) = 0 := by
    change grid.clock (min (grid.steps+2+1) grid.height) = 0
    rw [grid.steps_add_two,min_eq_right (by omega),grid.clock_height]
  have he := GridTree.run_compact grid.compactGrid (tags marks A) t hH H
  change GridTree.run grid.mass (tags marks A) t (fun u => H (u.compact grid.clock)) =
    CompactTree.run grid.weight (grid.compactGrid.lower (grid.steps+2)) (tags marks A) (t.compact grid.clock) H at he
  rw [h0] at he
  rw [← he]
  apply GridTree.run_valid grid.mass A t ht
  intro u hu
  change cumulant (P.scalarMoment L u.expand) A * ((P.normalizer (O := O) 1)⁻¹ *
      P.W F L false A ∅ u.expand 1) = _
  change _ = cumulant (fun b U => Q.m grid.profile L b U (u.compact grid.clock)) A * Q.W grid.profile F L false A ∅ (u.compact grid.clock)
  rw [Q.grid_W grid hfloor F L false (Finset.empty_subset _) u hu]
  congr 1
  exact Cavity.cumulant_congr (fun b U hU => Q.grid_m grid hfloor L b hU u hu)

variable {K : Type*} {l : Filter K} [l.IsCountablyGenerated]
variable {profiles : K → Paper.ParisiMeasure} {μ : Paper.ParisiMeasure}

omit [Fintype O] in
theorem coefficient_tendsto (hμ : Tendsto profiles l (𝓝 μ)) {ν : Measure ClockLevel} [IsFiniteMeasure ν]
    (hν : ∀ p, ν {p} = 0) (R : K → ClockLevel → ClockLevel) (hR : ∀ k, Measurable (R k))
    (hRt : ∀ q, Tendsto (fun k => R k q) l (𝓝 q))
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 1 ≤ G) (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ G)
    (T : CompactTree (Name O)) (A : Labels) :
    Tendsto (fun k => Q.coefficient (profiles k) (.ofFree Q.floor (ν.map (R k))) F L T A) l
      (𝓝 (Q.coefficient μ (.ofFree Q.floor ν) F L T A)) := by
  let X := Q.coefficientTests hμ F L hC hG hF hL A
  have h : clockTendsto l (shapeOf T).1 (fun _ => (shapeOf T).2) (shapeOf T).2 :=
    (clockTendsto_iff _ _ _).mpr tendsto_const_nhds
  have hm := X.run_converge hν R hR hRt Q.floor 0 (tags marks A) (shapeOf T).1 h
  exact (by simpa only [realize_shapeOf] using hm : _)

omit [Fintype O] in
theorem W_tendsto (hμ : Tendsto profiles l (𝓝 μ)) (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ)
    (b : Bool) (A U : Labels) (T : CompactTree (Name O)) :
    Tendsto (fun k => Q.W (profiles k) F L b A U T) l (𝓝 (Q.W μ F L b A U T)) := by
  let f := fullObservable Q.alpha Q.center F L b A U
  have hc : clockTendsto l (shapeOf T).1 (fun _ => (shapeOf T).2) (shapeOf T).2 :=
    (clockTendsto_iff _ _ _).mpr tendsto_const_nhds
  simpa only [realize_shapeOf] using endpointValue_tendsto Q.physicalModel Q.floor hμ
    monotone_id rfl continuous_id (fun _ => f) f (shapeOf T).1 hc (fun _ => tendsto_const_nhds)

end
end SKSharp.Heat.CompactRow
