module
public import HeatPruneCompact
public import HeatJointPower

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical Topology BigOperators

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape MarkedNames SKRow.Schedule Signed Cavity

variable {n : ℕ} {X : Type}

theorem GridTree.trim_witness (keep : X → Prop) (q : ℕ → ClockLevel) {j : ℕ} (T : GridTree X j)
    (U : CompactTree X) (hU : (T.compact q).trimKeep keep = some U) :
    ∃ B : GridTree X j, B.compact q = U ∧ B.expand = prune keep j T.expand := by
  have hc := GridTree.compact_trimKeep q keep T
  rw [hU] at hc
  cases h : GridTree.trimKeep keep T with
  | none =>
    rw [h] at hc
    cases hc
  | some B =>
    rw [h,Option.map_some] at hc
    refine ⟨B,Option.some.inj hc,?_⟩
    have he := GridTree.expand_trimKeep keep T
    rw [h] at he
    exact he

namespace CompactRow

variable (Q : CompactRow n)

def namedEndpoint (μ : Paper.ParisiMeasure) (M : Finset X) (F : Assignment (Configuration (n+1)) M → ℝ)
    (T : CompactTree X) : ℝ :=
  endpointValue Q.physicalModel μ Q.floor id (fun t _ σ => F (readNames M t σ)) T

theorem namedEndpoint_tendsto {K : Type*} {l : Filter K} [l.IsCountablyGenerated]
    {μ : K → Paper.ParisiMeasure} {ν : Paper.ParisiMeasure} (hμ : Tendsto μ l (𝓝 ν))
    (M : Finset X) (F : Assignment (Configuration (n+1)) M → ℝ) (T : CompactTree X) :
    Tendsto (fun j => Q.namedEndpoint (μ j) M F T) l (𝓝 (Q.namedEndpoint ν M F T)) := by
  let f : EndpointObservable (n+1) X := fun t _ σ => F (readNames M t σ)
  have hc : clockTendsto l (shapeOf T).1 (fun _ => (shapeOf T).2) (shapeOf T).2 :=
    (clockTendsto_iff _ _ _).mpr tendsto_const_nhds
  unfold namedEndpoint
  simpa only [realize_shapeOf] using endpointValue_tendsto Q.physicalModel Q.floor hμ
    monotone_id rfl continuous_id (fun _ => f) f (shapeOf T).1 hc (fun _ => tendsto_const_nhds)

set_option backward.isDefEq.respectTransparency false in
theorem grid_namedEndpoint (G : GridLaw) (hFloor : G.floor=Q.floor) (t : GridTree X (G.steps+2))
    (M : Finset X) (F : Assignment (Configuration (n+1)) M → ℝ)
    (ht : ∀ x∈M, (labels (G.steps+2) t.expand).count x=1) :
    let P := Q.schedule G
    let Z := (P.actualCascade (X := X) (fun _ _ => 1) 1).rootNormalizer P.rootIndex
    Z⁻¹*P.jointValue (fun _ _ => 1) M F 1 t.expand 0 = Q.namedEndpoint G.profile M F (t.compact G.clock) := by
  let P := Q.schedule G
  let Z := (P.actualCascade (X := X) (fun _ _ => 1) 1).rootNormalizer P.rootIndex
  have hZ : 0<Z := Cascade.rootNormalizer_pos _ _
  change Z⁻¹*P.jointValue (fun _ _ => 1) M F 1 t.expand 0 = _
  rw [P.full_joint_endpoint Q.beta_pos.ne' Q.time_range.2 t M F ht]
  change Z⁻¹*(Z*(∫ z, F (readNames M (GridTree.shape t) z) ∂spinLaw Q.physicalModel
    (Paper.parisiSchemeMeasure G.scheme) G.floor (GridTree.shape t) (GridTree.clockTuple (schemeClock G.scheme) t))) = _
  unfold namedEndpoint
  rw [← mul_assoc,inv_mul_cancel₀ hZ.ne',one_mul,G.scheme_profile,G.schemeClock_eq,hFloor,
    ← GridTree.realize_clockTuple (q := G.clock),
    endpointValue_ordered _ _ _ _ _ _ _ (GridTree.ordered_clockTuple G.clock_antitone t 0 (G.clock _).property.1)]
  simp only [mapClocks_id]

theorem trimmedGrid_namedEndpoint (G : GridLaw) (hFloor : G.floor=Q.floor) (t : GridTree X (G.steps+2))
    (M : Finset X) (F : Assignment (Configuration (n+1)) M → ℝ)
    (ht : ∀ x∈M, (labels (G.steps+2) t.expand).count x=1) (U : CompactTree X)
    (hU : (t.compact G.clock).trimKeep (fun x => x∈M) = some U) :
    Q.namedEndpoint G.profile M F (t.compact G.clock) = Q.namedEndpoint G.profile M F U := by
  let P := Q.schedule G
  obtain ⟨B,hB,hBp⟩ := GridTree.trim_witness (fun x => x∈M) G.clock t U hU
  have hCt (x : X) (hx : x∈M) : (labels (G.steps+2) B.expand).count x=1 := by
    rw [hBp,labels_prune]
    simpa [count_filter,hx] using ht x hx
  have hP : prune (fun x => x∈M) P.rootIndex t.expand = prune (fun x => x∈M) P.rootIndex B.expand := by
    rw [hBp,prune_idempotent]
  rw [← hB,← Q.grid_namedEndpoint G hFloor t M F ht,← Q.grid_namedEndpoint G hFloor B M F hCt,
    P.jointValue_one_prune F 1 hP]

theorem trimmed_namedEndpoint (μ : Paper.ParisiMeasure) (hμ : μ ∈ scalarFloor Q.floor)
    (hν : ∀ q, parisiFreeMeasure μ Q.floor {q}=0) (M : Finset X) (F : Assignment (Configuration (n+1)) M → ℝ)
    (T U : CompactTree X) (ho : T.orderedForks) (ht : ∀ x∈M, T.labels.count x=1)
    (hU : T.trimKeep (fun x => x∈M) = some U) :
    Q.namedEndpoint μ M F T = Q.namedEndpoint μ M F U := by
  let S := insert 0 (insert 1 T.forkNodes)
  let profiles := FRSB.preservingMeasure μ S
  have hM : Tendsto profiles atTop (𝓝 μ) := FRSB.tendsto_preservingMeasure μ S
  have hTj := Q.namedEndpoint_tendsto hM M F T
  have hUj := Q.namedEndpoint_tendsto hM M F U
  apply tendsto_nhds_unique_of_eventuallyEq hTj hUj
  apply Eventually.of_forall
  intro j
  let G := GridLaw.preserving μ Q.floor Q.floor_range hμ (hν 0) (hν 1) S (by simp [S]) (by simp [S]) j
  have hS : T.forkNodes ⊆ G.nodes := by
    intro q hq
    exact GridLaw.mem_preservingNodes S (by simp [S]) (by simp [S]) j (by simp [S,hq])
  obtain ⟨B,hB⟩ := CompactTree.GridNodes.embed_root G.toGridNodes T hS ho
  let J : GridTree X (G.steps+2) := cast (congrArg (GridTree X) G.steps_add_two.symm) B
  have hJ : J.compact G.clock=T := (GridTree.compact_cast G.clock G.steps_add_two.symm B).trans hB
  have hCt (x : X) (hx : x∈M) : (labels (G.steps+2) J.expand).count x=1 := by
    rw [← GridTree.labels_compact G.clock J,hJ]
    exact ht x hx
  have h' := Q.trimmedGrid_namedEndpoint G rfl J M F hCt U (by rwa [hJ])
  rw [hJ] at h'
  exact h'

end CompactRow
end
end SKSharp.Heat
