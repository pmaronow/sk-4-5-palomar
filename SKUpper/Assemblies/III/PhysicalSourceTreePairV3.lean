module
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
public import FourPapersCommon.FiniteObservationTreePairPruning

@[expose] public section
noncomputable section
open MeasureTheory FourPapersCommon FiniteTerminalGenealogy FiniteObservationPruning
namespace SKUpper
open QuantitativePaper

private theorem treeContinuation_prune_to_pair {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hR : Marked.RecordKernelsOn R q) {T U : FiniteTerminalGenealogy d}
    (P : FiniteObservationPruning T U) (g : Couplings m) (x : Fin m → ℝ) :
    (treeContinuation R g q T x).map (project P) = treeContinuation R g q U x := by
  induction P generalizing x with
  | refl T => exact Measure.map_id
  | @advance d T U P ih =>
    let a := q (d + 1)
    let b := q d
    let F := fun w => treeContinuation R g q T (edgeField R a x w b)
    let G := fun w => treeContinuation R g q U (edgeField R a x w b)
    have hm : Measurable (fun w => edgeField R a x w b) :=
      (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
    have hm' : Measurable (fun w => (g, edgeField R a x w b)) := measurable_const.prodMk hm
    simpa only [treeContinuation, project, Measure.map_id, id_eq, F, G, a, b] using
      map_bind_record (freshEdge R g a b x) F G id (project P) measurable_id
        (measurable_project P) ((hR T).1.comp hm') ((hR U).1.comp hm')
        (fun _ => (hR T).2 _ _) (fun _ => (hR U).2 _ _) (fun _ => ih _)
  | @fork d T₁ T₂ U₁ U₂ P Q ihP ihQ =>
    have := (hR T₁).2 g x
    have := (hR T₂).2 g x
    simp only [treeContinuation, project]
    rw [← Measure.map_prod_map _ _ (measurable_project P) (measurable_project Q), ihP, ihQ]
  | @left d T U W P ih =>
    have := (hR W).2 g x
    simp only [treeContinuation, project]
    rw [← Measure.map_map (measurable_project P) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, ih]
  | @right d T U W P ih =>
    have := (hR T).2 g x
    have := (hR W).2 g x
    simp only [treeContinuation, project]
    rw [← Measure.map_map (measurable_project P) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, ih]

private theorem rawLaw_prune_to_pair {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (hR : Marked.RecordKernelsOn R q) {T U : FiniteTerminalGenealogy d}
    (P : FiniteObservationPruning T U) :
    (rawLaw R q T).map (Prod.map id (project P)) = rawLaw R q U := by
  let F := fun g => treeContinuation R g q T 0
  let G := fun g => treeContinuation R g q U 0
  have hm : Measurable (fun g : Couplings m => (g, (0 : Fin m → ℝ))) :=
    measurable_id.prodMk measurable_const
  simpa only [rawLaw, Measure.map_id, id_eq, F, G] using
    map_bind_record (rowRoot R) F G id (project P) measurable_id (measurable_project P)
      ((hR T).1.comp hm) ((hR U).1.comp hm) (fun _ => (hR T).2 _ _) (fun _ => (hR U).2 _ _)
      (fun g => treeContinuation_prune_to_pair R q hR P g 0)

theorem physicalSourceTreePairV3_of_deps (hrow : RowKernelStatement)
    (hchain : PhysicalSourcePrunedChainV3Statement) : PhysicalSourceTreePairV3Statement := by
  intro D K tag hD l G i j hij
  let R := physicalRow D
  let T := G.tree
  let q := G.level
  have hR : Marked.RecordKernelsOn R q := Marked.recordKernelsOn_of_rowKernel R q hrow (physicalSourceRow_admissible D)
    G.schedule.2.1 G.schedule.1
  let a := G.labels i
  let b := G.labels j
  obtain ⟨P, pr, hlevel, hobs⟩ := exists_observationPairPruning
    (E := VectorBrownianSample D.N) (S := Configuration D.N) T a b
    (fun h => hij (G.labels.injective h))
  let read := fun y : Couplings D.N × Records (VectorBrownianSample D.N) (Configuration D.N) P.tree =>
    P.spins y.2
  let spin := fun (y : Couplings D.N × Records (VectorBrownianSample D.N) (Configuration D.N) T)
    (i : Fin l) => spinAt (E := VectorBrownianSample D.N) (G.labels i) y.2
  have hread : Measurable read := P.measurable_spins.comp measurable_snd
  have hspin : Measurable spin := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin T (G.labels i)).comp measurable_snd
  let pick := fun (s : Fin l → Configuration D.N) => (s i, s j)
  have hpick : Measurable pick := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hfun : pick ∘ spin = read ∘ Prod.map id (project pr) := by
    funext y
    exact (congrFun hobs y.2).symm
  change ((rawLaw R q T).map spin).map pick = _
  rw [Measure.map_map hpick hspin, hfun,
    ← Measure.map_map hread (measurable_id.prodMap (measurable_project pr)),
    rawLaw_prune_to_pair R q hR pr]
  have hCollapse := hchain D K tag hD G.depth q G.schedule.1 G.schedule.2.1 G.schedule.2.2 P
  change (rawLaw R q P.tree).map read = _ at hCollapse
  rw [hCollapse, hlevel]
  rfl

end SKUpper
