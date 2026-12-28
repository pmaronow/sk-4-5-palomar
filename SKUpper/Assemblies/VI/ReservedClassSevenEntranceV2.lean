module
public import SKUpper.Assemblies.III.PhysicalSourceNativeForkV3
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
public import SKUpper.Marked.GenealogyShared

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
namespace SKUpper

private theorem reservedMapBind {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (κ : A → Measure B) (hκ : Measurable κ)
    (f : B → C) (hf : Measurable f) :
    (μ.bind κ).map f = μ.bind (fun y => (κ y).map f) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hf, Measure.map_map (Measure.measurable_map _ hf) hκ]
  rfl

private theorem reservedMeasurableTaggedKernel {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (κ : A → Measure B) (hκ : Measurable κ) (hp : ∀ y, IsProbabilityMeasure (κ y)) :
    Measurable (fun y => (κ y).map (Prod.mk y)) := by
  let k : Kernel A B := ⟨κ, hκ⟩
  let _ : IsMarkovKernel k := ⟨hp⟩
  have he (y : A) : (Kernel.id ×ₖ k) y = (κ y).map (Prod.mk y) := by
    ext E hE
    rw [Kernel.id_prod_apply' _ _ hE, Measure.map_apply measurable_prodMk_left hE]
    rfl
  exact (funext he) ▸ (Kernel.id ×ₖ k).measurable

private theorem reservedTreeFieldAtSchedule {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (semigroup : RowSemigroupStatement) (q : ℕ → Level) (hq : Antitone q)
    (hk : Marked.RecordKernelsOn R q) (T : FiniteTerminalGenealogy d)
    (a : SpinAddress T) (g : Couplings m) (x : Fin m → ℝ) (j : ℕ) (hj : j ≤ d) :
    (treeContinuation R g q T x).map (fun y => fieldAlong R q T a x y (q j)) =
      edgeEndpoint R g (q d) (q j) x := by
  induction T generalizing x with
  | leaf =>
    have hj₀ : j = 0 := by omega
    subst j
    let _ := (hk (.leaf : FiniteTerminalGenealogy 0)).2 g x
    rw [Marked.edgeEndpoint_self]
    simp only [fieldAlong, Measure.map_const, measure_univ, one_smul]
  | fork T U ihT ihU =>
    cases a with
    | inl a =>
      let _ := (hk T).2 g x
      let _ := (hk U).2 g x
      have hread : Measurable (fun y => fieldAlong R q T a x y (q j)) :=
        (measurable_fieldAlong R q T a (q j)).comp (measurable_const.prodMk measurable_id)
      simp only [fieldAlong, Sum.elim_inl, treeContinuation]
      change ((treeContinuation R g q T x).prod (treeContinuation R g q U x)).map
        ((fun y => fieldAlong R q T a x y (q j)) ∘ Prod.fst) = _
      rw [← Measure.map_map hread measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      exact ihT a x hj
    | inr a =>
      let _ := (hk T).2 g x
      let _ := (hk U).2 g x
      have hread : Measurable (fun y => fieldAlong R q U a x y (q j)) :=
        (measurable_fieldAlong R q U a (q j)).comp (measurable_const.prodMk measurable_id)
      simp only [fieldAlong, Sum.elim_inr, treeContinuation]
      change ((treeContinuation R g q T x).prod (treeContinuation R g q U x)).map
        ((fun y => fieldAlong R q U a x y (q j)) ∘ Prod.snd) = _
      rw [← Measure.map_map hread measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
      exact ihU a x hj
  | @advance d U ih =>
    by_cases hroot : j = d + 1
    · subst j
      let _ := (hk (.advance U)).2 g x
      have hread : (fun y => fieldAlong R q (.advance U) a x y (q (d+1))) = fun _ => x :=
        funext fun y => fieldAlong_before_entry R q hq (.advance U) a x y _ le_rfl
      rw [hread, Marked.edgeEndpoint_self, Measure.map_const, measure_univ, one_smul]
    have hj' : j ≤ d := by omega
    let u := q (d+1)
    let v := q d
    let w := q j
    let μ := freshEdge R g u v x
    let step := fun b : VectorBrownianSample m => edgeField R u x b v
    let F := fun b => treeContinuation R g q U (step b)
    have hstep : Measurable step :=
      (measurable_edgeField_fixed R u v).comp (measurable_const.prodMk measurable_id)
    have hF : Measurable F := (hk U).1.comp (measurable_const.prodMk hstep)
    have hTag := reservedMeasurableTaggedKernel F hF fun b => (hk U).2 g (step b)
    let read := fun y => fieldAlong R q (.advance U) a x y w
    have hread : Measurable read :=
      (measurable_fieldAlong R q (.advance U) a w).comp (measurable_const.prodMk measurable_id)
    change (μ.bind (fun b => (F b).map (Prod.mk b))).map read = edgeEndpoint R g u w x
    rw [reservedMapBind _ _ hTag _ hread]
    have hmap (b : VectorBrownianSample m) : ((F b).map (Prod.mk b)).map read =
        edgeEndpoint R g v w (step b) := by
      rw [Measure.map_map hread measurable_prodMk_left]
      by_cases hwv : w ≤ v
      · have he : w = v := le_antisymm hwv (hq hj')
        have hconst : read ∘ Prod.mk b = fun _ => step b := by
          funext y
          change fieldAlong R q (.advance U) a x (b,y) w = step b
          rw [he]
          change fieldAlong R q (.advance U) a x (b,y) (q d) = edgeField R (q (d+1)) x b (q d)
          simp only [fieldAlong, le_rfl, ite_true, observedSegment, min_self, max_eq_right (hq (Nat.le_succ d))]
        let _ := (hk U).2 g (step b)
        change _ = edgeEndpoint R g v w (step b)
        rw [hconst, he, Marked.edgeEndpoint_self, Measure.map_const, measure_univ, one_smul]
      · have hrec : read ∘ Prod.mk b = fun y => fieldAlong R q U a (step b) y w := by
          funext y
          change fieldAlong R q (.advance U) a x (b,y) w = fieldAlong R q U a (step b) y w
          simp only [fieldAlong, show ¬w ≤ q d from hwv, ite_false]
          rfl
        rw [hrec]
        exact ih a (step b) hj'
    simp_rw [hmap]
    have hclock (i : Fin m) : Measurable (R.clock i) := (hR.2.2.2 i).2.1.measurable
    have hE : Measurable (edgeEndpoint R g v w) :=
      (Marked.measurable_edgeEndpoint R hclock).comp
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    have hh : μ.bind (fun b => edgeEndpoint R g v w (step b)) =
        (edgeEndpoint R g u v x).bind (edgeEndpoint R g v w) := by
      change μ.bind (edgeEndpoint R g v w ∘ step) = (μ.map step).bind (edgeEndpoint R g v w)
      unfold Measure.bind
      rw [Measure.map_map hE hstep]
    rw [hh]
    exact (semigroup m R hR g u v w x (hq (Nat.le_succ d)) (hq hj')).2

theorem reservedObservedTree_scheduleEntranceV2 (D : Trial) (row : RowKernelStatement)
    (semigroup : RowSemigroupStatement) {k l : ℕ} (G : OriginalTree k)
    (path : Fin l → Fin k) (marks : Fin l → Level) (slot : Fin l) (j : ℕ)
    (hj : j ≤ G.depth) (hm : marks slot = G.level j) :
    (observedTreeLaw (physicalRow D) G path marks).map
      (fun y => (y.1, y.2.2 slot)) = physicalSourceForkState D (marks slot) := by
  let R := physicalRow D
  let hR := physicalSourceRow_admissible D
  let hk : Marked.RecordKernelsOn R G.level := Marked.recordKernelsOn_of_rowKernel R G.level row hR G.schedule.2.1 G.schedule.1
  let law := fun g => treeContinuation R g G.level G.tree 0
  have hLaw : Measurable law := (hk G.tree).1.comp (measurable_id.prodMk measurable_const)
  let read := fun z : Couplings D.N × Records (VectorBrownianSample D.N) (Configuration D.N) G.tree =>
    (z.1, fieldAlong R G.level G.tree (G.labels (path slot)) 0 z.2 (marks slot))
  have hRead : Measurable read := measurable_fst.prodMk
    ((measurable_fieldAlong R G.level G.tree (G.labels (path slot)) (marks slot)).comp
      (measurable_const.prodMk measurable_snd))
  let observe : Couplings D.N × Records (VectorBrownianSample D.N) (Configuration D.N) G.tree →
      ObservedTreeSample D.N k l := fun z =>
    (z.1, (fun i => spinAt (G.labels i) z.2),
      (fun h => fieldAlong R G.level G.tree (G.labels (path h)) 0 z.2 (marks h)))
  have hObserve : Measurable observe := measurable_fst.prodMk ((Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd).prodMk
    (Measurable.of_eval fun h => (measurable_fieldAlong R G.level G.tree (G.labels (path h)) (marks h)).comp
      (measurable_const.prodMk measurable_snd)))
  have hTag := reservedMeasurableTaggedKernel law hLaw fun g => (hk G.tree).2 g 0
  change ((rawLaw R G.level G.tree).map observe).map (fun y => (y.1,y.2.2 slot)) = _
  have hProj : Measurable (fun y : ObservedTreeSample D.N k l => (y.1, y.2.2 slot)) :=
    measurable_fst.prodMk ((measurable_pi_apply slot).comp measurable_snd.snd)
  rw [Measure.map_map hProj hObserve]
  change ((rowRoot R).bind (fun g => (law g).map (Prod.mk g))).map read = _
  rw [reservedMapBind _ _ hTag _ hRead]
  unfold physicalSourceForkState
  apply congrArg ((rowRoot R).bind)
  funext g
  rw [Measure.map_map hRead measurable_prodMk_left]
  let f := fun y => fieldAlong R G.level G.tree (G.labels (path slot)) 0 y (marks slot)
  have hF : Measurable f := (measurable_fieldAlong R G.level G.tree (G.labels (path slot))
    (marks slot)).comp (measurable_const.prodMk measurable_id)
  change (law g).map (Prod.mk g ∘ f) = _
  rw [← Measure.map_map measurable_prodMk_left hF]
  have hStep : (law g).map f = edgeEndpoint R g 0 (marks slot) 0 := by
    dsimp only [law, f]
    rw [hm]
    simpa only [G.schedule.2.2] using
      reservedTreeFieldAtSchedule R hR semigroup G.level G.schedule.1 hk G.tree
        (G.labels (path slot)) g 0 j hj
  rw [hStep]

end SKUpper
