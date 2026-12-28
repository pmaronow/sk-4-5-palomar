module
public import SKUpper.Route.Marked.ClockRefinementPathLaw

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open SKUpper.Marked SKUpper.Subdivision

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Route.MarkedHeat

abbrev NativePathObservations (m : ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  SpinAddress T → Configuration m × (Level → Fin m → ℝ)

@[reducible] def firstTerminalLeaf : {d : ℕ} → (T : FiniteTerminalGenealogy d) → SpinAddress T
  | _, .leaf => ()
  | _, .advance T => firstTerminalLeaf T
  | _, .fork T _ => .inl (firstTerminalLeaf T)

private theorem firstTerminalLeaf_pad {d : ℕ} (T : FiniteTerminalGenealogy d) (n : ℕ) :
    firstTerminalLeaf (observationTreePad T n) = observationPadLeafEmbed T n (firstTerminalLeaf T) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem firstTerminalLeaf_refine (pad : ℕ → ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    firstTerminalLeaf (observationRefineTree pad T) = observationRefinementLeafEmbed pad T (firstTerminalLeaf T) := by
  induction T with
  | leaf => rfl
  | @advance d T ih =>
    change firstTerminalLeaf (observationTreePad (observationRefineTree pad T) (pad d)) =
      observationPadLeafEmbed (observationRefineTree pad T) (pad d) (observationRefinementLeafEmbed pad T (firstTerminalLeaf T))
    rw [firstTerminalLeaf_pad,ih]
  | fork T U ihT ihU => exact congrArg Sum.inl ihT

@[reducible] def nativePathEndpointRecord {m : ℕ} (q : ℕ → Level) : {d : ℕ} → (T : FiniteTerminalGenealogy d) →
    NativePathObservations m T → Records (Fin m → ℝ) (Configuration m) T
  | _, .leaf => fun A => (A ()).1
  | _, @FiniteTerminalGenealogy.advance d T => fun A =>
    ((A (firstTerminalLeaf T)).2 (q d),nativePathEndpointRecord q T A)
  | _, .fork T U => fun A =>
    (nativePathEndpointRecord q T (A ∘ Sum.inl),nativePathEndpointRecord q U (A ∘ Sum.inr))

theorem measurable_nativePathEndpointRecord {m d : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy d) :
    Measurable (nativePathEndpointRecord (m:=m) q T) := by
  induction T with
  | leaf => exact (measurable_pi_apply ()).fst
  | @advance d T ih =>
    exact ((measurable_pi_apply (q d)).comp (measurable_pi_apply (firstTerminalLeaf T)).snd).prodMk ih
  | fork T U ihT ihU =>
    exact (ihT.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l))).prodMk
      (ihU.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inr l)))

private theorem nativePathEndpointRecord_padBlock {m d : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy d)
    (n : ℕ) (A : NativePathObservations m (.advance (observationTreePad T n))) :
    observationBlockCollapse T n (nativePathEndpointRecord q (.advance (observationTreePad T n)) A) =
      ((A (observationPadLeafEmbed T n (firstTerminalLeaf T))).2 (q d),
        nativePathEndpointRecord q T (A ∘ observationPadLeafEmbed T n)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih A

theorem nativePathEndpointRecord_refinementProject {m d : ℕ} (pad : ℕ → ℕ) (q p : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (hMatch : ∀ j ≤ d, p (observationRefinementDepth pad j) = q j)
    (A : NativePathObservations m (observationRefineTree pad T)) :
    observationRefinementProject pad T (nativePathEndpointRecord p (observationRefineTree pad T) A) =
      nativePathEndpointRecord q T (A ∘ observationRefinementLeafEmbed pad T) := by
  induction T with
  | leaf => rfl
  | fork T U ihT ihU => exact Prod.ext (ihT hMatch (A ∘ Sum.inl)) (ihU hMatch (A ∘ Sum.inr))
  | @advance d T ih =>
    let e := observationRefinementLeafEmbed pad T
    let b := observationPadLeafEmbed (observationRefineTree pad T) (pad d)
    have hlaw := nativePathEndpointRecord_padBlock p (observationRefineTree pad T) (pad d) A
    change Prod.map id (observationRefinementProject pad T)
      (observationBlockCollapse (observationRefineTree pad T) (pad d)
        (nativePathEndpointRecord p (.advance (observationTreePad (observationRefineTree pad T) (pad d))) A)) =
        ((A (b (e (firstTerminalLeaf T)))).2 (q d),nativePathEndpointRecord q T (A ∘ b ∘ e))
    rw [hlaw,hMatch d (Nat.le_succ d),firstTerminalLeaf_refine]
    exact Prod.ext rfl (ih (fun j hj => hMatch j (hj.trans (Nat.le_succ d))) (A ∘ b))

theorem sourceClockRefinement_endpointRecordLaw {m k : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (j : ℕ) :
    let C := sourceClockRefinement G j
    let J := C.refine G
    let read := fun {d : ℕ} (T : FiniteTerminalGenealogy d) (q : ℕ → Level) (r : RowRecords m T) =>
      nativePathEndpointRecord (m:=m) q T (observePaths R q T id 0 r)
    ((rawLaw R J.level J.tree).map (fun z => (z.1,read J.tree J.level z.2))).map
      (Prod.map id (observationRefinementProject C.padding G.tree)) =
      (rawLaw R G.level G.tree).map (fun z => (z.1,read G.tree G.level z.2)) := by
  intro C J _
  let e := observationRefinementLeafEmbed C.padding G.tree
  let A := fun z : RawSample m J.tree => (z.1,observePaths R J.level J.tree e 0 z.2)
  let B := fun z : RawSample m G.tree => (z.1,observePaths R G.level G.tree id 0 z.2)
  let F := Prod.map (id : Couplings m → Couplings m) (nativePathEndpointRecord (m:=m) G.level G.tree)
  let W := fun z : RawSample m J.tree => (z.1,nativePathEndpointRecord J.level J.tree (observePaths R J.level J.tree id 0 z.2))
  let P := Prod.map (id : Couplings m → Couplings m)
    (observationRefinementProject (E:=Fin m → ℝ) (S:=Configuration m) C.padding G.tree)
  have hm {d : ℕ} (T : FiniteTerminalGenealogy d) (q : ℕ → Level) (l : SpinAddress T → SpinAddress T) : Measurable (observePaths (m:=m) R q T l 0) :=
    (measurable_observePaths R q T l).comp (measurable_const.prodMk measurable_id)
  have hA : Measurable A := measurable_fst.prodMk (((measurable_observePaths R J.level J.tree e).comp
    (measurable_const.prodMk measurable_id)).comp measurable_snd)
  have hB : Measurable B := measurable_fst.prodMk ((hm G.tree G.level id).comp measurable_snd)
  have hF : Measurable F := measurable_id.prodMap (measurable_nativePathEndpointRecord G.level G.tree)
  have hW : Measurable W := measurable_fst.prodMk ((measurable_nativePathEndpointRecord J.level J.tree).comp
    ((hm J.tree J.level id).comp measurable_snd))
  have hP : Measurable P := measurable_id.prodMap (measurable_observationRefinementProject C.padding G.tree)
  have law : (rawLaw R J.level J.tree).map A = (rawLaw R G.level G.tree).map B :=
    sourceClockRefinement_observePaths R hR G j
  have h := congrArg (fun μ => μ.map F) law
  rw [Measure.map_map hF hA,Measure.map_map hF hB] at h
  change ((rawLaw R J.level J.tree).map W).map P = (rawLaw R G.level G.tree).map (F ∘ B)
  rw [Measure.map_map hP hW,← h]
  apply congrArg (fun e => (rawLaw R J.level J.tree).map e)
  funext z
  have hmatch (p : ℕ) (_ : p ≤ G.depth) : J.level (observationRefinementDepth C.padding p) = G.level p := by
    change C.refinedLevel G.level (observationRefinementDepth C.padding p) = _
    rw [C.refinementDepth,C.oldLevel]
  exact Prod.ext rfl (nativePathEndpointRecord_refinementProject C.padding G.level J.level G.tree hmatch
    (observePaths R J.level J.tree id 0 z.2))

theorem sourceClockRefinement_observedTreeLaw {m k l : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (G : OriginalTree k) (j : ℕ) (path : Fin l → Fin k) (mark : Fin l → Level) :
    observedTreeLaw R ((sourceClockRefinement G j).refine G) path mark = observedTreeLaw R G path mark := by
  let C := sourceClockRefinement G j
  let J := C.refine G
  let e := observationRefinementLeafEmbed C.padding G.tree
  let u := fun z : RawSample m J.tree => (z.1,observePaths R J.level J.tree e 0 z.2)
  let v := fun z : RawSample m G.tree => (z.1,observePaths R G.level G.tree id 0 z.2)
  let φ := fun z : Couplings m × NativePathObservations m G.tree =>
    (z.1,(fun i : Fin k => (z.2 (G.labels i)).1),fun h : Fin l => (z.2 (G.labels (path h))).2 (mark h))
  have hφ : Measurable φ := measurable_fst.prodMk ((Measurable.of_eval fun i =>
    ((measurable_pi_apply (G.labels i)).comp measurable_snd).fst).prodMk (Measurable.of_eval fun h =>
      (measurable_pi_apply (mark h)).comp ((measurable_pi_apply (G.labels (path h))).comp measurable_snd).snd))
  have hu : Measurable u := measurable_fst.prodMk (((measurable_observePaths R J.level J.tree e).comp
    (measurable_const.prodMk measurable_id)).comp measurable_snd)
  have hv : Measurable v := measurable_fst.prodMk (((measurable_observePaths R G.level G.tree id).comp
    (measurable_const.prodMk measurable_id)).comp measurable_snd)
  have h := congrArg (fun μ => μ.map φ) (sourceClockRefinement_observePaths R hR G j)
  change ((rawLaw R J.level J.tree).map u).map φ = ((rawLaw R G.level G.tree).map v).map φ at h
  rw [Measure.map_map hφ hu,Measure.map_map hφ hv] at h
  exact h

end SKUpper.Route.MarkedHeat
