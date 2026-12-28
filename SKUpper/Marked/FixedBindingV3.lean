module
public import SKUpper.Marked.FixedBindingV2
public import SKUpper.Marked.GenealogyObservations

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace SKUpper.Marked

open FourPapersCommon QuantitativePaper

def fixedNativeFiniteRead {m k u l : ℕ} (row : CascadeRow m) (G : OriginalTree k)
    (draw : Fin u → Fin k) (path : Fin l → Fin u) (mark : Fin l → Level)
    (z : RepresentativeNativeSample m G) : ObservedTreeSample m u l :=
  (z.1, (fun a => spinAt (E := VectorBrownianSample m) (S := Configuration m) (G.labels (draw a)) z.2),
    fun h => fieldAlong row G.level G.tree (G.labels (draw (path h))) 0 z.2 (mark h))

theorem measurable_fixedNativeFiniteRead {m k u l : ℕ} (row : CascadeRow m) (G : OriginalTree k)
    (draw : Fin u → Fin k) (path : Fin l → Fin u) (mark : Fin l → Level) :
    Measurable (fixedNativeFiniteRead row G draw path mark) := by
  refine measurable_fst.prodMk ((Measurable.of_eval fun a => ?_).prodMk
    (Measurable.of_eval fun h => ?_))
  · exact (measurable_observationLeafSpin G.tree (G.labels (draw a))).comp measurable_snd
  · exact (measurable_fieldAlong row G.level G.tree (G.labels (draw (path h))) (mark h)).comp
      (measurable_const.prodMk measurable_snd)

theorem map_fixedNativeFiniteRead {m k u l : ℕ} (row : CascadeRow m) (G : OriginalTree k)
    (draw : Fin u → Fin k) (path : Fin l → Fin u) (mark : Fin l → Level) :
    (rawLaw row G.level G.tree).map (fixedNativeFiniteRead row G draw path mark) =
      (observedTreeLaw row G (draw ∘ path) mark).map (fun z => (z.1,z.2.1 ∘ draw,z.2.2)) := by
  let project := fun z : ObservedTreeSample m k l => (z.1,z.2.1 ∘ draw,z.2.2)
  have hp : Measurable project := measurable_fst.prodMk
    ((Measurable.of_eval fun i => (measurable_pi_apply (draw i)).comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  change _ = ((rawLaw row G.level G.tree).map (fixedNativeFiniteRead row G id (draw ∘ path) mark)).map project
  rw [Measure.map_map hp (measurable_fixedNativeFiniteRead row G id (draw ∘ path) mark)]
  rfl

structure FixedNativePieceV3 {I B : Type} [MeasurableSpace I] [MeasurableSpace B]
    {m : ℕ} (row : CascadeRow m) (k u l : ℕ) (P : PayingHistory I B) where
  piece : Set I
  measurable_piece : MeasurableSet piece
  supported : ∀ᵐ i ∂P.law, i ∈ piece
  tree : I → OriginalTree k
  entryLevel : I → Level
  stem : I → Fin k
  sideCount : I → ℕ
  side : (i : I) → Fin (sideCount i) → Fin k
  sideLeavesStem : ∀ i a, side i a ≠ stem i
  draw : I → Fin u → Fin k
  path : Fin l → Fin u
  mark : I → Fin l → Level
  data : (i : I) → RepresentativeNativeSample m (tree i) → B
  measurable_data : ∀ i ∈ piece, Measurable (data i)
  tests : I → ObservedTreeSample m u l → ℝ × ℝ
  measurable_tests : Measurable (Function.uncurry tests)
  jointTestLaw : ∀ i ∈ piece, P.testLaw i = (rawLaw row (tree i).level (tree i).tree).map
    (fun z => (data i z, tests i (fixedNativeFiniteRead row (tree i) (draw i) path (mark i) z)))

namespace FixedNativePieceV3

variable {I B Ω : Type} [MeasurableSpace I] [MeasurableSpace B]
    {m k u l : ℕ} {row : CascadeRow m} {P : PayingHistory I B}
    (F : FixedNativePieceV3 row k u l P)

abbrev finite (i : I) := fixedNativeFiniteRead row (F.tree i) (F.draw i) F.path (F.mark i)

@[instance_reducible] def rawPrefix (X : (i : I) → Ω → RepresentativeNativeSample m (F.tree i)) (i : I) (q : Level) :
    MeasurableSpace Ω :=
  let T := F.tree i
  revealedRawPrefix (fun x => (X i x).1)
    (fun r x => fieldAlong row T.level T.tree (T.labels (F.stem i)) 0 (X i x).2 r)
    (F.sideCount i) (fun a => meetLevel T.level (T.labels (F.stem i)) (T.labels (F.side i a)))
    (fun a x => spinAt (E := VectorBrownianSample m) (S := Configuration m)
      (T.labels (F.side i a)) (X i x).2) q

end FixedNativePieceV3

structure FixedRawObservation {I Ω B : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace B] {m k u l : ℕ} {row : CascadeRow m} {P : PayingHistory I B}
    (F : FixedNativePieceV3 row k u l P) (Q : ProbabilityMeasure Ω) where
  sample : (i : I) → Ω → RepresentativeNativeSample m (F.tree i)
  measurable_sample : ∀ i ∈ F.piece, Measurable (sample i)
  measurable_finite : Measurable (fun z : I × Ω => F.finite z.1 (sample z.1 z.2))
  genuineLaw : ∀ i ∈ F.piece,
    (Q : Measure Ω).map (sample i) = rawLaw row (F.tree i).level (F.tree i).tree

namespace FixedRawObservation

variable {I Ω B : Type} [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace B]
    {m k u l : ℕ} {row : CascadeRow m} {P : PayingHistory I B}
    {F : FixedNativePieceV3 row k u l P} {Q : ProbabilityMeasure Ω} (X : FixedRawObservation F Q)

abbrev data (i : I) (x : Ω) : B := F.data i (X.sample i x)
abbrev tests (i : I) (x : Ω) : ℝ × ℝ := F.tests i (F.finite i (X.sample i x))
abbrev first (i : I) (x : Ω) : ℝ := (X.tests i x).1
abbrev terminal (i : I) (x : Ω) : ℝ := (X.tests i x).2

theorem measurable_tests : Measurable (Function.uncurry X.tests) :=
  F.measurable_tests.comp (measurable_fst.prodMk X.measurable_finite)

theorem finiteLaw {i : I} (hi : i ∈ F.piece) :
    (Q : Measure Ω).map (fun x => F.finite i (X.sample i x)) =
      (observedTreeLaw row (F.tree i) (F.draw i ∘ F.path) (F.mark i)).map
        (fun z => (z.1,z.2.1 ∘ F.draw i,z.2.2)) := by
  change (Q : Measure Ω).map (F.finite i ∘ X.sample i) = _
  rw [← Measure.map_map (measurable_fixedNativeFiniteRead row (F.tree i) (F.draw i) F.path (F.mark i))
    (X.measurable_sample i hi), X.genuineLaw i hi, map_fixedNativeFiniteRead]

theorem jointTestLaw {i : I} (hi : i ∈ F.piece) :
    (Q : Measure Ω).map (fun x => (X.data i x,X.first i x,X.terminal i x)) = P.testLaw i := by
  let read := fun z : RepresentativeNativeSample m (F.tree i) => (F.data i z, F.tests i (F.finite i z))
  have htest : Measurable (F.tests i) := F.measurable_tests.comp (measurable_const.prodMk measurable_id)
  have hread : Measurable read := (F.measurable_data i hi).prodMk
    (htest.comp (measurable_fixedNativeFiniteRead row _ _ _ _))
  change (Q : Measure Ω).map (read ∘ X.sample i) = P.testLaw i
  rw [← Measure.map_map hread (X.measurable_sample i hi), X.genuineLaw i hi, F.jointTestLaw i hi]

end FixedRawObservation

structure BoundFixedReceiverOnV3 {I Ω Γ B E : Type} [MeasurableSpace I] [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {m n k u l : ℕ} {row : CascadeRow m} {modelRow : CascadeRow n} {P : PayingHistory I B}
    (F : FixedNativePieceV3 row k u l P) (R : RetainedData I Ω Γ B) (X : FixedRawObservation F R.actual)
    (H : RepresentativeHistory R.model modelRow E)
    (G : FixedReceivingExperiment (I := I) (Ω := Ω) (B := B) H) (v : I → B → ℝ) : Prop where
  receiver : FixedReceiverOn R F.piece X.terminal (G.terminal ∘ H.sample) v
  plan : G.plan.realized H
  paying : R.pay = P.law
  modelRawPrefix : R.modelRawPrefix = H.rawPrefix
  modelDataMeasurable : Measurable (Function.uncurry G.data)
  modelTerminalMeasurable : Measurable G.terminal
  designated : DesignatedReceiverOn R F.piece G.entry G.departure X.data
    (fun i x => G.data i (H.sample x)) X.terminal X.terminal
  actualPrefix : ∀ i ∈ F.piece,
    G.entry i = augmentedPast (R.actual : Measure Ω) (F.rawPrefix X.sample i) (F.entryLevel i)
  orderedJointLaw : ∀ i ∈ F.piece,
    (R.actual : Measure Ω).map (fun x => (R.observe i x,X.first i x,X.terminal i x)) = P.testLaw i
  entryConditional : ∀ i ∈ F.piece,
    (R.actual : Measure Ω)[X.terminal i | G.entry i] =ᵐ[(R.actual : Measure Ω)]
      (fun x => v i (R.observe i x))

set_option maxHeartbeats 800000 in

theorem boundFixedReceiverOnV3_of_kernels
    {I Ω Γ B E : Type} [MeasurableSpace I] [mΩ : MeasurableSpace Ω]
    [mΓ : MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {m n k u l : ℕ} {row : CascadeRow m} {modelRow : CascadeRow n} {P : PayingHistory I B}
    (F : FixedNativePieceV3 row k u l P) (R : RetainedData I Ω Γ B) (X : FixedRawObservation F R.actual)
    (H : RepresentativeHistory R.model modelRow E)
    (G : FixedReceivingExperiment (I := I) (Ω := Ω) (B := B) H)
    (hpay : R.pay = P.law) (hplan : G.plan.realized H) (hmodelPrefix : R.modelRawPrefix = H.rawPrefix)
    (hdata : Measurable (Function.uncurry G.data)) (hterminal : Measurable G.terminal)
    (hmodelInt : Integrable (G.terminal ∘ H.sample) (R.model : Measure Γ))
    (hdesignated : DesignatedReceiverOn R F.piece G.entry G.departure X.data
      (fun i x => G.data i (H.sample x)) X.terminal X.terminal)
    (hactualPrefix : ∀ i ∈ F.piece,
      G.entry i = augmentedPast (R.actual : Measure Ω) (F.rawPrefix X.sample i) (F.entryLevel i))
    (K : Kernel (I × B) ℝ) [IsMarkovKernel K]
    (Ksep : (i : I) → @Kernel B ℝ (R.separatorField i) inferInstance)
    (hK : ∀ i b, Ksep i b = K (i,b))
    (hmatch : ∀ i ∈ F.piece, (R.actual : Measure Ω).map (R.observe i) =
      (R.model : Measure Γ).map (R.represent i))
    (hactual : ∀ i ∈ F.piece, Integrable (X.terminal i) (R.actual : Measure Ω) ∧
      JointTerminalLaw (R.actual : Measure Ω) (R.observe i) (X.terminal i) (K.sectR i))
    (hmodel : ∀ i ∈ F.piece, @JointTerminalLaw Γ B mΓ (R.separatorField i)
      (R.model : Measure Γ) (R.represent i) (G.terminal ∘ H.sample) (Ksep i)) :
    BoundFixedReceiverOnV3 F R X H G (fun i b => ∫ r, r ∂K (i,b)) := by
  let v := fun i b => ∫ r, r ∂K (i,b)
  have hY : Measurable (Function.uncurry X.terminal) := X.measurable_tests.snd
  have hsupport : ∀ᵐ i ∂ R.pay, i ∈ F.piece := hpay ▸ F.supported
  have hfix : FixedReceiverOn R F.piece X.terminal (G.terminal ∘ H.sample) v :=
    fixedReceiverOn_of_kernels R F.measurable_piece hsupport X.terminal (G.terminal ∘ H.sample)
      hY hmodelInt K Ksep hK hmatch hactual hmodel
  refine ⟨hfix,hplan,hpay,hmodelPrefix,hdata,hterminal,hdesignated,hactualPrefix,?_,?_⟩
  · intro i hi
    rw [(hdesignated i hi).2.2.1]
    exact X.jointTestLaw hi
  · intro i hi
    let μ := (R.actual : Measure Ω)
    have hSub : actualSeparator R i ≤ R.actualField i := by
      rw [R.actualDataField]
      exact sup_le_sup (MeasurableSpace.comap_mono (R.separatorSub i)) le_rfl
    have hComplete := R.actualSub i
    obtain ⟨_,_,hFull,_⟩ := hfix.2.2.2.2.2 i hi
    have hMean : StronglyMeasurable[(R.separatorField i).comap (R.observe i)]
        (fun x => v i (R.observe i x)) := by
      have hB : StronglyMeasurable[R.separatorField i] (fun b => ∫ r, r ∂Ksep i b) :=
        StronglyMeasurable.integral_kernel (κ := Ksep i) stronglyMeasurable_id
      simpa only [hK, Function.comp_def, v] using hB.comp_measurable (comap_measurable (R.observe i))
    have hI : Integrable (fun x => v i (R.observe i x)) μ := integrable_condExp.congr hFull
    have hTower : μ[μ[X.terminal i | R.actualField i] | actualSeparator R i] =ᵐ[μ]
        μ[X.terminal i | actualSeparator R i] := condExp_condExp_of_le hSub hComplete
    rw [← (hdesignated i hi).1]
    exact hTower.symm.trans ((condExp_congr_ae hFull).trans
      (.of_eq (condExp_of_stronglyMeasurable (hSub.trans hComplete) (hMean.mono le_sup_left) hI)))

theorem BoundFixedReceiverOnV3.conditionalExpectations
    {I Ω Γ B E : Type} [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace B] [MeasurableSpace E]
    {m n k u l : ℕ} {row : CascadeRow m} {modelRow : CascadeRow n} {P : PayingHistory I B}
    {F : FixedNativePieceV3 row k u l P} {R : RetainedData I Ω Γ B} {X : FixedRawObservation F R.actual}
    {H : RepresentativeHistory R.model modelRow E}
    {G : FixedReceivingExperiment (I := I) (Ω := Ω) (B := B) H} {v : I → B → ℝ}
    (h : BoundFixedReceiverOnV3 F R X H G v) {i : I} (hi : i ∈ F.piece) :
    (R.actual : Measure Ω)[X.terminal i | R.actualField i] =ᵐ[(R.actual : Measure Ω)]
      (fun x => v i (R.observe i x)) ∧
    (R.actual : Measure Ω)[X.terminal i |
      augmentedPast (R.actual : Measure Ω) (F.rawPrefix X.sample i) (F.entryLevel i)]
      =ᵐ[(R.actual : Measure Ω)] (fun x => v i (R.observe i x)) ∧
    (R.model : Measure Γ)[G.terminal ∘ H.sample | R.modelPrefix (G.departure i)] =ᵐ[(R.model : Measure Γ)]
      (fun x => v i (R.represent i x)) := by
  obtain ⟨_,_,ha,hm⟩ := h.receiver.2.2.2.2.2 i hi
  exact ⟨ha,h.actualPrefix i hi ▸ h.entryConditional i hi,(h.designated i hi).2.1 ▸ hm⟩

end SKUpper.Marked
