module
public import SKUpper.Marked.BindingV2

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter

namespace SKUpper.Marked

structure FixedNativePiece {I B : Type} [MeasurableSpace I] [MeasurableSpace B]
    {m : ℕ} (row : CascadeRow m) (k u l : ℕ) (P : PayingHistory I B) where
  piece : Set I
  measurable_piece : MeasurableSet piece
  supported : ∀ᵐ i ∂P.law, i ∈ piece
  tree : I → OriginalTree k
  draw : I → Fin u → Fin k
  path : Fin l → Fin u
  mark : I → Fin l → Level
  read : I → ObservedTreeSample m u l → B × ℝ × ℝ
  measurable_read : Measurable (Function.uncurry read)
  jointTestLaw : ∀ i ∈ piece, P.testLaw i =
    ((observedTreeLaw row (tree i) (draw i ∘ path) (mark i)).map
      (fun z => (z.1,z.2.1 ∘ draw i,z.2.2))).map (read i)

namespace FixedNativePiece

variable {I B Ω : Type} [MeasurableSpace I] [MeasurableSpace B] [MeasurableSpace Ω]
    {m k u l : ℕ} {row : CascadeRow m} {P : PayingHistory I B}
    (F : FixedNativePiece row k u l P)

abbrev data : I → ObservedTreeSample m u l → B := fun i x => (F.read i x).1
abbrev first (X : I → Ω → ObservedTreeSample m u l) : I → Ω → ℝ :=
  fun i x => (F.read i (X i x)).2.1
abbrev terminal : I → ObservedTreeSample m u l → ℝ := fun i x => (F.read i x).2.2

end FixedNativePiece

structure FixedReceivingExperiment {I Ω Γ B E : Type}
    [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace E]
    {n : ℕ} {Q : ProbabilityMeasure Γ} {row : CascadeRow n}
    (H : RepresentativeHistory Q row E) where
  plan : RepresentativePlan E
  entry : I → MeasurableSpace Ω
  departure : I → Level
  data : I → H.Sample → B
  terminal : H.Sample → ℝ

def BoundFixedReceiverOnV2 {I Ω Γ B E : Type} [MeasurableSpace I] [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSpace B] [MeasurableSpace E]
    {m n k u l : ℕ} {row : CascadeRow m} {modelRow : CascadeRow n} {P : PayingHistory I B}
    (F : FixedNativePiece row k u l P) (R : RetainedData I Ω Γ B)
    (X : I → Ω → ObservedTreeSample m u l) (H : RepresentativeHistory R.model modelRow E)
    (G : FixedReceivingExperiment (I := I) (Ω := Ω) (B := B) H) (v : I → B → ℝ) : Prop :=
  BoundFixedReceiverOn R F.piece row modelRow F.tree F.draw F.path F.mark X F.data F.terminal
    H G.data G.terminal (fun i x => F.terminal i (X i x)) (G.terminal ∘ H.sample) v ∧
  G.plan.realized H ∧ R.pay = P.law ∧
  DesignatedReceiverOn R F.piece G.entry G.departure (fun i x => F.data i (X i x))
    (fun i x => G.data i (H.sample x)) (fun i x => F.terminal i (X i x))
    (fun i x => F.terminal i (X i x)) ∧
  ∀ i ∈ F.piece,
    (R.actual : Measure Ω).map
      (fun x => (R.observe i x, F.first X i x, F.terminal i (X i x))) = P.testLaw i ∧
    (R.actual : Measure Ω)[(fun x => F.terminal i (X i x)) | G.entry i] =ᵐ[(R.actual : Measure Ω)]
      (fun x => v i (R.observe i x))

set_option maxHeartbeats 800000 in

theorem boundFixedReceiverOnV2_of_kernels
    {I Ω Γ B E : Type} [MeasurableSpace I] [mΩ : MeasurableSpace Ω]
    [mΓ : MeasurableSpace Γ] [mB : MeasurableSpace B] [MeasurableSpace E]
    {m n k u l : ℕ} {row : CascadeRow m} {modelRow : CascadeRow n} {P : PayingHistory I B}
    (F : FixedNativePiece row k u l P) (R : RetainedData I Ω Γ B)
    (X : I → Ω → ObservedTreeSample m u l) (H : RepresentativeHistory R.model modelRow E)
    (G : FixedReceivingExperiment (I := I) (Ω := Ω) (B := B) H)
    (hpay : R.pay = P.law) (hplan : G.plan.realized H) (hprefix : R.modelRawPrefix = H.rawPrefix)
    (hX : Measurable (Function.uncurry X)) (hdata : Measurable (Function.uncurry G.data))
    (hterminal : Measurable G.terminal)
    (hmodelInt : Integrable (G.terminal ∘ H.sample) (R.model : Measure Γ))
    (hread : ∀ i ∈ F.piece,
      (R.actual : Measure Ω).map (X i) =
        (observedTreeLaw row (F.tree i) (F.draw i ∘ F.path) (F.mark i)).map
          (fun z => (z.1,z.2.1 ∘ F.draw i,z.2.2)))
    (hdesignated : DesignatedReceiverOn R F.piece G.entry G.departure (fun i x => F.data i (X i x))
      (fun i x => G.data i (H.sample x)) (fun i x => F.terminal i (X i x))
      (fun i x => F.terminal i (X i x)))
    (K : Kernel (I × B) ℝ) [IsMarkovKernel K]
    (Ksep : (i : I) → @Kernel B ℝ (R.separatorField i) inferInstance)
    (hK : ∀ i b, Ksep i b = K (i,b))
    (hmatch : ∀ i ∈ F.piece, (R.actual : Measure Ω).map (R.observe i) =
      (R.model : Measure Γ).map (R.represent i))
    (hactual : ∀ i ∈ F.piece, Integrable (fun x => F.terminal i (X i x)) (R.actual : Measure Ω) ∧
      JointTerminalLaw (R.actual : Measure Ω) (R.observe i) (fun x => F.terminal i (X i x)) (K.sectR i))
    (hmodel : ∀ i ∈ F.piece, @JointTerminalLaw Γ B mΓ (R.separatorField i)
      (R.model : Measure Γ) (R.represent i) (G.terminal ∘ H.sample) (Ksep i)) :
    BoundFixedReceiverOnV2 F R X H G (fun i b => ∫ r, r ∂K (i,b)) := by
  let Y := fun i x => F.terminal i (X i x)
  let v := fun i b => ∫ r, r ∂K (i,b)
  have hY : Measurable (Function.uncurry Y) :=
    F.measurable_read.snd.snd.comp (measurable_fst.prodMk hX)
  have hsupport : ∀ᵐ i ∂ R.pay, i ∈ F.piece := hpay ▸ F.supported
  have hfix : FixedReceiverOn R F.piece Y (G.terminal ∘ H.sample) v :=
    fixedReceiverOn_of_kernels R F.measurable_piece hsupport Y (G.terminal ∘ H.sample) hY hmodelInt
      K Ksep hK hmatch hactual hmodel
  refine ⟨⟨hfix,hprefix,hX,F.measurable_read.fst,F.measurable_read.snd.snd,hdata,hterminal,fun _ => rfl,
    ?_⟩,hplan,hpay,hdesignated,?_⟩
  · intro i hi
    obtain ⟨_,_,ho,hr,_⟩ := hdesignated i hi
    exact ⟨hread i hi,fun x => ⟨congrFun ho x,rfl⟩,fun x => congrFun hr x⟩
  · intro i hi
    obtain ⟨hs,_,ho,_,_⟩ := hdesignated i hi
    have hx : Measurable (X i) := hX.comp (measurable_const.prodMk measurable_id)
    have hti : Measurable (F.read i) := F.measurable_read.comp (measurable_const.prodMk measurable_id)
    have hTest : (R.actual : Measure Ω).map
      (fun x => (R.observe i x, F.first X i x, F.terminal i (X i x))) = P.testLaw i := by
      rw [ho]
      change (R.actual : Measure Ω).map (F.read i ∘ X i) = P.testLaw i
      rw [← Measure.map_map hti hx, hread i hi, F.jointTestLaw i hi]
    refine ⟨hTest,?_⟩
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
    have hTower : μ[μ[Y i | R.actualField i] | actualSeparator R i] =ᵐ[μ] μ[Y i | actualSeparator R i] :=
      condExp_condExp_of_le hSub hComplete
    rw [← hs]
    exact hTower.symm.trans ((condExp_congr_ae hFull).trans
      (.of_eq (condExp_of_stronglyMeasurable (hSub.trans hComplete) (hMean.mono le_sup_left) hI)))

theorem BoundFixedReceiverOnV2.conditionalExpectations
    {I Ω Γ B E : Type} [MeasurableSpace I] [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace B] [MeasurableSpace E]
    {m n k u l : ℕ} {row : CascadeRow m} {modelRow : CascadeRow n} {P : PayingHistory I B}
    {F : FixedNativePiece row k u l P} {R : RetainedData I Ω Γ B}
    {X : I → Ω → ObservedTreeSample m u l} {H : RepresentativeHistory R.model modelRow E}
    {G : FixedReceivingExperiment (I := I) (Ω := Ω) (B := B) H} {v : I → B → ℝ}
    (h : BoundFixedReceiverOnV2 F R X H G v) {i : I} (hi : i ∈ F.piece) :
    (R.actual : Measure Ω)[(fun x => F.terminal i (X i x)) | R.actualField i] =ᵐ[(R.actual : Measure Ω)]
      (fun x => v i (R.observe i x)) ∧
    (R.actual : Measure Ω)[(fun x => F.terminal i (X i x)) | G.entry i] =ᵐ[(R.actual : Measure Ω)]
      (fun x => v i (R.observe i x)) ∧
    (R.model : Measure Γ)[G.terminal ∘ H.sample | R.modelPrefix (G.departure i)] =ᵐ[(R.model : Measure Γ)]
      (fun x => v i (R.represent i x)) := by
  obtain ⟨_,_,ha,hm⟩ := h.1.1.2.2.2.2.2 i hi
  exact ⟨ha,(h.2.2.2.2 i hi).2,(h.2.2.2.1 i hi).2.1 ▸ hm⟩

end SKUpper.Marked
