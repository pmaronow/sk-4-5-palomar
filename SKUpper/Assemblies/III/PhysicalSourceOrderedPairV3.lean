module
public import SKUpper.Assemblies.III.PhysicalSourceRecordMapV3
public import FourPapersCommon.FiniteObservationTreePairPruning

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace SKUpper
open FourPapersCommon QuantitativePaper

private theorem map_bind_measurable {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) {K : A → Measure B} (hK : Measurable K) {f : B → C} (hf : Measurable f) :
    (μ.bind K).map f = μ.bind (fun a => (K a).map f) := by
  ext s hs
  have hm : Measurable (fun a => (K a).map f) := (Measure.measurable_map f hf).comp hK
  rw [Measure.map_apply hf hs, Measure.bind_apply (hf hs) hK.aemeasurable,
    Measure.bind_apply hs hm.aemeasurable]
  simp_rw [Measure.map_apply hf hs]

private theorem bind_map_measurable {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) {f : A → B} (hf : Measurable f) {K : B → Measure C} (hK : Measurable K) :
    (μ.map f).bind K = μ.bind (K ∘ f) := by
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable, Measure.bind_apply hs (hK.comp hf).aemeasurable]
  exact lintegral_map ((Measure.measurable_coe hs).comp hK) hf

private theorem measurable_tag {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → Measure B} (hf : Measurable f) (h1 : ∀ a, IsProbabilityMeasure (f a)) :
    Measurable (fun a => (f a).map (Prod.mk a)) := by
  let K : Kernel A B := ⟨f, hf⟩
  have : IsMarkovKernel K := ⟨h1⟩
  have ht : (fun a => (f a).map (Prod.mk a)) = fun a => (Kernel.id ×ₖ K) a := by
    funext a
    ext s hs
    rw [Measure.map_apply measurable_prodMk_left hs, Kernel.id_prod_apply' _ _ hs]
    rfl
  rw [ht]
  exact Kernel.measurable _

private abbrev EndpointRecord (m : ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :=
  FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T

private theorem measurable_endpointKernel (_hK : RowKernelStatement) {m : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (a b : Level) (_hab : a ≤ b) :
    Measurable (edgeEndpoint R g a b) :=
  (Marked.measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.2.choose_spec.continuous.measurable)).comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

private theorem measurable_gibbs_at (hK : RowKernelStatement) {m : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) :
    Measurable (rowGibbs R g) := by
  let p := fun x : Fin m → ℝ => (g, x)
  have h : Measurable p :=
    measurable_const.prodMk measurable_id
  let f := fun z : Couplings m × (Fin m → ℝ) => rowGibbs R z.1 z.2
  have hf : Measurable f := (hK m R hR).2.1
  change Measurable (f ∘ p)
  exact hf.comp h

private def rowTailSpins {m : ℕ} (R : CascadeRow m) (g : Couplings m)
    (a : Level) (x : Fin m → ℝ) :=
  (edgeEndpoint R g a 1 x).bind (rowGibbs R g)

private theorem measurable_rowTailSpins (hK : RowKernelStatement) {m : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (a : Level) :
    Measurable (rowTailSpins R g a) := by
  have ha : a ≤ (1 : Level) := a.property.2
  exact (Measure.measurable_bind' (measurable_gibbs_at hK R hR g)).comp
    (measurable_endpointKernel hK R hR g a 1 ha)

private theorem probability_rowTailSpins (hK : RowKernelStatement) {m : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (a : Level) (x : Fin m → ℝ) :
    IsProbabilityMeasure (rowTailSpins R g a x) := by
  have ha : a ≤ (1 : Level) := a.property.2
  have : IsProbabilityMeasure (freshEdge R g a 1 x) := (hK m R hR).2.2.2.2.1 _ _ _ _ ha
  have : IsProbabilityMeasure (edgeEndpoint R g a 1 x) :=
    (Measure.isProbabilityMeasure_map_iff ((measurable_edgeField_fixed R a 1).comp
      (measurable_const.prodMk measurable_id)).aemeasurable).2 inferInstance
  refine ⟨?_⟩
  rw [rowTailSpins, Measure.bind_apply MeasurableSet.univ (measurable_gibbs_at hK R hR g).aemeasurable]
  simp_rw [fun y => ((hK m R hR).2.2.1 g y).measure_univ]
  simp

private theorem continuation_advance_map (hK : RowKernelStatement) {m d : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (U : FiniteTerminalGenealogy d) (x : Fin m → ℝ)
    {Y : Type*} [MeasurableSpace Y] {f : EndpointRecord m U → Y} (hf : Measurable f) :
    (treeContinuation R g q (.advance U) x).map (f ∘ Prod.snd) =
      (edgeEndpoint R g (q (d+1)) (q d) x).bind (fun y => (treeContinuation R g q U y).map f) := by
  let E := fun w => edgeField R (q (d+1)) x w (q d)
  let K := fun y => treeContinuation R g q U y
  have hE : Measurable E :=
    (measurable_edgeField_fixed R _ _).comp (measurable_const.prodMk measurable_id)
  have hK' : Measurable K :=
    ((hK m R hR).2.2.2.1 d q U).1.comp (measurable_const.prodMk measurable_id)
  have hK1 : ∀ w, IsProbabilityMeasure (K (E w)) :=
    fun w => ((hK m R hR).2.2.2.1 d q U).2 h0 hq g (E w)
  have hKE : Measurable (fun w => K (E w)) := hK'.comp hE
  have hKF : Measurable (fun y => (K y).map f) := (Measure.measurable_map f hf).comp hK'
  rw [treeContinuation]
  change ((freshEdge R g (q (d+1)) (q d) x).bind (fun w => (K (E w)).map (Prod.mk w))).map
    (f ∘ Prod.snd) = ((freshEdge R g (q (d+1)) (q d) x).map E).bind (fun y => (K y).map f)
  rw [map_bind_measurable _ (measurable_tag hKE hK1) (hf.comp measurable_snd),
    bind_map_measurable _ hE hKF]
  congr 1
  funext w
  rw [Measure.map_map (hf.comp measurable_snd) measurable_prodMk_left]
  rfl

private theorem fork_left_map (hK : RowKernelStatement) {m d : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (S T : FiniteTerminalGenealogy d) (x : Fin m → ℝ)
    {Y : Type*} [MeasurableSpace Y] {f : EndpointRecord m S → Y} (hf : Measurable f) :
    (treeContinuation R g q (.fork S T) x).map (f ∘ Prod.fst) =
      (treeContinuation R g q S x).map f := by
  have : IsProbabilityMeasure (treeContinuation R g q T x) :=
    ((hK m R hR).2.2.2.1 d q T).2 h0 hq g x
  rw [treeContinuation, ← Measure.map_map hf measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]

private theorem fork_right_map (hK : RowKernelStatement) {m d : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (S T : FiniteTerminalGenealogy d) (x : Fin m → ℝ)
    {Y : Type*} [MeasurableSpace Y] {f : EndpointRecord m T → Y} (hf : Measurable f) :
    (treeContinuation R g q (.fork S T) x).map (f ∘ Prod.snd) =
      (treeContinuation R g q T x).map f := by
  have : IsProbabilityMeasure (treeContinuation R g q S x) :=
    ((hK m R hR).2.2.2.1 d q S).2 h0 hq g x
  have : IsProbabilityMeasure (treeContinuation R g q T x) :=
    ((hK m R hR).2.2.2.1 d q T).2 h0 hq g x
  rw [treeContinuation, ← Measure.map_map hf measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]

private theorem continuation_spin (hK : RowKernelStatement) (hP : RowSemigroupStatement)
    {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (T : FiniteTerminalGenealogy d) (x : Fin m → ℝ)
    (i : SpinAddress T) :
    (treeContinuation R g q T x).map (spinAt (E := VectorBrownianSample m) i) =
      rowTailSpins R g (q d) x := by
  induction T generalizing x with
  | leaf =>
    change (treeContinuation R g q .leaf x).map id = _
    rw [treeContinuation, Measure.map_id, rowTailSpins, h0,
      Marked.edgeEndpoint_self, Measure.dirac_bind (measurable_gibbs_at hK R hR g)]
  | @advance d U ih =>
    rw [show spinAt (E := VectorBrownianSample m) (T := .advance U) i =
      spinAt (E := VectorBrownianSample m) (T := U) i ∘ Prod.snd from rfl]
    rw [continuation_advance_map hK R hR g q h0 hq U x (measurable_observationLeafSpin U i)]
    simp_rw [ih]
    have hd : q d ≤ (1 : Level) := (q d).property.2
    simp only [rowTailSpins]
    rw [← Measure.bind_bind
      (measurable_endpointKernel hK R hR g _ _ hd).aemeasurable
      (measurable_gibbs_at hK R hR g).aemeasurable,
      (hP m R hR g _ _ _ _ (hq (Nat.le_succ d)) hd).2]
  | fork S T ihS ihT =>
    cases i with
    | inl i =>
      rw [show spinAt (E := VectorBrownianSample m) (T := .fork S T) (.inl i) =
        spinAt (E := VectorBrownianSample m) (T := S) i ∘ Prod.fst from rfl,
        fork_left_map hK R hR g q h0 hq S T x (measurable_observationLeafSpin S i), ihS]
    | inr i =>
      rw [show spinAt (E := VectorBrownianSample m) (T := .fork S T) (.inr i) =
        spinAt (E := VectorBrownianSample m) (T := T) i ∘ Prod.snd from rfl,
        fork_right_map hK R hR g q h0 hq S T x (measurable_observationLeafSpin T i), ihT]

private def rowForkSpins {m : ℕ} (R : CascadeRow m) (g : Couplings m) (p : Level) (y : Fin m → ℝ) :=
  (rowTailSpins R g p y).prod (rowTailSpins R g p y)

private theorem measurable_rowForkSpins (hK : RowKernelStatement) {m : ℕ}
    (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (p : Level) :
    Measurable (rowForkSpins R g p) := by
  let K : Kernel (Fin m → ℝ) (Configuration m) :=
    ⟨_, measurable_rowTailSpins hK R hR g p⟩
  have : IsMarkovKernel K := ⟨probability_rowTailSpins hK R hR g p⟩
  have h : (fun y => (K ×ₖ K) y) = rowForkSpins R g p := by
    funext y
    exact Kernel.prod_apply K K y
  rw [← h]
  exact Kernel.measurable _

private theorem continuation_pair (hK : RowKernelStatement) (hP : RowSemigroupStatement)
    {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) (g : Couplings m) (q : ℕ → Level)
    (h0 : q 0 = 1) (hq : Antitone q) (T : FiniteTerminalGenealogy d) (x : Fin m → ℝ)
    (i j : SpinAddress T) (hij : i ≠ j) :
    (treeContinuation R g q T x).map (fun y =>
      (spinAt (E := VectorBrownianSample m) i y, spinAt (E := VectorBrownianSample m) j y)) =
      (edgeEndpoint R g (q d) (meetLevel q i j) x).bind
        (rowForkSpins R g (meetLevel q i j)) := by
  induction T generalizing x with
  | leaf => exact (hij (Subsingleton.elim _ _)).elim
  | @advance d U ih =>
    let f := fun y : EndpointRecord m U => (spinAt (E := VectorBrownianSample m) (T := U) i y,
      spinAt (E := VectorBrownianSample m) (T := U) j y)
    let p := meetLevel q (T := U) i j
    have hf : Measurable f :=
      (measurable_observationLeafSpin U i).prodMk (measurable_observationLeafSpin U j)
    change (treeContinuation R g q (.advance U) x).map (f ∘ Prod.snd) =
      (edgeEndpoint R g (q (d+1)) p x).bind (rowForkSpins R g p)
    rw [continuation_advance_map hK R hR g q h0 hq U x hf]
    have hsplit : observationCommonLevel U i j ≤ d := by
      obtain ⟨P, _, hp, _⟩ := exists_observationPairPruning
        (E := VectorBrownianSample m) (S := Configuration m) U i j hij
      rw [← hp]
      exact P.splitLevel_le
    have hd : q d ≤ p := hq hsplit
    have hx (y : Fin m → ℝ) : (treeContinuation R g q U y).map f =
        (edgeEndpoint R g (q d) p y).bind (rowForkSpins R g p) := ih y i j hij
    simp_rw [hx]
    rw [← Measure.bind_bind (measurable_endpointKernel hK R hR g _ _ hd).aemeasurable
      (measurable_rowForkSpins hK R hR g p).aemeasurable,
      (hP m R hR g _ _ _ _ (hq (Nat.le_succ d)) hd).2]
  | @fork d S T ihS ihT =>
    have hS : IsProbabilityMeasure (treeContinuation R g q S x) :=
      ((hK m R hR).2.2.2.1 d q S).2 h0 hq g x
    have hT : IsProbabilityMeasure (treeContinuation R g q T x) :=
      ((hK m R hR).2.2.2.1 d q T).2 h0 hq g x
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        let f := fun y : EndpointRecord m S => (spinAt (E := VectorBrownianSample m) i y,
          spinAt (E := VectorBrownianSample m) j y)
        change (treeContinuation R g q (.fork S T) x).map (f ∘ Prod.fst) = _
        rw [fork_left_map hK R hR g q h0 hq S T x
          ((measurable_observationLeafSpin S i).prodMk (measurable_observationLeafSpin S j))]
        exact ihS x i j (fun h => hij (congrArg Sum.inl h))
      | inr j =>
        let f := spinAt (E := VectorBrownianSample m) (S := Configuration m) (T := S) i
        let k := spinAt (E := VectorBrownianSample m) (S := Configuration m) (T := T) j
        change (treeContinuation R g q (.fork S T) x).map (Prod.map f k) =
          (edgeEndpoint R g (q d) (q d) x).bind (rowForkSpins R g (q d))
        rw [treeContinuation, ← Measure.map_prod_map _ _
          (measurable_observationLeafSpin S i) (measurable_observationLeafSpin T j),
          show (treeContinuation R g q S x).map f = _ from continuation_spin hK hP R hR g q h0 hq S x i,
          show (treeContinuation R g q T x).map k = _ from continuation_spin hK hP R hR g q h0 hq T x j,
          Marked.edgeEndpoint_self, Measure.dirac_bind (measurable_rowForkSpins hK R hR g _)]
        rfl
    | inr i =>
      cases j with
      | inl j =>
        let f := spinAt (E := VectorBrownianSample m) (S := Configuration m) (T := T) i
        let k := spinAt (E := VectorBrownianSample m) (S := Configuration m) (T := S) j
        change (treeContinuation R g q (.fork S T) x).map (Prod.map f k ∘ Prod.swap) =
          (edgeEndpoint R g (q d) (q d) x).bind (rowForkSpins R g (q d))
        rw [treeContinuation, ← Measure.map_map
          ((measurable_observationLeafSpin T i).prodMap (measurable_observationLeafSpin S j))
          measurable_swap, Measure.prod_swap, ← Measure.map_prod_map _ _
          (measurable_observationLeafSpin T i) (measurable_observationLeafSpin S j),
          show (treeContinuation R g q T x).map f = _ from continuation_spin hK hP R hR g q h0 hq T x i,
          show (treeContinuation R g q S x).map k = _ from continuation_spin hK hP R hR g q h0 hq S x j,
          Marked.edgeEndpoint_self, Measure.dirac_bind (measurable_rowForkSpins hK R hR g _)]
        rfl
      | inr j =>
        let f := fun y : EndpointRecord m T => (spinAt (E := VectorBrownianSample m) i y,
          spinAt (E := VectorBrownianSample m) j y)
        change (treeContinuation R g q (.fork S T) x).map (f ∘ Prod.snd) = _
        rw [fork_right_map hK R hR g q h0 hq S T x
          ((measurable_observationLeafSpin T i).prodMk (measurable_observationLeafSpin T j))]
        exact ihT x i j (fun h => hij (congrArg Sum.inr h))

private theorem physicalSpinsLaw_pair (hK : RowKernelStatement) (hP : RowSemigroupStatement)
    (D : Trial) (hR : AdmissibleRow (physicalRow D)) {l : ℕ} (G : OriginalTree l)
    (i j : Fin l) (hij : i ≠ j) :
    let q := meetLevel G.level (G.labels i) (G.labels j)
    (physicalSpinsLaw D G).map (fun spins => (spins i, spins j)) =
      (rowRoot (physicalRow D)).bind (fun g =>
        (edgeEndpoint (physicalRow D) g 0 q 0).bind (rowForkSpins (physicalRow D) g q)) := by
  classical
  intro q
  let R := physicalRow D
  let read := fun z : Couplings D.N × EndpointRecord D.N G.tree => fun k =>
    spinAt (E := VectorBrownianSample D.N) (G.labels k) z.2
  let pair := fun s : Fin l → Configuration D.N => (s i, s j)
  have hread : Measurable read := Measurable.of_eval fun k =>
    (measurable_observationLeafSpin G.tree (G.labels k)).comp measurable_snd
  have hpair : Measurable pair := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hK' : Measurable (fun g => treeContinuation R g G.level G.tree 0) :=
    ((hK _ R hR).2.2.2.1 _ _ _).1.comp (measurable_id.prodMk measurable_const)
  have hK1 : ∀ g, IsProbabilityMeasure (treeContinuation R g G.level G.tree 0) :=
    fun _ => ((hK _ R hR).2.2.2.1 _ _ _).2 G.schedule.2.1 G.schedule.1 _ _
  change ((rawLaw R G.level G.tree).map read).map pair = _
  rw [Measure.map_map hpair hread, rawLaw, map_bind_measurable _ (measurable_tag hK' hK1)
    (hpair.comp hread)]
  congr 1
  funext g
  rw [Measure.map_map (hpair.comp hread) measurable_prodMk_left]
  change (treeContinuation R g G.level G.tree 0).map (fun z =>
    (spinAt (E := VectorBrownianSample D.N) (G.labels i) z,
      spinAt (E := VectorBrownianSample D.N) (G.labels j) z)) = _
  rw [continuation_pair hK hP R hR g G.level G.schedule.2.1 G.schedule.1 G.tree 0
    (G.labels i) (G.labels j) (fun h => hij (G.labels.injective h)), G.schedule.2.2]

theorem physicalSourceTreePairV3_of_rowSemigroup (hrow : RowKernelStatement)
    (hpath : RowSemigroupStatement) : PhysicalSourceTreePairV3Statement := by
  intro D K tag hD l G i j hij
  let R := physicalRow D
  let q := meetLevel G.level (G.labels i) (G.labels j)
  have hR := physicalSourceRow_admissible D
  rw [physicalSpinsLaw_pair hrow hpath D hR G i j hij]
  let z₀ : Couplings D.N → Couplings D.N × Level × Level × (Fin D.N → ℝ) :=
    fun g => (g, 0, q, 0)
  let z₁ : Couplings D.N × (Fin D.N → ℝ) →
      Couplings D.N × Level × Level × (Fin D.N → ℝ) :=
    fun p => (p.1, q, 1, p.2)
  have hz₀ : Measurable z₀ := measurable_id.prodMk measurable_const
  have hz₁ : Measurable z₁ :=
    measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))
  have hE := Marked.measurable_edgeEndpoint R (fun i => (hR.2.2.2 i).2.2.choose_spec.continuous.measurable)
  let K₀ := fun g => edgeEndpoint R g 0 q 0
  have hK₀ : Measurable K₀ := hE.comp hz₀
  have restart := Marked.restartKernel_of_rowKernel hrow D.N R hR
  have hK₀prob (g) : IsProbabilityMeasure (K₀ g) :=
    (restart.2 g 0 q 0 q.property.1).1
  let F := fun z => physicalSourceForkArm D q z
  have hF : Measurable F := by
    have hg : Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) =>
        rowGibbs R z.1 z.2) := (hrow D.N R hR).2.1
    have hE₁ : Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) =>
        edgeEndpoint R z.1 q 1 z.2) := hE.comp hz₁
    change Measurable (fun z : Couplings D.N × (Fin D.N → ℝ) =>
      (edgeEndpoint R z.1 q 1 z.2).bind (rowGibbs R z.1))
    let E : Kernel (Couplings D.N × (Fin D.N → ℝ)) (Fin D.N → ℝ) := ⟨_, hE₁⟩
    let Gibbs : Kernel (Couplings D.N × (Fin D.N → ℝ)) (Configuration D.N) := ⟨_, hg⟩
    have : IsMarkovKernel E := ⟨fun z => (restart.2 z.1 q 1 z.2 q.property.2).1⟩
    have : IsMarkovKernel Gibbs := ⟨fun z => (hrow D.N R hR).2.2.1 z.1 z.2⟩
    let G := (Kernel.id ×ₖ E).map (fun z =>
      (z.1.1, z.2) : (Couplings D.N × (Fin D.N → ℝ)) × (Fin D.N → ℝ) →
        Couplings D.N × (Fin D.N → ℝ))
    have hgmap : Measurable (fun z : (Couplings D.N × (Fin D.N → ℝ)) ×
        (Fin D.N → ℝ) => (z.1.1, z.2)) := measurable_fst.fst.prodMk measurable_snd
    have hG (z) : G z = (E z).map (Prod.mk z.1) := by
      have htag : (Kernel.id ×ₖ E) z = (E z).map (Prod.mk z) := by
        ext s hs
        rw [Kernel.id_prod_apply' _ _ hs, Measure.map_apply measurable_prodMk_left hs]
      rw [Kernel.map_apply _ hgmap, htag, Measure.map_map hgmap measurable_prodMk_left]
      rfl
    convert Kernel.measurable (Gibbs ∘ₖ G) using 1
    funext z
    rw [Kernel.comp_apply, hG]
    change (edgeEndpoint R z.1 q 1 z.2).bind (rowGibbs R z.1) =
      ((edgeEndpoint R z.1 q 1 z.2).map (Prod.mk z.1)).bind (fun w => rowGibbs R w.1 w.2)
    exact (bind_map_measurable _ measurable_prodMk_left hg).symm
  let FProd := fun z => (F z).prod (F z)
  have hFProd : Measurable FProd := by
    let KF : Kernel (Couplings D.N × (Fin D.N → ℝ)) (Configuration D.N) := ⟨F, hF⟩
    have : IsMarkovKernel KF := ⟨fun z => probability_rowTailSpins hrow R hR z.1 q z.2⟩
    convert Kernel.measurable (KF ×ₖ KF) using 1
    funext z
    exact (Kernel.prod_apply KF KF z).symm
  change (rowRoot R).bind (fun g => (K₀ g).bind (rowForkSpins R g q)) =
    ((rowRoot R).bind (fun g => (K₀ g).map (Prod.mk g))).bind FProd
  rw [Measure.bind_bind (measurable_tag hK₀ hK₀prob).aemeasurable hFProd.aemeasurable]
  congr 1
  funext g
  rw [bind_map_measurable _ measurable_prodMk_left hFProd]
  rfl

end SKUpper
