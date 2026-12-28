module
public import SX.Short.Statements.TwigCore

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set
open SKUpper QuantitativePaper
open SKSharp SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.Spine SKSharp.Path
open scoped Classical

section Readout

variable {X S : Type} [Inhabited S]

private theorem readName_cons_fst (t : CompactShape X) (ts : CompactForestShape X)
    (z : ForestOutcome S (.cons t ts)) (x : X) (hx : x ∈ shapeLabels t)
    (hc : (forestShapeLabels (.cons t ts)).count x ≤ 1) :
    readName (.fork (.cons t ts)) z x = readName t z.1 x := by
  obtain ⟨s, hs⟩ := occurs_exists x t z.1 hx
  have hsum : (forestShapeLabels (.cons t ts)).count x
      = (shapeLabels t).count x + (forestShapeLabels ts).count x := by
    simp only [forestShapeLabels, Multiset.count_add]
  have hc1 : (shapeLabels t).count x ≤ 1 := by omega
  have hc' : (shapeLabels (.fork (.cons t ts))).count x ≤ 1 := hc
  have hfull : occurs x s (.fork (.cons t ts)) z := Or.inl hs
  rw [readName_of_occurs _ z x hc' hfull, readName_of_occurs t z.1 x hc1 hs]

private theorem readName_cons_snd (t : CompactShape X) (ts : CompactForestShape X)
    (z : ForestOutcome S (.cons t ts)) (x : X) (hx : x ∈ forestShapeLabels ts)
    (hc : (forestShapeLabels (.cons t ts)).count x ≤ 1) :
    readName (.fork (.cons t ts)) z x = readName (.fork ts) z.2 x := by
  obtain ⟨s, hs⟩ := occursForest_exists x ts z.2 hx
  have hsum : (forestShapeLabels (.cons t ts)).count x
      = (shapeLabels t).count x + (forestShapeLabels ts).count x := by
    simp only [forestShapeLabels, Multiset.count_add]
  have hc1 : (forestShapeLabels ts).count x ≤ 1 := by omega
  have hc' : (shapeLabels (.fork (.cons t ts))).count x ≤ 1 := hc
  have hc2 : (shapeLabels (.fork ts)).count x ≤ 1 := hc1
  have hfull : occurs x s (.fork (.cons t ts)) z := Or.inr hs
  rw [readName_of_occurs _ z x hc' hfull, readName_of_occurs (.fork ts) z.2 x hc2 hs]

end Readout

private theorem forestShapeLabels_eq {X : Type} (B : CompactForest X) :
    forestShapeLabels (forestShapeOf B).1 = CompactTree.forestLabels B := by
  rw [← labels_realizeForest _ (forestShapeOf B).2, realize_forestShapeOf]

private theorem shapeLabels_shapeOf {X : Type} (T : CompactTree X) :
    shapeLabels (shapeOf T).1 = T.labels := by
  rw [← labels_realize _ (shapeOf T).2, realize_shapeOf]

section Split

variable {A B Z W : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Z] [MeasurableSpace W]

private theorem split_fst (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : A → Z} (hf : Measurable f) :
    (μ.prod ν).map (fun p => f p.1) = μ.map f := by
  have h : (fun p : A × B => f p.1) = f ∘ Prod.fst := rfl
  rw [h, ← Measure.map_map hf measurable_fst, Measure.map_fst_prod]
  simp

private theorem split_snd (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {g : B → W} (hg : Measurable g) :
    (μ.prod ν).map (fun p => g p.2) = ν.map g := by
  have h : (fun p : A × B => g p.2) = g ∘ Prod.snd := rfl
  rw [h, ← Measure.map_map hg measurable_snd, Measure.map_snd_prod]
  simp

private theorem split_pair (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : A → Z} {g : B → W}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (fun p => (f p.1, g p.2)) = (μ.map f).prod (ν.map g) := by
  show (μ.prod ν).map (Prod.map f g) = _
  rw [Measure.map_prod_map μ ν hf hg]

private theorem split_pair_swap (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : A → Z} {g : B → W}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.prod ν).map (fun p => (g p.2, f p.1)) = (ν.map g).prod (μ.map f) := by
  have h : (fun p : A × B => (g p.2, f p.1)) = Prod.swap ∘ (fun p : A × B => (f p.1, g p.2)) := rfl
  have hm : Measurable (fun p : A × B => (f p.1, g p.2)) :=
    (hf.comp measurable_fst).prodMk (hg.comp measurable_snd)
  rw [h, ← Measure.map_map measurable_swap hm, split_pair μ ν hf hg, Measure.prod_swap]

private theorem two_map (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : A → Z} {g : B → W}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.prod (ν.prod (Measure.dirac (Unit.unit)))).map (fun p => (f p.1, g p.2.1))
      = (μ.map f).prod (ν.map g) := by
  have h1 := split_pair μ (ν.prod (Measure.dirac (Unit.unit))) (f := f)
    (g := fun q : B × Unit => g q.1) hf (hg.comp measurable_fst)
  have h2 := split_fst ν (Measure.dirac (Unit.unit)) (f := g) hg
  exact h1.trans (by rw [h2])

private theorem split_tail (κ : Measure A) (ρ : Measure B)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ] {G : B → W} (hG : Measurable G) :
    (κ.prod ((Measure.dirac (Unit.unit)).prod ρ)).map (fun p => G p.2.2) = ρ.map G := by
  have e1 := split_snd κ ((Measure.dirac (Unit.unit)).prod ρ)
    (g := fun q : Unit × B => G q.2) (hG.comp measurable_snd)
  have e2 := split_snd (Measure.dirac (Unit.unit)) ρ (g := G) hG
  exact e1.trans e2

private theorem split_head_tail (κ : Measure A) (ρ : Measure B)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ] {f : A → Z} {G : B → W}
    (hf : Measurable f) (hG : Measurable G) :
    (κ.prod ((Measure.dirac (Unit.unit)).prod ρ)).map (fun p => (f p.1, G p.2.2))
      = (κ.map f).prod (ρ.map G) := by
  have e1 := split_pair κ ((Measure.dirac (Unit.unit)).prod ρ) (f := f)
    (g := fun q : Unit × B => G q.2) hf (hG.comp measurable_snd)
  have e2 := split_snd (Measure.dirac (Unit.unit)) ρ (g := G) hG
  exact e1.trans (congrArg (fun m => (κ.map f).prod m) e2)

private theorem split_tail_head (κ : Measure A) (ρ : Measure B)
    [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ] {F : A → Z} {G : B → W}
    (hF : Measurable F) (hG : Measurable G) :
    (κ.prod ((Measure.dirac (Unit.unit)).prod ρ)).map (fun p => (G p.2.2, F p.1))
      = (ρ.map G).prod (κ.map F) := by
  have e1 := split_pair_swap κ ((Measure.dirac (Unit.unit)).prod ρ) (f := F)
    (g := fun q : Unit × B => G q.2) hF (hG.comp measurable_snd)
  have e2 := split_snd (Measure.dirac (Unit.unit)) ρ (g := G) hG
  exact e1.trans (congrArg (fun m => m.prod (κ.map F)) e2)

end Split

section Kernels

variable {X : Type}

private theorem nil_tp (D : Trial) (q : ClockLevel) (ω : Sample D) :
    trialPathForest D q (forestShapeOf (CompactForest.nil : CompactForest X)).1
      (forestShapeOf (CompactForest.nil : CompactForest X)).2 ω = Measure.dirac (Unit.unit) := rfl

private theorem side_fork_apply (D : Trial) (q : ClockLevel) (L : CompactForest X) (s : Spine X)
    (ω : Sample D) :
    Spine.trialSideKernel D (.fork q L s .nil) ω
      = (trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω).prod
          ((Measure.dirac (Unit.unit)).prod (Spine.trialSideKernel D s ω)) := by
  have := trialPathForest_markov D q (forestShapeOf L).1 (forestShapeOf L).2
  have := trialPathForest_markov D q (forestShapeOf (CompactForest.nil : CompactForest X)).1
    (forestShapeOf (CompactForest.nil : CompactForest X)).2
  have := Spine.trialSideKernel_markov D s
  have h2 : (trialPathForest D q (forestShapeOf (CompactForest.nil : CompactForest X)).1
      (forestShapeOf (CompactForest.nil : CompactForest X)).2 ×ₖ Spine.trialSideKernel D s) ω
      = (Measure.dirac (Unit.unit)).prod (Spine.trialSideKernel D s ω) := by
    rw [Kernel.prod_apply, nil_tp]
    rfl
  exact (Kernel.prod_apply _ _ ω).trans (congrArg _ h2)

private theorem tp_two (D : Trial) (a : Level) (A B : CompactTree X) (ω : Sample D) :
    trialPathForest D a (forestShapeOf (.cons A (.cons B .nil))).1
        (forestShapeOf (.cons A (.cons B .nil))).2 ω
      = (trialTreeKernel D a (shapeOf A).1 (shapeOf A).2 (SKSharp.Thermal.vectorTrialObservation D a ω.1)).prod
          ((trialTreeKernel D a (shapeOf B).1 (shapeOf B).2
            (SKSharp.Thermal.vectorTrialObservation D a ω.1)).prod (Measure.dirac (Unit.unit))) := by
  have := trialTreeKernel_markov D a (shapeOf A).1 (shapeOf A).2
  have := trialTreeKernel_markov D a (shapeOf B).1 (shapeOf B).2
  have h1 : trialPathForest D a (forestShapeOf (.cons A (.cons B .nil))).1
      (forestShapeOf (.cons A (.cons B .nil))).2 ω
      = (trialForestKernel D a (forestShapeOf (.cons A (.cons B .nil))).1
          (forestShapeOf (.cons A (.cons B .nil))).2) (SKSharp.Thermal.vectorTrialObservation D a ω.1) := rfl
  rw [h1]
  show (trialTreeKernel D a (shapeOf A).1 (shapeOf A).2 ×ₖ
    (trialTreeKernel D a (shapeOf B).1 (shapeOf B).2 ×ₖ Kernel.const _ (Measure.dirac (Unit.unit))))
      (SKSharp.Thermal.vectorTrialObservation D a ω.1) = _
  rw [Kernel.prod_apply, Kernel.prod_apply]
  rfl

private theorem forestLabels_two (A B : CompactTree X) :
    CompactTree.forestLabels (.cons A (.cons B .nil)) = A.labels + B.labels := by
  simp [CompactTree.forestLabels]

private theorem pair_block (D : Trial) (hρ : 0 < D.ρ) (a : Level) (A B : CompactTree X) (y z : X)
    (hO : forestClockOrdered a (forestShapeOf (.cons A (.cons B .nil))).1
      (forestShapeOf (.cons A (.cons B .nil))).2)
    (hnd : (A.labels + B.labels).Nodup) (hy : y ∈ A.labels) (hz : z ∈ B.labels) :
    ∀ᵐ ω ∂Path.law D,
      (trialPathForest D a (forestShapeOf (.cons A (.cons B .nil))).1
          (forestShapeOf (.cons A (.cons B .nil))).2 ω).map
        (fun l => (readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l y,
          readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l z))
        = (draw D a ω).prod (draw D a ω) := by
  have hndP : (forestShapeLabels (forestShapeOf (.cons A (.cons B .nil))).1).Nodup := by
    rw [forestShapeLabels_eq, forestLabels_two]; exact hnd
  have hmY : y ∈ forestShapeLabels (forestShapeOf (.cons A (.cons B .nil))).1 := by
    rw [forestShapeLabels_eq, forestLabels_two]; exact Multiset.mem_add.2 (Or.inl hy)
  have hmZ : z ∈ forestShapeLabels (forestShapeOf (.cons A (.cons B .nil))).1 := by
    rw [forestShapeLabels_eq, forestLabels_two]; exact Multiset.mem_add.2 (Or.inr hz)
  have hcY := Multiset.count_eq_one_of_mem hndP hmY
  have hcZ := Multiset.count_eq_one_of_mem hndP hmZ
  have hB : B.labels.Nodup := Multiset.nodup_of_le (Multiset.le_add_left _ _) hnd
  have hcBz : (shapeLabels (shapeOf B).1).count z = 1 := by
    rw [shapeLabels_shapeOf]; exact Multiset.count_eq_one_of_mem hB hz
  have hzB : z ∈ forestShapeLabels (.cons (shapeOf B).1 .nil) := by
    show z ∈ shapeLabels (shapeOf B).1 + 0
    rw [add_zero, shapeLabels_shapeOf]; exact hz
  have := trialTreeKernel_markov D a (shapeOf A).1 (shapeOf A).2
  have := trialTreeKernel_markov D a (shapeOf B).1 (shapeOf B).2
  have hMY := trialPathForest_readName_marginal D hρ a _ _ hO y hcY
  have hMZ := trialPathForest_readName_marginal D hρ a _ _ hO z hcZ
  have hrA : ∀ l : ForestOutcome (Configuration D.N)
      (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil)),
      readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l y
        = readName (shapeOf A).1 l.1 y := fun l =>
    readName_cons_fst (shapeOf A).1 (.cons (shapeOf B).1 .nil) l y
      (by rw [shapeLabels_shapeOf]; exact hy) hcY.le
  have hrB : ∀ l : ForestOutcome (Configuration D.N)
      (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil)),
      readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l z
        = readName (shapeOf B).1 l.2.1 z := fun l => by
    rw [readName_cons_snd (shapeOf A).1 (.cons (shapeOf B).1 .nil) l z hzB hcZ.le]
    exact readName_cons_fst (shapeOf B).1 .nil l.2 z (by rw [shapeLabels_shapeOf]; exact hz)
      (by rw [show forestShapeLabels (.cons (shapeOf B).1 .nil) = shapeLabels (shapeOf B).1 + 0 from rfl,
        add_zero]; exact hcBz.le)
  have hmA : Measurable (fun o : Outcome (Configuration D.N) (shapeOf A).1 =>
      readName (shapeOf A).1 o y) := by
    let _ := outcomeSingleton (S := Configuration D.N) (shapeOf A).1
    exact measurable_of_finite _
  have hmB : Measurable (fun o : Outcome (Configuration D.N) (shapeOf B).1 =>
      readName (shapeOf B).1 o z) := by
    let _ := outcomeSingleton (S := Configuration D.N) (shapeOf B).1
    exact measurable_of_finite _
  have hFpair : (fun l : ForestOutcome (Configuration D.N)
      (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil)) =>
      (readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l y,
        readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l z))
      = fun l => (readName (shapeOf A).1 l.1 y, readName (shapeOf B).1 l.2.1 z) :=
    funext fun l => Prod.ext (hrA l) (hrB l)
  have hFy : (fun l : ForestOutcome (Configuration D.N)
      (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil)) =>
      readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l y)
      = fun l => readName (shapeOf A).1 l.1 y := funext hrA
  have hFz : (fun l : ForestOutcome (Configuration D.N)
      (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil)) =>
      readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l z)
      = fun l => readName (shapeOf B).1 l.2.1 z := funext hrB
  filter_upwards [hMY, hMZ] with ω hyω hzω
  have hyω' : (trialPathForest D a (forestShapeOf (.cons A (.cons B .nil))).1
      (forestShapeOf (.cons A (.cons B .nil))).2 ω).map
      (fun l => readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l y)
        = draw D a ω := hyω
  have hzω' : (trialPathForest D a (forestShapeOf (.cons A (.cons B .nil))).1
      (forestShapeOf (.cons A (.cons B .nil))).2 ω).map
      (fun l => readName (.fork (.cons (shapeOf A).1 (.cons (shapeOf B).1 .nil))) l z)
        = draw D a ω := hzω
  rw [tp_two] at hyω' hzω' ⊢
  rw [hFy] at hyω'
  rw [hFz] at hzω'
  set μA := trialTreeKernel D a (shapeOf A).1 (shapeOf A).2
    (SKSharp.Thermal.vectorTrialObservation D a ω.1) with hμA
  set μB := trialTreeKernel D a (shapeOf B).1 (shapeOf B).2
    (SKSharp.Thermal.vectorTrialObservation D a ω.1) with hμB
  have hL := two_map μA μB hmA hmB
  have hA' : μA.map (fun o => readName (shapeOf A).1 o y) = draw D a ω := by
    rw [← split_fst μA (μB.prod (Measure.dirac (Unit.unit))) hmA]
    exact hyω'
  have hB' : μB.map (fun o => readName (shapeOf B).1 o z) = draw D a ω := by
    have e1 := split_snd μA (μB.prod (Measure.dirac (Unit.unit)))
      (g := fun q : Outcome (Configuration D.N) (shapeOf B).1 × Unit => readName (shapeOf B).1 q.1 z)
      (hmB.comp measurable_fst)
    have e2 := split_fst μB (Measure.dirac (Unit.unit)) (f := fun o => readName (shapeOf B).1 o z) hmB
    exact e2.symm.trans (e1.symm.trans hzω')
  rw [hFpair]
  exact hL.trans (by rw [hA', hB'])

end Kernels

section Chain

variable {ι X : Type}

private def chainS (τ : ι → Level) (T : ι → Bool → CompactTree X) (ks : List ι) : Spine X :=
  ks.foldr (fun i S => .fork (τ i) (.cons (T i false) (.cons (T i true) .nil)) S .nil) .hole

private theorem chainS_nil (τ : ι → Level) (T : ι → Bool → CompactTree X) :
    chainS τ T [] = .hole := rfl

private theorem chainS_cons (τ : ι → Level) (T : ι → Bool → CompactTree X) (k : ι) (ks : List ι) :
    chainS τ T (k :: ks) = .fork (τ k) (.cons (T k false) (.cons (T k true) .nil)) (chainS τ T ks) .nil := rfl

private theorem forestLabels_pair_mem {A B : CompactTree X} {x : X} (h : x ∈ A.labels ∨ x ∈ B.labels) :
    x ∈ CompactTree.forestLabels (.cons A (.cons B .nil)) := by
  rw [forestLabels_two]; exact Multiset.mem_add.2 h

private theorem labels_chain_cons (τ : ι → Level) (T : ι → Bool → CompactTree X) (k : ι) (ks : List ι) :
    (chainS τ T (k :: ks)).labels = (T k false).labels + (T k true).labels + (chainS τ T ks).labels := by
  rw [chainS_cons]
  simp only [Spine.labels, CompactTree.forestLabels, add_zero, add_assoc]

private theorem chain_mem (τ : ι → Level) (T : ι → Bool → CompactTree X) (ks : List ι) (i : ι) (d : Bool)
    (x : X) (hi : i ∈ ks) (hx : x ∈ (T i d).labels) : x ∈ (chainS τ T ks).labels := by
  induction ks with
  | nil => simp at hi
  | cons k ks ih =>
    rw [labels_chain_cons]
    rcases List.mem_cons.1 hi with rfl | hi'
    · cases d
      · exact Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inl hx)))
      · exact Multiset.mem_add.2 (Or.inl (Multiset.mem_add.2 (Or.inr hx)))
    · exact Multiset.mem_add.2 (Or.inr (ih hi'))

private theorem readSide_head {V : Type} [Inhabited V] (q : ClockLevel) (L : CompactForest X)
    (s : Spine X) (x : X) (hN : (Spine.fork q L s .nil).labels.Nodup)
    (hx : x ∈ CompactTree.forestLabels L) (v : ForestOutcome V (Spine.fork q L s .nil).sideShape) :
    readSide (Spine.fork q L s .nil) v x = readName (.fork (forestShapeOf L).1) v.1 x := by
  have hc : (forestShapeLabels (Spine.fork q L s .nil).sideShape).count x ≤ 1 := by
    rw [Spine.sideShape_labels]; exact Multiset.nodup_iff_count_le_one.1 hN x
  have hx' : x ∈ shapeLabels (CompactShape.fork (forestShapeOf L).1) := by
    show x ∈ forestShapeLabels (forestShapeOf L).1
    rw [forestShapeLabels_eq]; exact hx
  exact readName_cons_fst _ _ v x hx' hc

private theorem readSide_tail {V : Type} [Inhabited V] (q : ClockLevel) (L : CompactForest X)
    (s : Spine X) (x : X) (hN : (Spine.fork q L s .nil).labels.Nodup)
    (hx : x ∈ s.labels) (v : ForestOutcome V (Spine.fork q L s .nil).sideShape) :
    readSide (Spine.fork q L s .nil) v x = readSide s v.2.2 x := by
  have hc : (forestShapeLabels (Spine.fork q L s .nil).sideShape).count x ≤ 1 := by
    rw [Spine.sideShape_labels]; exact Multiset.nodup_iff_count_le_one.1 hN x
  have hs : x ∈ forestShapeLabels s.sideShape := by rw [Spine.sideShape_labels]; exact hx
  have hs2 : x ∈ forestShapeLabels (.cons (CompactShape.fork (forestShapeOf (CompactForest.nil : CompactForest X)).1)
      s.sideShape) := by
    show x ∈ shapeLabels (CompactShape.fork (forestShapeOf (CompactForest.nil : CompactForest X)).1)
      + forestShapeLabels s.sideShape
    exact Multiset.mem_add.2 (Or.inr hs)
  have hc3 : (forestShapeLabels (.cons (CompactShape.fork (forestShapeOf (CompactForest.nil : CompactForest X)).1)
      s.sideShape)).count x ≤ 1 := by
    have h : (forestShapeLabels (.cons (CompactShape.fork (forestShapeOf L).1)
        (.cons (CompactShape.fork (forestShapeOf (CompactForest.nil : CompactForest X)).1) s.sideShape))).count x
        ≤ 1 := hc
    simp only [forestShapeLabels, Multiset.count_add] at h ⊢
    omega
  exact (readName_cons_snd _ _ v x hs2 hc).trans (readName_cons_snd _ _ v.2 x hs hc3)

private theorem tail_marg (D : Trial) (q : ClockLevel) (L : CompactForest X) (s : Spine X) (x : X)
    (hN : (Spine.fork q L s .nil).labels.Nodup) (hx : x ∈ s.labels) (ω : Sample D) :
    (Spine.trialSideKernel D (Spine.fork q L s .nil) ω).map
        (fun v => readSide (Spine.fork q L s .nil) v x)
      = (Spine.trialSideKernel D s ω).map (fun w => readSide s w x) := by
  have := trialPathForest_markov D (q : Level) (forestShapeOf L).1 (forestShapeOf L).2
  have := Spine.trialSideKernel_markov D s
  have hm : Measurable (fun w : SideOutcome D.N s => readSide s w x) := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) s.sideShape
    exact measurable_of_finite _
  have hfun : (fun v : SideOutcome D.N (Spine.fork q L s .nil) => readSide (Spine.fork q L s .nil) v x)
      = fun v => readSide s v.2.2 x := funext fun v => readSide_tail q L s x hN hx v
  have hs := side_fork_apply D q L s ω
  rw [hfun, hs]
  have e1 := split_snd (trialPathForest D (q : Level) (forestShapeOf L).1 (forestShapeOf L).2 ω)
    ((Measure.dirac (Unit.unit)).prod (Spine.trialSideKernel D s ω))
    (g := fun q2 : Unit × SideOutcome D.N s => readSide s q2.2 x) (hm.comp measurable_snd)
  have e2 := split_snd (Measure.dirac (Unit.unit)) (Spine.trialSideKernel D s ω)
    (g := fun w => readSide s w x) hm
  exact e1.trans e2

private theorem marg_head (D : Trial) (hρ : 0 < D.ρ) (a : Level) (L : CompactForest X) (s : Spine X)
    (x : X) (hN : (Spine.fork (a : ClockLevel) L s .nil).labels.Nodup)
    (hx : x ∈ CompactTree.forestLabels L)
    (hO : forestClockOrdered (a : ClockLevel) (forestShapeOf L).1 (forestShapeOf L).2) :
    ∀ᵐ ω ∂Path.law D,
      (Spine.trialSideKernel D (Spine.fork (a : ClockLevel) L s .nil) ω).map
        (fun v => readSide (Spine.fork (a : ClockLevel) L s .nil) v x) = draw D a ω := by
  have hL : (CompactTree.forestLabels L).Nodup :=
    Multiset.nodup_of_le (by
      simp only [Spine.labels, CompactTree.forestLabels, add_zero]
      exact Multiset.le_add_right _ _) hN
  have hnd : (forestShapeLabels (forestShapeOf L).1).Nodup := by
    rw [forestShapeLabels_eq]; exact hL
  have hcount : (forestShapeLabels (forestShapeOf L).1).count x = 1 :=
    Multiset.count_eq_one_of_mem hnd (by rw [forestShapeLabels_eq]; exact hx)
  have hmeas := trialPathForest_readName_marginal D hρ a _ _ hO x hcount
  filter_upwards [hmeas] with ω hω
  have := trialPathForest_markov D a (forestShapeOf L).1 (forestShapeOf L).2
  have := Spine.trialSideKernel_markov D s
  have hmO : Measurable (fun o : ForestOutcome (Configuration D.N) (forestShapeOf L).1 =>
      readName (.fork (forestShapeOf L).1) o x) := by
    let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf L).1
    exact measurable_of_finite _
  have hfun : (fun v : SideOutcome D.N (Spine.fork (a : ClockLevel) L s .nil) =>
      readSide (Spine.fork (a : ClockLevel) L s .nil) v x)
      = fun v => readName (.fork (forestShapeOf L).1) v.1 x :=
    funext fun v => readSide_head (a : ClockLevel) L s x hN hx v
  have hs := side_fork_apply D (a : ClockLevel) L s ω
  rw [hfun, hs]
  have e := split_fst (trialPathForest D a (forestShapeOf L).1 (forestShapeOf L).2 ω)
    ((Measure.dirac (Unit.unit)).prod (Spine.trialSideKernel D s ω))
    (f := fun o => readName (.fork (forestShapeOf L).1) o x) hmO
  exact e.trans hω

private theorem marg_chain (D : Trial) (hρ : 0 < D.ρ) (τ : ι → Level) (T : ι → Bool → CompactTree X)
    (ks : List ι) (hN : (chainS τ T ks).labels.Nodup)
    (hO : ∀ i ∈ ks, forestClockOrdered (τ i) (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).1
      (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).2) :
    ∀ i ∈ ks, ∀ d : Bool, ∀ x ∈ (T i d).labels, ∀ᵐ ω ∂Path.law D,
      (Spine.trialSideKernel D (chainS τ T ks) ω).map (fun v => readSide (chainS τ T ks) v x)
        = draw D (τ i) ω := by
  induction ks with
  | nil => intro i hi; simp at hi
  | cons k ks ih =>
    intro i hi d x hx
    rcases List.mem_cons.1 hi with h | hi'
    · subst h
      have hx2 : x ∈ CompactTree.forestLabels (.cons (T i false) (.cons (T i true) .nil)) :=
        forestLabels_pair_mem (by cases d
                                  · exact Or.inl hx
                                  · exact Or.inr hx)
      exact marg_head D hρ (τ i) (.cons (T i false) (.cons (T i true) .nil)) (chainS τ T ks) x hN hx2
        (hO i (List.mem_cons_self))
    · have hN_tail : (chainS τ T ks).labels.Nodup := by
        have h := hN
        rw [labels_chain_cons] at h
        exact Multiset.nodup_of_le (Multiset.le_add_left _ _) h
      have hO_tail : ∀ j ∈ ks, forestClockOrdered (τ j) (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).1
          (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).2 :=
        fun j hj => hO j (List.mem_cons_of_mem _ hj)
      have hxS : x ∈ (chainS τ T ks).labels := chain_mem τ T ks i d x hi' hx
      have IH := ih hN_tail hO_tail i hi' d x hx
      filter_upwards [IH] with ω hω
      exact (tail_marg D (τ k) (.cons (T k false) (.cons (T k true) .nil)) (chainS τ T ks) x hN hxS ω).trans hω

private theorem measurable_readSide (D : Trial) (S : Spine X) (x : X) :
    Measurable (fun w : SideOutcome D.N S => readSide S w x) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  exact measurable_of_finite _

private theorem measurable_readName_forest (D : Trial) (P : CompactForestShape X) (x : X) :
    Measurable (fun o : ForestOutcome (Configuration D.N) P => readName (.fork P) o x) := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) P
  exact measurable_of_finite _

private theorem forest_marg (D : Trial) (hρ : 0 < D.ρ) (a : Level) (L : CompactForest X) (x : X)
    (hL : (CompactTree.forestLabels L).Nodup) (hx : x ∈ CompactTree.forestLabels L)
    (hO : forestClockOrdered (a : ClockLevel) (forestShapeOf L).1 (forestShapeOf L).2) :
    ∀ᵐ ω ∂Path.law D, (trialPathForest D a (forestShapeOf L).1 (forestShapeOf L).2 ω).map
      (fun o => readName (.fork (forestShapeOf L).1) o x) = draw D a ω := by
  have hnd : (forestShapeLabels (forestShapeOf L).1).Nodup := by
    rw [forestShapeLabels_eq]; exact hL
  have hcount : (forestShapeLabels (forestShapeOf L).1).count x = 1 :=
    Multiset.count_eq_one_of_mem hnd (by rw [forestShapeLabels_eq]; exact hx)
  exact trialPathForest_readName_marginal D hρ a _ _ hO x hcount

section Fork

variable {W : Type} [MeasurableSpace W]

private theorem fork_head (D : Trial) (q : ClockLevel) (L : CompactForest X) (s : Spine X) (ω : Sample D)
    (F : ForestOutcome (Configuration D.N) (forestShapeOf L).1 → W) (hF : Measurable F) :
    (Spine.trialSideKernel D (.fork q L s .nil) ω).map (fun v => F v.1)
      = (trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω).map F := by
  have := Spine.trialSideKernel_markov D s
  have := trialPathForest_markov D q (forestShapeOf L).1 (forestShapeOf L).2
  rw [side_fork_apply]
  exact split_fst (trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω)
    ((Measure.dirac (Unit.unit)).prod (Spine.trialSideKernel D s ω)) hF

private theorem fork_tail (D : Trial) (q : ClockLevel) (L : CompactForest X) (s : Spine X) (ω : Sample D)
    (G : SideOutcome D.N s → W) (hG : Measurable G) :
    (Spine.trialSideKernel D (.fork q L s .nil) ω).map (fun v => G v.2.2)
      = (Spine.trialSideKernel D s ω).map G := by
  have := Spine.trialSideKernel_markov D s
  have := trialPathForest_markov D q (forestShapeOf L).1 (forestShapeOf L).2
  rw [side_fork_apply]
  exact split_tail (trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω)
    (Spine.trialSideKernel D s ω) hG

private theorem fork_head_tail {W1 W2 : Type} [MeasurableSpace W1] [MeasurableSpace W2]
    (D : Trial) (q : ClockLevel) (L : CompactForest X) (s : Spine X) (ω : Sample D)
    {F : ForestOutcome (Configuration D.N) (forestShapeOf L).1 → W1} {G : SideOutcome D.N s → W2}
    (hF : Measurable F) (hG : Measurable G) :
    (Spine.trialSideKernel D (.fork q L s .nil) ω).map (fun v => (F v.1, G v.2.2))
      = ((trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω).map F).prod
          ((Spine.trialSideKernel D s ω).map G) := by
  have := Spine.trialSideKernel_markov D s
  have := trialPathForest_markov D q (forestShapeOf L).1 (forestShapeOf L).2
  rw [side_fork_apply]
  exact split_head_tail (trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω)
    (Spine.trialSideKernel D s ω) hF hG

private theorem fork_tail_head {W1 W2 : Type} [MeasurableSpace W1] [MeasurableSpace W2]
    (D : Trial) (q : ClockLevel) (L : CompactForest X) (s : Spine X) (ω : Sample D)
    {F : ForestOutcome (Configuration D.N) (forestShapeOf L).1 → W1} {G : SideOutcome D.N s → W2}
    (hF : Measurable F) (hG : Measurable G) :
    (Spine.trialSideKernel D (.fork q L s .nil) ω).map (fun v => (G v.2.2, F v.1))
      = ((Spine.trialSideKernel D s ω).map G).prod
          ((trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω).map F) := by
  have := Spine.trialSideKernel_markov D s
  have := trialPathForest_markov D q (forestShapeOf L).1 (forestShapeOf L).2
  rw [side_fork_apply]
  exact split_tail_head (trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω)
    (Spine.trialSideKernel D s ω) hF hG

end Fork

private theorem pair_head (D : Trial) (hρ : 0 < D.ρ) (a : Level) (A B : CompactTree X) (s : Spine X)
    (y z : X)
    (hN : (Spine.fork (a : ClockLevel) (.cons A (.cons B .nil)) s .nil).labels.Nodup)
    (hy : y ∈ A.labels) (hz : z ∈ B.labels)
    (hO : forestClockOrdered (a : ClockLevel) (forestShapeOf (.cons A (.cons B .nil))).1
      (forestShapeOf (.cons A (.cons B .nil))).2) :
    ∀ᵐ ω ∂Path.law D,
      (Spine.trialSideKernel D (Spine.fork (a : ClockLevel) (.cons A (.cons B .nil)) s .nil) ω).map
        (fun v => (readSide (Spine.fork (a : ClockLevel) (.cons A (.cons B .nil)) s .nil) v y,
          readSide (Spine.fork (a : ClockLevel) (.cons A (.cons B .nil)) s .nil) v z))
        = (draw D a ω).prod (draw D a ω) := by
  have hnd : ((A.labels) + (B.labels)).Nodup := by
    have h2 := hN
    simp only [Spine.labels, CompactTree.forestLabels, add_zero] at h2
    exact Multiset.nodup_of_le (Multiset.le_add_right _ _) h2
  filter_upwards [pair_block D hρ a A B y z hO hnd hy hz] with ω hω
  have hF := (measurable_readName_forest D (forestShapeOf (.cons A (.cons B .nil))).1 y).prodMk
    (measurable_readName_forest D (forestShapeOf (.cons A (.cons B .nil))).1 z)
  have hfun : (fun v : SideOutcome D.N (Spine.fork (a : ClockLevel) (.cons A (.cons B .nil)) s .nil) =>
      (readSide (Spine.fork (a : ClockLevel) (.cons A (.cons B .nil)) s .nil) v y,
        readSide (Spine.fork (a : ClockLevel) (.cons A (.cons B .nil)) s .nil) v z))
      = fun v => (fun o : ForestOutcome (Configuration D.N) (forestShapeOf (.cons A (.cons B .nil))).1 =>
        (readName (.fork (forestShapeOf (.cons A (.cons B .nil))).1) o y,
          readName (.fork (forestShapeOf (.cons A (.cons B .nil))).1) o z)) v.1 :=
    funext fun v => Prod.ext
      (readSide_head _ _ _ y hN (forestLabels_pair_mem (Or.inl hy)) v)
      (readSide_head _ _ _ z hN (forestLabels_pair_mem (Or.inr hz)) v)
  rw [hfun, fork_head D (a : ClockLevel) (.cons A (.cons B .nil)) s ω _ hF]
  exact hω

private theorem pair_chain (D : Trial) (hρ : 0 < D.ρ) (τ : ι → Level) (T : ι → Bool → CompactTree X)
    (ks : List ι) (hN : (chainS τ T ks).labels.Nodup)
    (hO : ∀ i ∈ ks, forestClockOrdered (τ i) (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).1
      (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).2) :
    ∀ i ∈ ks, ∀ y ∈ (T i false).labels, ∀ z ∈ (T i true).labels, ∀ᵐ ω ∂Path.law D,
      (Spine.trialSideKernel D (chainS τ T ks) ω).map
        (fun v => (readSide (chainS τ T ks) v y, readSide (chainS τ T ks) v z))
        = (draw D (τ i) ω).prod (draw D (τ i) ω) := by
  induction ks with
  | nil => intro i hi; simp at hi
  | cons k ks ih =>
    intro i hi y hy z hz
    rcases List.mem_cons.1 hi with h | hi'
    · subst h
      exact pair_head D hρ (τ i) (T i false) (T i true) (chainS τ T ks) y z hN hy hz
        (hO i List.mem_cons_self)
    · have hN_tail : (chainS τ T ks).labels.Nodup := by
        have h := hN
        rw [labels_chain_cons] at h
        exact Multiset.nodup_of_le (Multiset.le_add_left _ _) h
      have hO_tail : ∀ j ∈ ks, forestClockOrdered (τ j) (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).1
          (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).2 :=
        fun j hj => hO j (List.mem_cons_of_mem _ hj)
      have hyS : y ∈ (chainS τ T ks).labels := chain_mem τ T ks i false y hi' hy
      have hzS : z ∈ (chainS τ T ks).labels := chain_mem τ T ks i true z hi' hz
      have IH := ih hN_tail hO_tail i hi' y hy z hz
      have hG : Measurable (fun w : SideOutcome D.N (chainS τ T ks) =>
          (readSide (chainS τ T ks) w y, readSide (chainS τ T ks) w z)) :=
        (measurable_readSide D _ y).prodMk (measurable_readSide D _ z)
      filter_upwards [IH] with ω hω
      have hfun : (fun v : SideOutcome D.N (chainS τ T (k :: ks)) =>
          (readSide (chainS τ T (k :: ks)) v y, readSide (chainS τ T (k :: ks)) v z))
          = fun v => (fun w : SideOutcome D.N (chainS τ T ks) =>
            (readSide (chainS τ T ks) w y, readSide (chainS τ T ks) w z)) v.2.2 :=
        funext fun v => Prod.ext (readSide_tail _ _ _ y hN hyS v) (readSide_tail _ _ _ z hN hzS v)
      rw [hfun]
      exact (fork_tail D (τ k) (.cons (T k false) (.cons (T k true) .nil)) (chainS τ T ks) ω _ hG).trans hω

private theorem trip_chain (D : Trial) (hρ : 0 < D.ρ) (τ : ι → Level) (T : ι → Bool → CompactTree X)
    (ks : List ι) (hN : (chainS τ T ks).labels.Nodup)
    (hO : ∀ i ∈ ks, forestClockOrdered (τ i) (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).1
      (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).2) :
    ∀ i ∈ ks, ∀ j ∈ ks, i ≠ j → ∀ d : Bool, ∀ x ∈ (T i d).labels,
      ∀ y ∈ (T j false).labels, ∀ z ∈ (T j true).labels, ∀ᵐ ω ∂Path.law D,
        (Spine.trialSideKernel D (chainS τ T ks) ω).map
          (fun v => (readSide (chainS τ T ks) v x, (readSide (chainS τ T ks) v y, readSide (chainS τ T ks) v z)))
          = (draw D (τ i) ω).prod ((draw D (τ j) ω).prod (draw D (τ j) ω)) := by
  induction ks with
  | nil => intro i hi; simp at hi
  | cons k ks ih =>
    intro i hi j hj hij d x hx y hy z hz
    have hN_tail : (chainS τ T ks).labels.Nodup := by
      have h := hN
      rw [labels_chain_cons] at h
      exact Multiset.nodup_of_le (Multiset.le_add_left _ _) h
    have hO_tail : ∀ m ∈ ks, forestClockOrdered (τ m) (forestShapeOf (.cons (T m false) (.cons (T m true) .nil))).1
        (forestShapeOf (.cons (T m false) (.cons (T m true) .nil))).2 :=
      fun m hm => hO m (List.mem_cons_of_mem _ hm)
    rcases List.mem_cons.1 hi with hi0 | hi'
    · subst hi0
      rcases List.mem_cons.1 hj with hj0 | hj'
      · exact absurd hj0.symm hij
      ·
        have hxF : x ∈ CompactTree.forestLabels (.cons (T i false) (.cons (T i true) .nil)) :=
          forestLabels_pair_mem (by
            cases d
            · exact Or.inl hx
            · exact Or.inr hx)
        have hyS : y ∈ (chainS τ T ks).labels := chain_mem τ T ks j false y hj' hy
        have hzS : z ∈ (chainS τ T ks).labels := chain_mem τ T ks j true z hj' hz
        have hLnd : (CompactTree.forestLabels (.cons (T i false) (.cons (T i true) .nil))).Nodup := by
          have h2 := hN
          rw [labels_chain_cons] at h2
          rw [forestLabels_two]
          exact Multiset.nodup_of_le (Multiset.le_add_right _ _) h2
        have hF : Measurable (fun o : ForestOutcome (Configuration D.N) (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).1 =>
            readName (.fork (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).1) o x) :=
          measurable_readName_forest D _ x
        have hG : Measurable (fun w : SideOutcome D.N (chainS τ T ks) =>
            (readSide (chainS τ T ks) w y, readSide (chainS τ T ks) w z)) :=
          (measurable_readSide D _ y).prodMk (measurable_readSide D _ z)
        have IHm := forest_marg D hρ (τ i) (.cons (T i false) (.cons (T i true) .nil)) x hLnd hxF
          (hO i List.mem_cons_self)
        have IHp := pair_chain D hρ τ T ks hN_tail hO_tail j hj' y hy z hz
        filter_upwards [IHm, IHp] with ω hm hp
        have hfun : (fun v : SideOutcome D.N (chainS τ T (i :: ks)) =>
            (readSide (chainS τ T (i :: ks)) v x,
              (readSide (chainS τ T (i :: ks)) v y, readSide (chainS τ T (i :: ks)) v z)))
            = fun v => ((fun o : ForestOutcome (Configuration D.N)
                  (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).1 =>
                  readName (.fork (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).1) o x) v.1,
                (fun w : SideOutcome D.N (chainS τ T ks) =>
                  (readSide (chainS τ T ks) w y, readSide (chainS τ T ks) w z)) v.2.2) := by
          funext v
          exact Prod.ext (readSide_head _ _ _ x hN hxF v)
            (Prod.ext (readSide_tail _ _ _ y hN hyS v) (readSide_tail _ _ _ z hN hzS v))
        have key := fork_head_tail D (τ i) (.cons (T i false) (.cons (T i true) .nil)) (chainS τ T ks) ω hF hG
        rw [hfun]
        exact key.trans (by rw [hm, hp])
    · rcases List.mem_cons.1 hj with hj0 | hj'
      ·
        subst hj0
        have hxS : x ∈ (chainS τ T ks).labels := chain_mem τ T ks i d x hi' hx
        have hnd : ((T j false).labels + (T j true).labels).Nodup := by
          have h2 := hN
          rw [labels_chain_cons] at h2
          exact Multiset.nodup_of_le (Multiset.le_add_right _ _) h2
        have hLnd : (CompactTree.forestLabels (.cons (T j false) (.cons (T j true) .nil))).Nodup := by
          rw [forestLabels_two]; exact hnd
        have hF : Measurable (fun o : ForestOutcome (Configuration D.N)
            (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).1 =>
            (readName (.fork (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).1) o y,
              readName (.fork (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).1) o z)) :=
          (measurable_readName_forest D _ y).prodMk (measurable_readName_forest D _ z)
        have hG : Measurable (fun w : SideOutcome D.N (chainS τ T ks) => readSide (chainS τ T ks) w x) :=
          measurable_readSide D _ x
        have IHm := marg_chain D hρ τ T ks hN_tail hO_tail i hi' d x hx
        have IHp := pair_block D hρ (τ j) (T j false) (T j true) y z (hO j List.mem_cons_self) hnd hy hz
        filter_upwards [IHm, IHp] with ω hm hp
        have hfun : (fun v : SideOutcome D.N (chainS τ T (j :: ks)) =>
            (readSide (chainS τ T (j :: ks)) v x,
              (readSide (chainS τ T (j :: ks)) v y, readSide (chainS τ T (j :: ks)) v z)))
            = fun v => ((fun w : SideOutcome D.N (chainS τ T ks) => readSide (chainS τ T ks) w x) v.2.2,
                (fun o : ForestOutcome (Configuration D.N)
                  (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).1 =>
                  (readName (.fork (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).1) o y,
                    readName (.fork (forestShapeOf (.cons (T j false) (.cons (T j true) .nil))).1) o z)) v.1) := by
          funext v
          exact Prod.ext (readSide_tail _ _ _ x hN hxS v)
            (Prod.ext (readSide_head _ _ _ y hN (forestLabels_pair_mem (Or.inl hy)) v)
              (readSide_head _ _ _ z hN (forestLabels_pair_mem (Or.inr hz)) v))
        have key := fork_tail_head D (τ j) (.cons (T j false) (.cons (T j true) .nil)) (chainS τ T ks) ω hF hG
        rw [hfun]
        exact key.trans (by rw [hm]; exact congrArg _ hp)
      ·
        have hxS : x ∈ (chainS τ T ks).labels := chain_mem τ T ks i d x hi' hx
        have hyS : y ∈ (chainS τ T ks).labels := chain_mem τ T ks j false y hj' hy
        have hzS : z ∈ (chainS τ T ks).labels := chain_mem τ T ks j true z hj' hz
        have IH := ih hN_tail hO_tail i hi' j hj' hij d x hx y hy z hz
        have hG : Measurable (fun w : SideOutcome D.N (chainS τ T ks) =>
            (readSide (chainS τ T ks) w x, (readSide (chainS τ T ks) w y, readSide (chainS τ T ks) w z))) :=
          (measurable_readSide D _ x).prodMk ((measurable_readSide D _ y).prodMk (measurable_readSide D _ z))
        filter_upwards [IH] with ω hω
        have hfun : (fun v : SideOutcome D.N (chainS τ T (k :: ks)) =>
            (readSide (chainS τ T (k :: ks)) v x,
              (readSide (chainS τ T (k :: ks)) v y, readSide (chainS τ T (k :: ks)) v z)))
            = fun v => (fun w : SideOutcome D.N (chainS τ T ks) =>
                (readSide (chainS τ T ks) w x, (readSide (chainS τ T ks) w y, readSide (chainS τ T ks) w z))) v.2.2 := by
          funext v
          exact Prod.ext (readSide_tail _ _ _ x hN hxS v)
            (Prod.ext (readSide_tail _ _ _ y hN hyS v) (readSide_tail _ _ _ z hN hzS v))
        rw [hfun]
        exact (fork_tail D (τ k) (.cons (T k false) (.cons (T k true) .nil)) (chainS τ T ks) ω _ hG).trans hω

end Chain

section Ordering

variable {X : Type}

mutual
  private theorem clockOrdered_tree (a : ClockLevel) :
      (T : CompactTree X) → T.orderedForks → (∀ p cs, T = .fork p cs → a ≤ p) →
        CompactShape.clockOrdered a (shapeOf T).1 (shapeOf T).2
    | .leaf _, _, _ => trivial
    | .fork p cs, h, hp => ⟨hp p cs rfl, clockOrdered_forest p cs h⟩

  private theorem clockOrdered_forest (p : ClockLevel) :
      (cs : CompactForest X) → CompactTree.orderedForest p cs →
        CompactShape.forestClockOrdered p (forestShapeOf cs).1 (forestShapeOf cs).2
    | .nil, _ => trivial
    | .cons t ts, h =>
      ⟨clockOrdered_tree p t h.2.1 (fun q cs' hq => le_of_lt (h.1 q cs' hq)),
        clockOrdered_forest p ts h.2.2⟩
end

end Ordering

section Past

variable {ι X : Type}

private theorem past_chain (D : Trial) (hN2 : 2 ≤ D.N) (hρ : 0 < D.ρ) (t : Level)
    (τ : ι → Level) (T : ι → Bool → CompactTree X) (ks : List ι) (hle : ∀ i ∈ ks, τ i ≤ t)
    (v : SideOutcome D.N (chainS τ T ks)) :
    Measurable[past D t] (fun ω : Point D =>
      Spine.trialSideKernel D (chainS τ T ks) (show Sample D from ω) {v}) := by
  induction ks with
  | nil => exact measurable_const
  | cons k ks ih =>
    obtain ⟨a, u, c⟩ := v
    have hk : τ k ≤ t := hle k List.mem_cons_self
    have hrest : ∀ i ∈ ks, τ i ≤ t := fun i hi => hle i (List.mem_cons_of_mem _ hi)
    let B := (CompactForest.cons (T k false) (CompactForest.cons (T k true) CompactForest.nil))
    have hκ : Measurable[past D t] (fun ω : Point D =>
        trialPathForest D (τ k) (forestShapeOf B).1 (forestShapeOf B).2 (show Sample D from ω) {a}) := by
      let _ := forestOutcomeSingleton (S := Configuration D.N) (forestShapeOf B).1
      have hcoe : Measurable (fun s : VectorState D.N =>
          trialForestKernel D (τ k) (forestShapeOf B).1 (forestShapeOf B).2 s {a}) :=
        (trialForestKernel D (τ k) (forestShapeOf B).1 (forestShapeOf B).2).measurable_coe
          (measurableSet_singleton a)
      have h1 : Measurable[past D (τ k)] (fun ω : Point D =>
          SKSharp.Thermal.vectorTrialObservation D (τ k) (show Sample D from ω).1) :=
        state_known hN2 hρ (τ k)
      have h2 : Measurable[past D (τ k)] (fun ω : Point D =>
          trialForestKernel D (τ k) (forestShapeOf B).1 (forestShapeOf B).2
            (SKSharp.Thermal.vectorTrialObservation D (τ k) (show Sample D from ω).1) {a}) :=
        hcoe.comp h1
      exact h2.mono (pastMono D hk) le_rfl
    have hsing : ∀ ω' : Sample D,
        Spine.trialSideKernel D (chainS τ T (k :: ks)) ω' {(a, ((), c))}
          = trialPathForest D (τ k) (forestShapeOf B).1 (forestShapeOf B).2 ω' {a}
            * ((Measure.dirac (Unit.unit)) {()} * Spine.trialSideKernel D (chainS τ T ks) ω' {c}) := by
      intro ω'
      have := Spine.trialSideKernel_markov D (chainS τ T ks)
      have := trialPathForest_markov D (τ k) (forestShapeOf B).1 (forestShapeOf B).2
      have hs : Spine.trialSideKernel D (chainS τ T (k :: ks)) ω'
          = (trialPathForest D (τ k) (forestShapeOf B).1 (forestShapeOf B).2 ω').prod
            ((Measure.dirac (Unit.unit)).prod (Spine.trialSideKernel D (chainS τ T ks) ω')) :=
        side_fork_apply D (τ k : ClockLevel) B (chainS τ T ks) ω'
      have hQ : ((Measure.dirac (Unit.unit)).prod (Spine.trialSideKernel D (chainS τ T ks) ω'))
          {((), c)}
          = (Measure.dirac (Unit.unit)) {()} * Spine.trialSideKernel D (chainS τ T ks) ω' {c} := by
        rw [show ({((), c)} : Set (Unit × SideOutcome D.N (chainS τ T ks)))
            = ({()} : Set Unit) ×ˢ ({c} : Set (SideOutcome D.N (chainS τ T ks))) from
            Set.singleton_prod_singleton.symm, Measure.prod_prod]
      have hP : ((trialPathForest D (τ k) (forestShapeOf B).1 (forestShapeOf B).2 ω').prod
          ((Measure.dirac (Unit.unit)).prod (Spine.trialSideKernel D (chainS τ T ks) ω')))
          {(a, ((), c))}
          = trialPathForest D (τ k) (forestShapeOf B).1 (forestShapeOf B).2 ω' {a}
            * ((Measure.dirac (Unit.unit)).prod (Spine.trialSideKernel D (chainS τ T ks) ω'))
              {((), c)} := by
        rw [show ({(a, ((), c))} : Set (Outcome (Configuration D.N) (CompactShape.fork (forestShapeOf B).1) ×
            (Unit × SideOutcome D.N (chainS τ T ks))))
            = ({a} : Set _) ×ˢ ({((), c)} : Set (Unit × SideOutcome D.N (chainS τ T ks))) from
            Set.singleton_prod_singleton.symm, Measure.prod_prod]
      rw [hQ] at hP
      exact (congrArg (fun μ : Measure (SideOutcome D.N (chainS τ T (k :: ks))) => μ {(a, ((), c))}) hs).trans hP
    have hm : Measurable[past D t] (fun ω : Point D =>
        trialPathForest D (τ k) (forestShapeOf B).1 (forestShapeOf B).2 (show Sample D from ω) {a}
          * ((Measure.dirac (Unit.unit)) {()} * Spine.trialSideKernel D (chainS τ T ks) (show Sample D from ω) {c})) :=
      hκ.mul (measurable_const.mul (ih hrest c))
    convert hm using 1
    funext ω
    exact hsing (show Sample D from ω)

end Past

section Fiber

variable {α Z : Type} [MeasurableSpace α] [MeasurableSpace Z] [Fintype α]

private theorem map_real_singleton (μ : Measure α) [IsFiniteMeasure μ] [MeasurableSingletonClass α]
    [MeasurableSingletonClass Z] (f : α → Z) (hf : Measurable f) (y : Z) :
    (μ.map f).real {y} = ∑ v ∈ Finset.univ.filter (fun v => f v = y), μ.real {v} := by
  have hset : f ⁻¹' {y} = ↑(Finset.univ.filter (fun v => f v = y)) := by
    ext v; simp
  rw [measureReal_def, Measure.map_apply hf (measurableSet_singleton y), hset,
    ← sum_measure_singleton, ENNReal.toReal_sum (fun v _ => measure_ne_top μ _)]
  simp only [measureReal_def]

private theorem map_real_singleton_exists [MeasurableSingletonClass α] [MeasurableSingletonClass Z]
    (f : α → Z) (hf : Measurable f) (y : Z) :
    ∃ S : Finset α, ∀ μ : Measure α, IsFiniteMeasure μ →
      (μ.map f).real {y} = ∑ v ∈ S, μ.real {v} :=
  ⟨Finset.univ.filter (fun v => f v = y), fun μ hμ => by
    have := hμ
    exact map_real_singleton μ f hf y⟩

end Fiber

section Nodup

variable {ι X : Type}

private theorem mem_chain_blocks (τ : ι → Level) (T : ι → Bool → CompactTree X) (ks : List ι) (z : X)
    (hz : z ∈ (chainS τ T ks).labels) : ∃ j ∈ ks, ∃ d : Bool, z ∈ (T j d).labels := by
  induction ks with
  | nil => simp [chainS_nil, Spine.labels] at hz
  | cons k ks ih =>
    rw [labels_chain_cons] at hz
    rcases Multiset.mem_add.1 hz with h | h
    · rcases Multiset.mem_add.1 h with h1 | h1
      · exact ⟨k, List.mem_cons_self, false, h1⟩
      · exact ⟨k, List.mem_cons_self, true, h1⟩
    · obtain ⟨j, hj, d, hd⟩ := ih h
      exact ⟨j, List.mem_cons_of_mem _ hj, d, hd⟩

private theorem chain_nodup (τ : ι → Level) (T : ι → Bool → CompactTree X) (ks : List ι) (hks : ks.Nodup)
    (hB : ∀ i ∈ ks, ((T i false).labels + (T i true).labels).Nodup)
    (hX : ∀ i ∈ ks, ∀ j ∈ ks, i ≠ j → ∀ d d' : Bool, ∀ z : X,
      z ∈ (T i d).labels → z ∈ (T j d').labels → False) :
    (chainS τ T ks).labels.Nodup := by
  induction ks with
  | nil => simp [chainS_nil, Spine.labels]
  | cons k ks ih =>
    have hk : k ∉ ks := (List.nodup_cons.1 hks).1
    have hks' : ks.Nodup := (List.nodup_cons.1 hks).2
    rw [labels_chain_cons, Multiset.nodup_add]
    refine ⟨hB k List.mem_cons_self,
      ih hks' (fun i hi => hB i (List.mem_cons_of_mem _ hi))
        (fun i hi j hj hij => hX i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) hij), ?_⟩
    rw [Multiset.disjoint_left]
    intro z hz hzC
    obtain ⟨j, hj, d', hd'⟩ := mem_chain_blocks τ T ks z hzC
    have hne : k ≠ j := fun heq => hk (by rw [heq]; exact hj)
    rcases Multiset.mem_add.1 hz with h | h
    · exact hX k List.mem_cons_self j (List.mem_cons_of_mem _ hj) hne false d' z h hd'
    · exact hX k List.mem_cons_self j (List.mem_cons_of_mem _ hj) hne true d' z h hd'

end Nodup

section Frame

private def frameT {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (i : Fin l) (d : Bool) : CompactTree (SKSharp.Twig.Label l) :=
  if i = e.slot ∧ d = e.side then U else CompactTree.twig (.inl (some i, d))

private theorem frameT_mem {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (i : Fin l) (d : Bool) (z : SKSharp.Twig.Label l) (hz : z ∈ (frameT e U i d).labels) :
    (¬(i = e.slot ∧ d = e.side) ∧ z = .inl (some i, d)) ∨ ((i = e.slot ∧ d = e.side) ∧ z ∈ U.labels) := by
  unfold frameT at hz
  split_ifs at hz with h
  · exact Or.inr ⟨h, hz⟩
  · left
    refine ⟨h, ?_⟩
    simpa [CompactTree.twig, CompactTree.labels] using hz

private theorem U_mem {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (hUl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (z : SKSharp.Twig.Label l) :
    z ∈ U.labels ↔ z = e.old ∨ z = e.x ∨ z = e.y := by
  rw [hUl]
  simp [Multiset.mem_cons]

private theorem U_nodup {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (hUl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) : U.labels.Nodup := by
  rw [hUl]
  refine Multiset.nodup_cons.2 ⟨?_, Multiset.nodup_cons.2 ⟨?_, Multiset.nodup_cons.2 ⟨?_, Multiset.nodup_zero⟩⟩⟩
  · simp [SKSharp.Twig.Arm.old, SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y, SKSharp.Heat.MarkedNames.mark]
  · simp [SKSharp.Twig.Arm.x, SKSharp.Twig.Arm.y, SKSharp.Heat.MarkedNames.mark, e.distinct]
  · simp

private theorem frameT_nodup {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (hUl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (i : Fin l) (d : Bool) :
    (frameT e U i d).labels.Nodup := by
  unfold frameT
  split_ifs
  · exact U_nodup e U hUl
  · simp [CompactTree.twig, CompactTree.labels]

private theorem frame_same {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (hUl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (i : Fin l) (d d' : Bool) (z : SKSharp.Twig.Label l)
    (h1 : z ∈ (frameT e U i d).labels) (h2 : z ∈ (frameT e U i d').labels) : d = d' := by
  rcases frameT_mem e U i d z h1 with ⟨_, hz1⟩ | ⟨⟨hi1, hd1⟩, hz1⟩ <;>
    rcases frameT_mem e U i d' z h2 with ⟨_, hz2⟩ | ⟨⟨hi2, hd2⟩, hz2⟩
  · rw [hz1] at hz2
    simpa using hz2
  · rw [U_mem e U hUl] at hz2
    rw [hz1] at hz2
    rcases hz2 with h | h | h
    · simp [SKSharp.Twig.Arm.old] at h
      rw [hd2]
      exact h.2
    · simp [SKSharp.Twig.Arm.x, SKSharp.Heat.MarkedNames.mark] at h
    · simp [SKSharp.Twig.Arm.y, SKSharp.Heat.MarkedNames.mark] at h
  · rw [U_mem e U hUl] at hz1
    rw [hz2] at hz1
    rcases hz1 with h | h | h
    · simp [SKSharp.Twig.Arm.old] at h
      rw [hd1, h.2]
    · simp [SKSharp.Twig.Arm.x, SKSharp.Heat.MarkedNames.mark] at h
    · simp [SKSharp.Twig.Arm.y, SKSharp.Heat.MarkedNames.mark] at h
  · rw [hd1, hd2]

private theorem frame_cross {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (hUl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (i j : Fin l) (hij : i ≠ j) (d d' : Bool)
    (z : SKSharp.Twig.Label l)
    (h1 : z ∈ (frameT e U i d).labels) (h2 : z ∈ (frameT e U j d').labels) : False := by
  rcases frameT_mem e U i d z h1 with ⟨_, hz1⟩ | ⟨⟨hi1, hd1⟩, hz1⟩ <;>
    rcases frameT_mem e U j d' z h2 with ⟨_, hz2⟩ | ⟨⟨hi2, hd2⟩, hz2⟩
  · rw [hz1] at hz2
    simp at hz2
    exact hij hz2.1
  · rw [U_mem e U hUl] at hz2
    rw [hz1] at hz2
    rcases hz2 with h | h | h
    · simp [SKSharp.Twig.Arm.old] at h
      exact hij (h.1.trans hi2.symm)
    · simp [SKSharp.Twig.Arm.x, SKSharp.Heat.MarkedNames.mark] at h
    · simp [SKSharp.Twig.Arm.y, SKSharp.Heat.MarkedNames.mark] at h
  · rw [U_mem e U hUl] at hz1
    rw [hz2] at hz1
    rcases hz1 with h | h | h
    · simp [SKSharp.Twig.Arm.old] at h
      exact hij (hi1.trans h.1.symm)
    · simp [SKSharp.Twig.Arm.x, SKSharp.Heat.MarkedNames.mark] at h
    · simp [SKSharp.Twig.Arm.y, SKSharp.Heat.MarkedNames.mark] at h
  · exact hij (hi1.trans hi2.symm)

private theorem frameT_pos {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (i : Fin l) (d : Bool) (h : i = e.slot ∧ d = e.side) : frameT e U i d = U := by
  simp [frameT, h]

private theorem frameT_neg {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (i : Fin l) (d : Bool) (h : ¬(i = e.slot ∧ d = e.side)) :
    frameT e U i d = CompactTree.twig (.inl (some i, d)) := by
  simp [frameT, h]

private theorem frameT_clock {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (τ : Fin l → Level) (hU : e.valid (τ e.slot) U) (i : Fin l) (d : Bool) :
    CompactShape.clockOrdered (τ i : ClockLevel) (shapeOf (frameT e U i d)).1 (shapeOf (frameT e U i d)).2 := by
  by_cases h : i = e.slot ∧ d = e.side
  · rw [frameT_pos e U i d h]
    obtain ⟨rfl, _⟩ := h
    exact clockOrdered_tree _ U hU.2.2.1 (fun p cs hp => (hU.1 p cs hp).le)
  · rw [frameT_neg e U i d h]
    trivial

private theorem mem_exterior {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (hUl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (j : Bool) :
    (if j then e.y else e.x) ∈ (frameT e U e.slot e.side).labels := by
  rw [frameT_pos e U e.slot e.side ⟨rfl, rfl⟩, U_mem e U hUl]
  cases j <;> simp

private theorem mem_pair_false {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (hUl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (i : Fin l) :
    (Sum.inl (some i, false) : SKSharp.Twig.Label l) ∈ (frameT e U i false).labels := by
  by_cases h : i = e.slot ∧ false = e.side
  · rw [frameT_pos e U i false h, U_mem e U hUl]
    left
    obtain ⟨rfl, hd⟩ := h
    simp only [SKSharp.Twig.Arm.old]
    rw [← hd]
  · rw [frameT_neg e U i false h]
    simp [CompactTree.twig, CompactTree.labels]

private theorem mem_pair_true {l : ℕ} (e : SKSharp.Twig.Arm l) (U : CompactTree (SKSharp.Twig.Label l))
    (hUl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (i : Fin l) :
    (Sum.inl (some i, true) : SKSharp.Twig.Label l) ∈ (frameT e U i true).labels := by
  by_cases h : i = e.slot ∧ true = e.side
  · rw [frameT_pos e U i true h, U_mem e U hUl]
    left
    obtain ⟨rfl, hd⟩ := h
    simp only [SKSharp.Twig.Arm.old]
    rw [← hd]
  · rw [frameT_neg e U i true h]
    simp [CompactTree.twig, CompactTree.labels]

end Frame

section Main

public theorem TwigSideLaw : SKSharp.Twig.SideLawStatement := by
  intro F b l e τ _hmono U hU
  have hUl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0 := hU.2.1
  have hρ : 0 < b.D.ρ := b.ht.1
  have hN2 : 2 ≤ b.D.N := by
    have h1 : b.D.N = b.row + 1 := b.hN
    have h2 := b.hr
    omega
  let T : Fin l → Bool → CompactTree (SKSharp.Twig.Label l) := frameT e U
  let ks : List (Fin l) := List.finRange l
  let Sp : Spine (SKSharp.Twig.Label l) := chainS τ T ks
  have hNd : Sp.labels.Nodup := chain_nodup τ T ks (List.nodup_finRange l)
    (fun i _ => Multiset.nodup_add.2 ⟨frameT_nodup e U hUl i false, frameT_nodup e U hUl i true,
      Multiset.disjoint_left.2 (fun {z} h1 h2 => by simpa using frame_same e U hUl i false true z h1 h2)⟩)
    (fun i _ j _ hij d d' z h1 h2 => frame_cross e U hUl i j hij d d' z h1 h2)
  have hO : ∀ i ∈ ks, forestClockOrdered (τ i : ClockLevel)
      (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).1
      (forestShapeOf (.cons (T i false) (.cons (T i true) .nil))).2 :=
    fun i _ => ⟨frameT_clock e U τ hU i false, frameT_clock e U τ hU i true, trivial⟩
  let Ro : SideOutcome b.D.N Sp → ((Fin l × Bool) → Configuration b.D.N) × (Bool → Configuration b.D.N) :=
    fun v => (fun i => readSide Sp v (Sum.inl (some i.1, i.2)), fun d => readSide Sp v (if d then e.y else e.x))
  have hRo : Measurable Ro := by
    let _ := forestOutcomeSingleton (S := Configuration b.D.N) Sp.sideShape
    exact measurable_of_finite _
  have hSM : IsMarkovKernel (Spine.trialSideKernel b.D Sp) := Spine.trialSideKernel_markov b.D Sp
  let K := (Kernel.comap (Spine.trialSideKernel b.D Sp)
    (fun ω : Point b.D => (show Sample b.D from ω)) (SKSharp.Path.measurable_sample b.D)).map Ro
  have hM : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hRo
  have hKω : ∀ ω : Point b.D,
      K ω = Measure.map Ro (Spine.trialSideKernel b.D Sp (show Sample b.D from ω)) :=
    fun ω => Kernel.map_apply _ hRo ω
  have hAe : ∀ (ω : Point b.D) {W : Type} [MeasurableSpace W] (g : SKSharp.Twig.Record b.D l → W),
      Measurable g → (K ω).map g = (Spine.trialSideKernel b.D Sp (show Sample b.D from ω)).map (g ∘ Ro) := by
    intro ω W _ g hg
    rw [hKω ω]
    exact Measure.map_map hg hRo
  refine ⟨K, ?_, ?_⟩
  · unfold SKSharp.Twig.Reads
    refine ae_of_all _ (fun ω => ?_)
    rw [hKω ω]
    rfl
  · unfold SKSharp.Twig.PastLaw
    refine ⟨hM, ?_, ?_⟩
    · intro t ht y
      let _ := forestOutcomeSingleton (S := Configuration b.D.N) Sp.sideShape
      obtain ⟨S, hS⟩ := map_real_singleton_exists Ro hRo y
      have hfun : (fun ω : Point b.D => (K ω).real {y}) = fun ω : Point b.D =>
          ∑ v ∈ S, (Spine.trialSideKernel b.D Sp (show Sample b.D from ω)).real {v} := by
        funext ω
        rw [hKω ω]
        exact hS _ inferInstance
      rw [hfun]
      exact Finset.measurable_sum _ (fun v _ =>
        (past_chain b.D hN2 hρ t τ T ks (fun i _ => ht i) v).ennreal_toReal)
    · have hA1 : ∀ᵐ ω ∂SKSharp.Path.law b.D, ∀ j : Bool,
          (K ω).map (fun y => y.2 j) = draw b.D (τ e.slot) ω := by
        rw [ae_all_iff]
        intro j
        filter_upwards [marg_chain b.D hρ τ T ks hNd hO e.slot (List.mem_finRange _) e.side
          (if j then e.y else e.x) (mem_exterior e U hUl j)] with ω hω
        rw [hAe ω (fun y => y.2 j) ((measurable_pi_apply j).comp measurable_snd)]
        exact hω
      have hA2 : ∀ᵐ ω ∂SKSharp.Path.law b.D, ∀ i : Fin l,
          (K ω).map (fun y => (y.1 (i, false), y.1 (i, true)))
            = (draw b.D (τ i) ω).prod (draw b.D (τ i) ω) := by
        rw [ae_all_iff]
        intro i
        filter_upwards [pair_chain b.D hρ τ T ks hNd hO i (List.mem_finRange i)
          (Sum.inl (some i, false)) (mem_pair_false e U hUl i)
          (Sum.inl (some i, true)) (mem_pair_true e U hUl i)] with ω hω
        rw [hAe ω (fun y => (y.1 (i, false), y.1 (i, true)))
          (((measurable_pi_apply (i, false)).comp measurable_fst).prodMk
            ((measurable_pi_apply (i, true)).comp measurable_fst))]
        exact hω
      have hA3 : ∀ᵐ ω ∂SKSharp.Path.law b.D, ∀ i : Fin l, i ≠ e.slot → ∀ j : Bool,
          (K ω).map (fun y => (y.2 j, y.1 (i, false), y.1 (i, true)))
            = (draw b.D (τ e.slot) ω).prod ((draw b.D (τ i) ω).prod (draw b.D (τ i) ω)) := by
        rw [ae_all_iff]
        intro i
        by_cases hi : i = e.slot
        · exact Filter.Eventually.of_forall (fun ω h => absurd hi h)
        · have hj : ∀ᵐ ω ∂SKSharp.Path.law b.D, ∀ j : Bool,
              (K ω).map (fun y => (y.2 j, y.1 (i, false), y.1 (i, true)))
                = (draw b.D (τ e.slot) ω).prod ((draw b.D (τ i) ω).prod (draw b.D (τ i) ω)) := by
            rw [ae_all_iff]
            intro j
            filter_upwards [trip_chain b.D hρ τ T ks hNd hO e.slot (List.mem_finRange _) i
              (List.mem_finRange _) (Ne.symm hi) e.side (if j then e.y else e.x)
              (mem_exterior e U hUl j) (Sum.inl (some i, false)) (mem_pair_false e U hUl i)
              (Sum.inl (some i, true)) (mem_pair_true e U hUl i)] with ω hω
            rw [hAe ω (fun y => (y.2 j, y.1 (i, false), y.1 (i, true)))
              (((measurable_pi_apply j).comp measurable_snd).prodMk
                ((((measurable_pi_apply (i, false)).comp measurable_fst).prodMk
                  ((measurable_pi_apply (i, true)).comp measurable_fst))))]
            exact hω
          filter_upwards [hj] with ω hω
          intro _ j
          exact hω j
      filter_upwards [hA1, hA2, hA3] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩

end Main

end SKSharp.Short.Proofs
