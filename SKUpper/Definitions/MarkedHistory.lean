module
public import SKUpper.Definitions.Grafts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical
namespace SKUpper
open FourPapersCommon QuantitativePaper

def fieldAlong {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) : (a : SpinAddress T) → (x : Fin m → ℝ) →
    (record : FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T) →
    (r : Level) → Fin m → ℝ :=
  match T with
  | .leaf => fun _ x _ _ => x
  | .fork S U => fun a x z r => Sum.elim
      (fun b => fieldAlong R q S b x z.1 r)
      (fun b => fieldAlong R q U b x z.2 r) a
  | @FiniteTerminalGenealogy.advance d U => fun b x z r =>
      if r ≤ q d then observedSegment R (q (d+1)) (q d) x z.1 r
      else fieldAlong R q U b (edgeField R (q (d+1)) x z.1 (q d)) z.2 r
termination_by structural T

abbrev ObservedTreeSample (m k l : ℕ) :=
  Couplings m × (Fin k → Configuration m) × (Fin l → Fin m → ℝ)

def observedTreeLaw {m k l : ℕ} (R : CascadeRow m) (G : OriginalTree k)
    (path : Fin l → Fin k) (mark : Fin l → Level) : Measure (ObservedTreeSample m k l) :=
  (rawLaw R G.level G.tree).map (fun z => (z.1,
    (fun i => spinAt (E := VectorBrownianSample m) (S := Configuration m) (G.labels i) z.2),
    (fun h => fieldAlong R G.level G.tree (G.labels (path h)) 0 z.2 (mark h))))

def OldObservationLawStatement : Prop :=
  ∀ (m k l : ℕ) (R : CascadeRow m), AdmissibleRow R →
  ∀ (H : HistoryTree k) (A : AddressedAppend H) (path : Fin l → Fin k) (mark : Fin l → Level),
    (observedTreeLaw R A.after.original (A.keep.spin ∘ path) mark).map
      (fun z : ObservedTreeSample m A.arity l => (z.1, z.2.1 ∘ A.keep.spin, z.2.2)) =
    observedTreeLaw R H.original path mark

def ObservedAddressStatement : Prop :=
  ∀ (m k : ℕ) (R : CascadeRow m), AdmissibleRow R → ∀ (H : HistoryTree k) (b : TreeAddress H.vertices),
    legalAddress H.skeleton b →
    (∃ i, onAncestry H.skeleton b.1 (H.skeleton.terminal i)) ∧
    ∀ i j, onAncestry H.skeleton b.1 (H.skeleton.terminal i) →
      onAncestry H.skeleton b.1 (H.skeleton.terminal j) →
      ∀ᵐ z ∂rawLaw R H.original.level H.original.tree,
      fieldAlong R H.original.level H.original.tree (H.original.labels i) 0 z.2 b.2 =
      fieldAlong R H.original.level H.original.tree (H.original.labels j) 0 z.2 b.2

structure RetainedMesh (fixed : Set Level) where
  round : ℕ → Level → Level
  measurable : ∀ n, Measurable (round n)
  monotone : ∀ n, Monotone (round n)
  finite : ∀ n, (Set.range (round n)).Finite
  zero : ∀ n, round n 0 = 0
  one : ∀ n, round n 1 = 1
  retain : ∀ n q, q ∈ fixed → round n q = q
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : Level, |(round n q : ℝ)-(q : ℝ)| ≤ ε

def RetainedMeshExistenceStatement : Prop :=
  ∀ fixed : Set Level, fixed.Finite →
    (∃ M : RetainedMesh fixed, ∀ n q, M.round n q ≤ q) ∧
    (∃ M : RetainedMesh fixed, ∀ n q, q ≤ M.round n q)

def RetainedMesh.row {m : ℕ} {fixed : Set Level} (M : RetainedMesh fixed)
    (R : CascadeRow m) (n : ℕ) : CascadeRow m :=
  { R with μ := R.μ.map (M.round n) }

def RetainedMesh.tree {k : ℕ} {fixed : Set Level} (M : RetainedMesh fixed)
    (G : OriginalTree k) (n : ℕ) : OriginalTree k :=
  { G with
    level := M.round n ∘ G.level
    schedule := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b h
        exact M.monotone n (G.schedule.1 h)
      · change M.round n (G.level 0) = 1
        rw [G.schedule.2.1]
        exact M.one n
      · change M.round n (G.level G.depth) = 0
        rw [G.schedule.2.2]
        exact M.zero n }

def RetainedGridConvergenceStatement : Prop :=
  ∀ (m k l : ℕ) (R : CascadeRow m), AdmissibleRow R →
  ∀ (G : OriginalTree k) (path : Fin l → Fin k) (mark : Fin l → Level)
    (fixed : Set Level) (M : RetainedMesh fixed) (F : ObservedTreeSample m k l → ℝ),
    Measurable F → (∀ g σ, Continuous (fun x => F (g,σ,x))) →
    (∃ C : ℝ, ∀ z, |F z| ≤ C) →
    Tendsto (fun n => ∫ z, F z ∂observedTreeLaw (M.row R n) (M.tree G n) path (M.round n ∘ mark))
      atTop (𝓝 (∫ z, F z ∂observedTreeLaw R G path mark))

def RestartGridConvergenceStatement : Prop :=
  ∀ (m l : ℕ) (R : CascadeRow m), AdmissibleRow R →
  ∀ (g : Couplings m) (a b : Level) (x : Fin m → ℝ) (xj : ℕ → Fin m → ℝ)
    (mark : Fin l → Level) (fixed : Set Level) (M : RetainedMesh fixed)
    (F : (Fin l → Fin m → ℝ) → ℝ),
    a ≤ b → Tendsto xj atTop (𝓝 x) → Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
    Tendsto (fun n => ∫ w, F (fun i => observedSegment (M.row R n) (M.round n a) (M.round n b)
      (xj n) w (M.round n (mark i))) ∂freshEdge (M.row R n) g (M.round n a) (M.round n b) (xj n))
      atTop (𝓝 (∫ w, F (fun i => observedSegment R a b x w (mark i)) ∂freshEdge R g a b x))

def RetainedGridRankFiberStatement : Prop :=
  ∀ (D : Trial) (fixed : Set Level) (M : RetainedMesh fixed) (z : Level),
    Tendsto (fun n => (freeRanks D.s).real
      {w | M.round n (freeQuantile D w) = M.round n z}) atTop (𝓝 ((freeMeasure D).real {z})) ∧
    Tendsto (fun n => D.s + (freeRanks D.s).real
      {w | M.round n (freeQuantile D w) ≤ M.round n z}) atTop (𝓝 (cdf D z))

def nativeChildren {k : ℕ} (G : OriginalTree k) (p : List FieldStep) : ℕ :=
  ([FieldStep.advance, .left, .right].filter
    (fun s => (fieldNodeDepth G.tree (p ++ [s])).isSome)).length +
  (Finset.univ.filter (fun i : Fin k => terminalNode G.tree (G.labels i) = p)).card

def FieldClusterDegreeStatement : Prop :=
  ∀ (k v : ℕ) (G : OriginalTree k) (T : MarkedSkeleton v k) (C : FieldContraction T G)
    (paths : List (List FieldStep)),
    paths.Nodup → (∀ p, p ∈ paths ↔ (fieldNodeDepth G.tree p).isSome = true) →
    ∀ i, let cluster := paths.filter (fun p => decide (C.point p = (i, T.level i)))
    (outgoingCount T i : ℤ) = 1 + (cluster.map (fun p => (nativeChildren G p : ℤ)-1)).sum

structure ExteriorCollapse {k l : ℕ} (p q : Level) (H : HistoryTree k) (J : HistoryTree l) where
  early : Fin (H.vertices+1)
  late : Fin (H.vertices+1)
  strict : q < p
  earlyLevel : H.skeleton.level early = q
  lateLevel : H.skeleton.level late = p
  lateParent : H.skeleton.parent late = early
  vertex : Fin (H.vertices+1) → Fin (J.vertices+1)
  fuse : vertex early = vertex late
  onto : Function.Surjective vertex
  identifies : ∀ i j, vertex i = vertex j → i = j ∨ (i = early ∧ j = late) ∨ (i = late ∧ j = early)
  keepLevel : ∀ i, J.skeleton.level (vertex i) = if i = late then q else H.skeleton.level i
  root : vertex 0 = 0
  parent : ∀ i, i ≠ late → J.skeleton.parent (vertex i) = vertex (H.skeleton.parent i)
  spin : Fin k ≃ Fin l
  terminals : ∀ i, J.skeleton.terminal (spin i) = vertex (H.skeleton.terminal i)
  marks : J.marks = H.marks.map (fun m => ⟨m.name, m.rank, vertex m.vertex⟩)
  nextMark : J.nextMark = H.nextMark

def ProtectedCollapseExistenceStatement : Prop :=
  Nonempty (Fin 4 ≃ SpinAddress protectedTree) ∧
  ∀ (labels : Fin 4 ≃ SpinAddress protectedTree) (p q : Level),
    0 < q → q < p → p < 1 →
    ∃ (hs : Antitone (protectedSchedule p q)) (ht : Antitone (protectedSchedule q q)),
      let strict : OriginalTree 4 := ⟨3, protectedTree, protectedSchedule p q, ⟨hs,rfl,rfl⟩,labels⟩
      let tied : OriginalTree 4 := ⟨3, protectedTree, protectedSchedule q q, ⟨ht,rfl,rfl⟩,labels⟩
      ∃ (H J : HistoryTree 4), H.original = strict ∧ J.original = tied ∧
        ∃ C : ExteriorCollapse p q H J,
          (∀ i, C.spin i = i) ∧ H.nextMark = 2 ∧
          H.contraction.point [.advance] = (C.early,q) ∧
          H.contraction.point [.advance,.left,.advance] = (C.late,p) ∧
          H.marks = [⟨0,none,C.early⟩,⟨1,none,C.late⟩]

def CollapseDegreeStatement : Prop :=
  ∀ (p q : Level) (k : ℕ) (H J : HistoryTree k) (C : ExteriorCollapse p q H J),
    outgoingCount J.skeleton (C.vertex C.early) + 1 =
      outgoingCount H.skeleton C.early + outgoingCount H.skeleton C.late ∧
    ∀ i, i ≠ C.early → i ≠ C.late →
      outgoingCount J.skeleton (C.vertex i) = outgoingCount H.skeleton i

def ExteriorCollapse.choice {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) : AddressChoice H.vertices → AddressChoice J.vertices
  | .inl i => .inl (C.vertex i)
  | .inr (i,w) => .inr (C.vertex i,w)

def OffStripChoice {k : ℕ} {p q : Level} {H : HistoryTree k} (D : Trial) :
    AddressChoice H.vertices → Prop
  | .inl _ => True
  | .inr (_,w) => freeQuantile D w ∉ Icc q p

def ExteriorCollapse.move {k l : ℕ} {p q : Level} {H : HistoryTree k} {J : HistoryTree l}
    (C : ExteriorCollapse p q H J) : WithinMove H.vertices k → WithinMove J.vertices l
  | .oldPair i j h => .oldPair (C.spin i) (C.spin j) (fun e => h (C.spin.injective e))
  | .oldFresh i b => .oldFresh (C.spin i) (C.choice b)
  | .separate b c => .separate (C.choice b) (C.choice c)
  | .same b => .same (C.choice b)
  | .branch b w => .branch (C.choice b) w

def OffStripMove {k : ℕ} {p q : Level} (D : Trial) (H : HistoryTree k) :
    WithinMove H.vertices k → Prop
  | .oldPair _ _ _ => True
  | .oldFresh _ b => legalChoice D H.skeleton b ∧ OffStripChoice (p := p) (q := q) (H := H) D b
  | .separate b c => legalChoice D H.skeleton b ∧ legalChoice D H.skeleton c ∧
    OffStripChoice (p := p) (q := q) (H := H) D b ∧ OffStripChoice (p := p) (q := q) (H := H) D c
  | .same b => legalChoice D H.skeleton b ∧ OffStripChoice (p := p) (q := q) (H := H) D b
  | .branch b w => legalChoice D H.skeleton b ∧ OffStripChoice (p := p) (q := q) (H := H) D b ∧
    w ∈ Ioo 0 (1-D.s) ∧ (choiceAddress D H.skeleton b).2 < freeQuantile D w ∧ freeQuantile D w ∉ Icc q p

def AppendCollapseStatement : Prop :=
  ∀ (D : Trial) (p q : Level) (k l : ℕ) (H : HistoryTree k) (J : HistoryTree l)
    (C : ExteriorCollapse p q H J) (A : AddressedSource D H) (B : AddressedSource D J),
    CanonicalAppendGeometry A → CanonicalAppendGeometry B →
    ∀ u : WithinMove H.vertices k, OffStripMove (p := p) (q := q) D H u →
    let U := u.apply A
    let V := (C.move u).apply B
    ∃ C' : ExteriorCollapse p q U.after V.after,
      C'.early = U.keep.vertex C.early ∧ C'.late = U.keep.vertex C.late ∧
      (∀ i, C'.vertex (U.keep.vertex i) = V.keep.vertex (C.vertex i)) ∧
      (∀ i, C'.spin (U.keep.spin i) = V.keep.spin (C.spin i)) ∧
      C'.spin U.first = V.first ∧ C'.spin U.second = V.second

def FusedStructuralWeightStatement : Prop :=
  ∀ (D : Trial) (p q : Level) (k : ℕ) (H J : HistoryTree k) (C : ExteriorCollapse p q H J),
    addressCoefficient D H.skeleton (.inl C.early) + addressCoefficient D H.skeleton (.inl C.late) -
      addressCoefficient D J.skeleton (.inl (C.vertex C.early)) =
    ((outgoingCount H.skeleton C.late : ℝ)-1) * (cdf D p-cdf D q)

end SKUpper
