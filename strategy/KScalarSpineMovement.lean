module
public import KScalarForkGate
public import KScalarSpineFubini
public import KSpineRetainedLocality

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat SKSharp.Thermal
open scoped Classical Topology BigOperators

namespace SKSharp.Scalar
noncomputable section

variable {X : Type} {n : ℕ}

theorem scalarSpineLift_mulConst (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) (f : ℝ → ℝ) (k x : ℝ) :
    scalarSpineLift β μ keep a S (fun y => k*f y) x = k*scalarSpineLift β μ keep a S f x := by
  induction S generalizing a x with
  | hole => rfl
  | fork q L S R ih =>
    simp only [scalarSpineLift,ih]
    have h (y : ℝ) : maskedScalarForest β μ q keep L y*(k*scalarSpineLift β μ keep q S f y)*
        maskedScalarForest β μ q keep R y =
      k*(maskedScalarForest β μ q keep L y*scalarSpineLift β μ keep q S f y*maskedScalarForest β μ q keep R y) := by ring
    simp_rw [h,compactTransition_mulConst]

theorem scalarSpineLift_zero (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) (x : ℝ) :
    scalarSpineLift β μ keep a S (fun _ => 0) x = 0 :=
  norm_eq_zero.mp (le_antisymm (scalarSpineLift_bound β μ keep a S (fun _ => norm_zero.le) x) (norm_nonneg _))

theorem retainedIndexed_congr_root (w : CompactWeights) (lower q : ClockLevel)
    (hq1 : q < 1) (hq : w.free {q} = 0) (T : Fin n → CompactTree X)
    (x y : X) (hxy : x ≠ y) (hx : ∀ i, x ∉ (T i).labels) (hy : ∀ i, y ∉ (T i).labels)
    (hAfter : ∀ i, (T i).forksAfter q) (f g : CompactTree X → ℝ)
    (he : ∀ cs, f (.fork q cs) = g (.fork q cs)) :
    CompactTree.run w lower [x,y] (indexedFork q T) (retainedSplitTest q x y f) =
      CompactTree.run w lower [x,y] (indexedFork q T) (retainedSplitTest q x y g) := by
  rw [run_retained_indexed_grouped w lower q hq1 hq T x y hxy hx hy hAfter f,
    run_retained_indexed_grouped w lower q hq1 hq T x y hxy hx hy hAfter g]
  simp only [retainedIndexedGrouped,indexedFork,atFork,he]

set_option maxHeartbeats 1400000 in
private theorem scalarSpine_retained_transport (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (keep : X → Bool) (a lower q : ClockLevel) (S : Spine X) (hSo : scalarSpineOrdered a S)
    (hSq : S.excludesClock q) (hCut : S.cut a ≤ q) (hq1 : q < 1) (hq : (nativeScalarWeights μ s).free {q}=0)
    (T : Fin n → CompactTree X) (x y : X) (hxy : x ≠ y)
    (hx : ∀ i, x ∉ (T i).labels) (hy : ∀ i, y ∉ (T i).labels)
    (hYs : S.omitsOutside y) (hAfter : ∀ i, (T i).forksAfter q) (v : ℝ) :
    scalarSpineLift β μ keep a S (fun z => compactTransition β μ (S.cut a) q
      (fun u => CompactTree.run (nativeScalarWeights μ s) (S.cut lower) [x,y] (indexedFork q T)
        (retainedSplitTest q x y (fun U => maskedScalarTree β μ q keep U u))) z) v =
    CompactTree.run (nativeScalarWeights μ s) lower [x,y] (S.plug (indexedFork q T))
      (retainedSplitTest q x y (fun U => maskedScalarTree β μ a keep U v)) := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let R := indexedFork q T
  let S₁ : Spine X := .fork q .nil .hole .nil
  let F (u : ℝ) := retainedSplitTest q x y (fun U => maskedScalarTree β μ q keep U u)
  let G (z : ℝ) (U : CompactTree X) := scalarSpineLift β μ keep (S.cut a) S₁ (fun u => F u U) z
  have hF : TreeTestMeasurable F :=
    retainedSplitTest_treeMeasurable (maskedScalarTree_borel β μ q keep) q x y
  have hFb (u : ℝ) (U : CompactTree X) : ‖F u U‖ ≤ 1 := by
    unfold F retainedSplitTest
    split_ifs
    · exact (scalarTreeValue_control β μ (selectTreeMarks keep U) q).2 u
    · simp
  have hGw : ∀ z U, ‖G z U‖ ≤ 1 := fun z U =>
    scalarSpineLift_bound β μ keep (S.cut a) S₁ (fun u => hFb u U) z
  have h₁ (z : ℝ) :
      compactTransition β μ (S.cut a) q (fun u => R.run w (S.cut lower) [x,y] (F u)) z =
        R.run w (S.cut lower) [x,y] (G z) := by
    have h := scalarSpineLift_run β hβ μ keep (S.cut a) S₁ w (nativeScalarWeights_bounded μ s hs)
      zero_le_one (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s)
      (S.cut lower) [x,y] R F hF hFb z
    simpa only [G,S₁,scalarSpineLift,maskedScalarForest,selectForestMarks,scalarForestValue,one_mul,mul_one] using h
  have h₂ : scalarSpineLift β μ keep a S (fun z => R.run w (S.cut lower) [x,y] (G z)) v =
      R.run w (S.cut lower) [x,y] (fun U => scalarSpineLift β μ keep a S (fun z => G z U) v) :=
    scalarSpineLift_run β hβ μ keep a S w (nativeScalarWeights_bounded μ s hs) zero_le_one
      (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s) (S.cut lower)
      [x,y] R G (scalarSpineLift_treeTest β μ keep (S.cut a) S₁ F hF) hGw v
  let g (U : CompactTree X) := scalarSpineLift β μ keep a S (fun z =>
    compactTransition β μ (S.cut a) q (maskedScalarTree β μ q keep U) z) v
  have hg (U : CompactTree X) : scalarSpineLift β μ keep a S (fun z => G z U) v =
      retainedSplitTest q x y g U := by
    unfold G F retainedSplitTest
    split_ifs
    · simp only [S₁,scalarSpineLift,maskedScalarForest,selectForestMarks,scalarForestValue,one_mul,mul_one,g]
    · simp only [scalarSpineLift_zero]
  have hRoot (cs : CompactForest X) : g (.fork q cs) = maskedScalarTree β μ a keep (S.plug (.fork q cs)) v := by
    have he : (fun z => compactTransition β μ (S.cut a) q (maskedScalarTree β μ q keep (.fork q cs)) z) =
        maskedScalarTree β μ (S.cut a) keep (.fork q cs) :=
      funext (maskedTree_compactTransition β hβ μ (S.cut a) q hCut keep (.fork q cs) (fun p ds e => by cases e; exact le_rfl))
    unfold g
    rw [he,←scalarSpineLift_plug β μ keep a S hSo]
  have hxR : x ∉ R.labels := fun h => (mem_indexedForest_labels T x).mp h |>.elim (fun i hi => hx i hi)
  have hyR : y ∉ R.labels := fun h => (mem_indexedForest_labels T y).mp h |>.elim (fun i hi => hy i hi)
  change scalarSpineLift β μ keep a S (fun z => compactTransition β μ (S.cut a) q
      (fun u => R.run w (S.cut lower) [x,y] (F u)) z) v = _
  rw [funext h₁,h₂,funext hg,retainedIndexed_congr_root w (S.cut lower) q hq1 hq T x y hxy hx hy hAfter
    g (fun U => maskedScalarTree β μ a keep (S.plug U) v) hRoot,
    Spine.run_retained_inside w q hq1 hq lower S R x y hxy hSq hxR hyR hYs]

set_option maxHeartbeats 650000 in

theorem hasDerivAt_maskedSpineFork (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (keep : X → Bool)
    (a c lower : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S)
    {t : ℝ} (ht : t ∈ Ioo (S.cut a:ℝ) (c:ℝ)) (q : ClockLevel) (hq : (q:ℝ) = t)
    (hμq : (μ:Measure Paper.Overlap) {q} = 0) (hSq : S.excludesClock q)
    (T : Fin n → CompactTree X) (hT : ∀ i r cs, T i = .fork r cs → c ≤ r)
    (hAfter : ∀ i, (T i).forksAfter q) (hOrd : ∀ i, CompactTree.orderedForest q (.cons (T i) .nil))
    (x y : X) (hxy : x ≠ y) (hx : ∀ i, x ∉ (T i).labels) (hy : ∀ i, y ∉ (T i).labels)
    (hYs : S.omitsOutside y) (hkx : keep x = true) (hky : keep y = true) (v : ℝ) :
    HasDerivAt (fun u => maskedScalarTree β μ a keep (S.plug (indexedFork (kernelLevel u) T)) v)
      (β^2/2*CompactTree.run (nativeScalarWeights μ s) lower [x,y] (S.plug (indexedFork q T))
        (retainedSplitTest q x y (fun U => maskedScalarTree β μ a keep U v))) t := by
  let p := S.cut a
  let j (i : Fin n) := scalarTreePayoffJet β hβ μ c (selectTreeMarks keep (T i))
  let F (u : ℝ) := maskedScalarTree β μ p keep (indexedFork (kernelLevel u) T)
  let d (u : ℝ) := indexedPayoffVelocity β μ p (kernelLevel u) (kernelLevel u) c j
  have hb (u z : ℝ) : ‖F u z‖ ≤ 1 := (scalarTreeValue_control β μ _ p).2 z
  have hcF (u : ℝ) : Continuous (F u) := (scalarTreeValue_control β μ _ p).1
  obtain ⟨C,hC₀,hC⟩ := indexedPayoffDensity_bounded β hβ μ j
  have hDb (u z : ℝ) : ‖d u z‖ ≤ C :=
    compactTransition_bound β μ p (kernelLevel u) (hC (kernelLevel u) c) z
  have hcD (u : ℝ) : Continuous (d u) := by
    have harg : Continuous (fun z : ℝ => (kernelLevel u,z)) := continuous_const.prodMk continuous_id
    have he : Continuous (indexedPayoffDensity β μ (kernelLevel u) c j) := by
      simpa only [Function.comp_def] using (continuous_indexedPayoffDensity β hβ μ c j).comp harg
    exact continuous_compactTransition β μ p (kernelLevel u) he (hC _ _)
  have hd (u : ℝ) (hu : u ∈ Ioo (p:ℝ) (c:ℝ)) (z : ℝ) :
      HasDerivAt (fun t' => F t' z) (d u z) u :=
    hasDerivAt_maskedIndexedFork_analytic β hβ μ p c T hT keep z hu
  have H := hasDerivAt_scalarSpineLift β hβ μ keep a S F d hcF hcD hb hDb ht hd v
  have hPoint (z : ℝ) : d t z = β^2/2*compactTransition β μ p q
      (fun u => CompactTree.run (nativeScalarWeights μ s) (S.cut lower) [x,y] (indexedFork q T)
        (retainedSplitTest q x y (fun U => maskedScalarTree β μ q keep U u))) z :=
    (hd t ht z).unique (hasDerivAt_maskedIndexedFork β hβ μ s hs hμ p c (S.cut lower) ht q hq hμq
      T hT hAfter hOrd x y hxy hx hy keep hkx hky z)
  have hCut : p ≤ q := by change (p:ℝ) ≤ q; rw [hq]; exact ht.1.le
  have hq1 : q < 1 := by change (q:ℝ) < 1; rw [hq]; exact ht.2.trans_le c.property.2
  have hFree := nativeFree_noAtom_of_noAtom μ s hs hμ q hμq
  have hE (u : ℝ) : scalarSpineLift β μ keep a S (F u) v =
      maskedScalarTree β μ a keep (S.plug (indexedFork (kernelLevel u) T)) v :=
    (scalarSpineLift_plug β μ keep a S hS _ v).symm
  rwa [funext hE,funext hPoint,scalarSpineLift_mulConst,
    scalarSpine_retained_transport β hβ μ s hs keep a lower q S hS hSq hCut hq1 hFree
      T x y hxy hx hy hYs hAfter v] at H

end
end SKSharp.Scalar
