module
public import SKUpper.MarkedAdapters.NativeCanonicalCrossGraftV4
public import SKUpper.MarkedAdapters.NativeCanonicalPairPayoffV4
import all SKUpper.Marked.GenealogyHistoryAppend
import all SKUpper.MarkedAdapters.NativeCanonicalPairPayoffV4

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy MeasureTheory ProbabilityTheory QuantitativePaper

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace SKUpper.Marked

theorem structuralFreshPair_conditionalV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (H : HistoryTree k) (v w : Fin (H.vertices+1))
    (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    let B := StructuralGraft.separate H v w
    rowTestValue D R B.after.original (nativePairPayoffV4 D B P F) =
      freshPairConditionalPayoffV4 D R H (v,H.skeleton.level v) (w,H.skeleton.level w) P F := by
  let N := (D.N-1)+2
  let G := H.original
  let J := StructuralGraft.history H v
  let K := StructuralGraft.keep H v
  let j := K.vertex w
  let v₁ := H.nativeCursor v
  let v₂ := J.nativeCursor j
  let B := StructuralGraft.separate H v w
  let μ := rawLaw R G.level G.tree
  let κ₁ := nativeGraftTerminalV4 R G.level v₁
  let κ₂ := nativeGraftTerminalV4 R G.level (H.nativeCursor w)
  let _ : IsMarkovKernel κ₁ := nativeGraftTerminalV4_markov R hR G.level v₁
  let _ : IsMarkovKernel κ₂ := nativeGraftTerminalV4_markov R hR G.level (H.nativeCursor w)
  let _ : IsProbabilityMeasure μ := (normalizedRowLawsV3.1 N R hR).2.2.2.2.2.2.2
    G.depth G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  have hj : (j,J.skeleton.level j) = K.point (w,H.skeleton.level w) := (K.keep_vertex w).symm
  have hlevel : J.skeleton.level j = H.skeleton.level w :=
    (congrArg Prod.snd hj).trans (K.same_time _ (Or.inl rfl))
  have hκ₂ : nativeGraftTerminalV4 R G.level v₂ =
      κ₂.comap (Prod.fst ∘ readLinearGraftV4 v₁) (measurable_readLinearGraftV4 v₁).fst := by
    ext z : 1
    change rowTerminalFromV3 R (J.original.level v₂.depth)
      (rowVertexEntrance R J.original.level v₂ ((z.1,0),z.2)) =
      rowTerminalFromV3 R (G.level (H.nativeCursor w).depth)
        (rowVertexEntrance R G.level (H.nativeCursor w)
          (((readLinearGraftV4 v₁ z).1.1,0),(readLinearGraftV4 v₁ z).1.2))
    rw [J.nativeCursor_level j, H.nativeCursor_level w, hlevel, nativeCursor_entrance_eq_sourceAddressFieldV4 R J j z,
      nativeCursor_entrance_eq_sourceAddressFieldV4 R H w (readLinearGraftV4 v₁ z).1, hj,
      sourceAddressField_structuralAppendV4 R hR H v _ (Or.inl rfl) z]
    rfl
  let read := readDoubleLinearGraftV4 (m := N) v₁ v₂
  have hread : Measurable read := measurable_readDoubleLinearGraftV4 v₁ v₂
  have hLaw : (rawLaw R G.level (finiteCascadeVertexGraft v₂)).map read = μ ⊗ₘ (κ₁ ×ₖ κ₂) :=
    nativeDoubleSpinGraftV4_law R hR G.level G.schedule.2.1 G.schedule.1 G.schedule.2.2 v₁ v₂ κ₂ hκ₂
  let spin (z : RawSample N G.tree) := fun i : Fin k => spinAt (G.labels i) z.2
  let f (z : RawSample N G.tree × (SourceSpin D × SourceSpin D)) :=
    P (spin z.1) * (F z.2.1 * F z.2.2)
  have hspin : Measurable spin := Measurable.of_eval fun i =>
    (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have hf : Measurable f :=
    (((measurable_of_finite P).comp (hspin.comp measurable_fst)).mul
      (((measurable_of_finite F).comp measurable_snd.fst).mul
        ((measurable_of_finite F).comp measurable_snd.snd)))
  obtain ⟨C,hC⟩ := (Set.finite_range (fun z : (Fin k → SourceSpin D) × (SourceSpin D × SourceSpin D) =>
    ‖P z.1 * (F z.2.1 * F z.2.2)‖)).bddAbove
  have hi : Integrable f (μ ⊗ₘ (κ₁ ×ₖ κ₂)) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (.of_forall fun z => hC ⟨(spin z.1,z.2),rfl⟩)
  let G₁ := appendTerminal G v₁
  let G₂ := appendTerminal G₁ v₂
  have hb (z : RawSample N G₂.tree) (i : Fin k) :
      spinAt (B.after.original.labels (B.keep.spin i)) z.2 = spin (read z).1 i := by
    change spinAt (G₂.labels i.castSucc.castSucc) z.2 = _
    rw [(appendTerminal_read G₁ v₂ i.castSucc z.2).1]
    exact (appendTerminal_read G v₁ i (finiteCascadeGraftRecordExtract v₂ z.2).1).1
  have hfirst (z : RawSample N G₂.tree) :
      spinAt (B.after.original.labels B.first) z.2 = (read z).2.1 := by
    change spinAt (G₂.labels (Fin.last k).castSucc) z.2 = _
    rw [(appendTerminal_read G₁ v₂ (Fin.last k) z.2).1, appendTerminal_new]
    exact finiteCascadeVertexGraftNewLeaf_spin v₁ _
  have hsecond (z : RawSample N G₂.tree) :
      spinAt (B.after.original.labels B.second) z.2 = (read z).2.2 := by
    exact (appendTerminal_read G₁ v₂ (Fin.last k) z.2).2
  change rowTestValue D R B.after.original (nativePairPayoffV4 D B P F) = _
  have hTest : rowTestValue D R B.after.original (nativePairPayoffV4 D B P F) =
      ∫ z, f (read z) ∂rawLaw R G.level (finiteCascadeVertexGraft v₂) := by
    unfold rowTestValue nativePairPayoffV4
    apply integral_congr_ae
    filter_upwards [] with z
    change P (fun i => spinAt (B.after.original.labels (B.keep.spin i)) z.2) *
      (F (spinAt (B.after.original.labels B.first) z.2) *
        F (spinAt (B.after.original.labels B.second) z.2)) = _
    exact congrArg₂ (· * ·) (congrArg P (funext (hb z)))
      (congrArg₂ (· * ·) (congrArg F (hfirst z)) (congrArg F (hsecond z)))
  rw [hTest, ← integral_map hread.aemeasurable hf.aestronglyMeasurable, hLaw,
    Measure.integral_compProd hi, freshPairConditionalPayoffV4]
  apply integral_congr_ae
  filter_upwards [] with x
  change (∫ y, P (spin x) * (F y.1 * F y.2) ∂(κ₁ ×ₖ κ₂) x) = _
  rw [integral_const_mul, Kernel.prod_apply, integral_prod_mul]
  have hc (u : Fin (H.vertices+1)) :
      (∫ s, F s ∂nativeGraftTerminalV4 R G.level (H.nativeCursor u) x) =
        sourceConditionalMean R x.1 (H.skeleton.level u)
          (sourceAddressField R H (u,H.skeleton.level u) x) F := by
    rw [nativeGraftTerminalV4, Kernel.comap_apply, nativeGraftEntranceV4,
      nativeCursor_entrance_eq_sourceAddressFieldV4 R H u x, H.nativeCursor_level u,
      ← sourceConditionalMean_eq_terminalV4 R hR]
  exact congrArg (P (spin x) * ·) (congrArg₂ (· * ·) (hc v) (hc w))

theorem freshPair_conditional_atVerticesV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (H : HistoryTree k) (v w : Fin (H.vertices+1)) (A : AddressedAppend H)
    {a b : Fin (A.after.vertices+1)}
    (va : Located A (v,H.skeleton.level v) a) (wb : Located A (w,H.skeleton.level w) b)
    (first : FreshExit A a A.first) (second : FreshExit A b A.second) (distinct : DistinctExitFields A a b)
    (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    rowTestValue D R A.after.original (nativePairPayoffV4 D A P F) =
      freshPairConditionalPayoffV4 D R H (v,H.skeleton.level v) (w,H.skeleton.level w) P F := by
  obtain ⟨_,_,va',wb',first',second',distinct',_,_⟩ := StructuralGraft.separate_geometry H v w
  rw [nativeFreshPairPayoff_eq_of_contactsV4 D R hR _ _ (Or.inl rfl) (Or.inl rfl)
    A _ va wb first second distinct va' wb' first' second' distinct' P F]
  exact structuralFreshPair_conditionalV4 D R hR H v w P F

end SKUpper.Marked
