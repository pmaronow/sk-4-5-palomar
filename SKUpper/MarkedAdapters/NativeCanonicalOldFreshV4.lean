module
public import SKUpper.MarkedAdapters.NativeCanonicalGraftFieldsV4
public import SKUpper.MarkedAdapters.NativeCanonicalGraftKernelsV4
public import SKUpper.MarkedAdapters.RoundedRankLawV4
public import SKUpper.Marked.MarkedPromotionLaw
public import SKUpper.Marked.PromotionAppend
public import SKUpper.Marked.GenealogyRankMarks
import all SKUpper.MarkedAdapters.RoundedRankLawV4
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.Marked.GenealogyObservations
import all SKUpper.Marked.GenealogyHistoryAppend
import SKUpper.Joint.MarkedAddresses
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon FiniteTerminalGenealogy MeasureTheory ProbabilityTheory QuantitativePaper Set

set_option maxHeartbeats 1800000

namespace SKUpper.Marked

open SourceConstruction

open private oldExit_contacts oldTerminal terminalMeet rowTestValue_relabel
  rowTestValue_eq_of_meets relabelOriginal from SKUpper.MarkedAdapters.RoundedRankLawV4
open private vertexAddress nativeMeet_eq_vertexMeet vertexMeet_old_pair keep_terminal_address
  meet_to_terminal_of_path path_of_meet_to_terminal from SKUpper.MarkedAdapters.RoundedRankGeometryV4
open private nativeObservation measurable_nativeObservation from SKUpper.Marked.GenealogyObservations

def oldFreshPairPayoffV4 (D : Trial) {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    (P : SourceTest D k) (F : SourceSpin D → ℝ) : SourceTest D B.arity :=
  fun σ => P (σ ∘ B.keep.spin) * F (σ B.first) * F (σ B.second)

def oldFreshConditionalPayoffV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (H : HistoryTree k) (b : TreeAddress H.vertices) (i : Fin k) (P : SourceTest D k)
    (F : SourceSpin D → ℝ) : ℝ :=
  ∫ z, let σ := fun l => spinAt (H.original.labels l) z.2
       P σ * F (σ i) * sourceConditionalMean R z.1 b.2 (sourceAddressField R H b z) F
    ∂rawLaw R H.original.level H.original.tree

private theorem structuralOldFresh_conditionalV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (H : HistoryTree k) (v : Fin (H.vertices+1)) (i : Fin k)
    (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    let B := StructuralGraft.oldFresh H v i
    rowTestValue D R B.after.original (oldFreshPairPayoffV4 D B P F) =
      oldFreshConditionalPayoffV4 D R H (v,H.skeleton.level v) i P F := by
  let N := (D.N-1)+2
  let G := H.original
  let cursor := H.nativeCursor v
  let G' := appendTerminal G cursor
  let read (z : RawSample N G'.tree) :=
    ((z.1,(finiteCascadeGraftRecordExtract cursor z.2).1),(finiteCascadeGraftRecordExtract cursor z.2).2)
  have hread : Measurable read :=
    (measurable_fst.prodMk ((measurable_finiteCascadeGraftRecordExtract cursor).fst.comp measurable_snd)).prodMk
      ((measurable_finiteCascadeGraftRecordExtract cursor).snd.comp measurable_snd)
  let κ := nativeGraftTerminalV4 R G.level cursor
  let μ := rawLaw R G.level G.tree
  let spin (z : RawSample N G.tree) := fun l : Fin k => spinAt (G.labels l) z.2
  let f (z : RawSample N G.tree × SourceSpin D) := P (spin z.1) * F (spin z.1 i) * F z.2
  have hspin : Measurable spin := Measurable.of_eval fun l =>
    (measurable_observationLeafSpin _ (G.labels l)).comp measurable_snd
  have hf : Measurable f := by
    have hs : Measurable (fun z : RawSample N G.tree × SourceSpin D => spin z.1) :=
      hspin.comp measurable_fst
    have hi : Measurable (fun z : RawSample N G.tree × SourceSpin D => spin z.1 i) :=
      (measurable_pi_apply i).comp hs
    exact (((measurable_of_finite P).comp hs).mul ((measurable_of_finite F).comp hi)).mul
        ((measurable_of_finite F).comp measurable_snd)
  let _ : IsMarkovKernel κ := nativeGraftTerminalV4_markov R hR G.level cursor
  let _ : IsProbabilityMeasure μ :=
    (normalizedRowLawsV3.1 _ R hR).2.2.2.2.2.2.2 G.depth G.level G.tree
      G.schedule.2.1 G.schedule.1 G.schedule.2.2
  obtain ⟨c,hc⟩ := (Set.finite_range (fun z : (Fin k → SourceSpin D) × SourceSpin D =>
    ‖P z.1 * F (z.1 i) * F z.2‖)).bddAbove
  have hF : Integrable f (μ ⊗ₘ κ) :=
    (integrable_const c).mono' hf.aestronglyMeasurable (.of_forall fun z => hc ⟨(spin z.1,z.2),rfl⟩)
  have hlaw : (rawLaw R G.level G'.tree).map read = μ ⊗ₘ κ :=
    nativeLinearSpinGraftV4_law R hR G.level G.schedule.2.1 G.schedule.1 cursor
  let B := StructuralGraft.oldFresh H v i
  change rowTestValue D R B.after.original (oldFreshPairPayoffV4 D B P F) = _
  have hOld (z : RawSample N G'.tree) (j : Fin k) :
      spinAt (B.after.original.labels (B.keep.spin j)) z.2 = spin (read z).1 j :=
    (appendTerminal_read G cursor j z.2).1
  have hNew (z : RawSample N G'.tree) : spinAt (B.after.original.labels B.second) z.2 = (read z).2 :=
    (appendTerminal_read G cursor i z.2).2
  have hRowTest : rowTestValue D R B.after.original (oldFreshPairPayoffV4 D B P F) =
      ∫ z, f (read z) ∂rawLaw R G.level G'.tree := by
    unfold rowTestValue oldFreshPairPayoffV4
    apply integral_congr_ae
    filter_upwards [] with z
    change P (fun j => spinAt (B.after.original.labels (B.keep.spin j)) z.2) *
      F (spinAt (B.after.original.labels (B.keep.spin i)) z.2) *
      F (spinAt (B.after.original.labels B.second) z.2) = _
    exact congrArg₂ (· * ·)
      (congrArg₂ (· * ·) (congrArg P (funext (hOld z))) (congrArg F (hOld z i))) (congrArg F (hNew z))
  rw [hRowTest, ← integral_map hread.aemeasurable hf.aestronglyMeasurable, hlaw,
    Measure.integral_compProd hF, oldFreshConditionalPayoffV4]
  apply integral_congr_ae
  filter_upwards [] with z
  change (∫ a, P (spin z) * F (spin z i) * F a ∂κ z) = _
  rw [integral_const_mul]
  change _ * (∫ a, F a ∂nativeGraftTerminalV4 R G.level cursor z) = _
  rw [nativeGraftTerminalV4, Kernel.comap_apply, nativeGraftEntranceV4,
    nativeCursor_entrance_eq_sourceAddressFieldV4 R H v z, H.nativeCursor_level v,
    ← sourceConditionalMean_eq_terminalV4 R hR]

private def oldFreshNativeContact {k : ℕ} (H : HistoryTree k) (b : TreeAddress H.vertices) :
    Fin k ⊕ Unit → Fin k ⊕ Unit → Level
  | .inl i,.inl j => addressMeet H.skeleton (oldTerminal H i) (oldTerminal H j)
  | .inl i,.inr _ => addressMeet H.skeleton (oldTerminal H i) b
  | .inr _,.inl i => addressMeet H.skeleton b (oldTerminal H i)
  | .inr _,.inr _ => 1

private def oldFreshNativeLabel {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H) :
    Fin k ⊕ Unit → Fin B.arity :=
  Sum.elim B.keep.spin (fun _ => B.second)

private theorem oldFreshNativeLabel_bijective {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {i : Fin k} {v : Fin (B.after.vertices+1)} (old : B.first = B.keep.spin i)
    (fresh : FreshExit B v B.second) :
    Function.Bijective (oldFreshNativeLabel B) := by
  constructor
  · intro l j h
    rcases l with l | ⟨⟩ <;> rcases j with j | ⟨⟩
    · exact congrArg Sum.inl (B.keep.spin_injective h)
    · exact (fresh.1 l h).elim
    · exact (fresh.1 j h.symm).elim
    · rfl
  · intro l
    rcases B.exhaustive l with ⟨j,hj⟩ | h | h
    · exact ⟨.inl j,hj⟩
    · exact ⟨.inl i, old.symm.trans h.symm⟩
    · exact ⟨.inr (),h.symm⟩

private theorem oldFresh_nativeContacts {k : ℕ} {H : HistoryTree k} (B : AddressedAppend H)
    {b : TreeAddress H.vertices} {v : Fin (B.after.vertices+1)}
    (hb : legalAddress H.skeleton b) (loc : Located B b v) (fresh : FreshExit B v B.second)
    (i j : Fin k ⊕ Unit) :
    meetLevel B.after.original.level (B.after.original.labels (oldFreshNativeLabel B i))
      (B.after.original.labels (oldFreshNativeLabel B j)) = oldFreshNativeContact H b i j := by
  rw [nativeMeet_eq_vertexMeet]
  change terminalMeet B.after (oldFreshNativeLabel B i) (oldFreshNativeLabel B j) = _
  rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
  · exact vertexMeet_old_pair B i j
  · exact (oldExit_contacts B hb loc fresh i).1
  · exact (oldExit_contacts B hb loc fresh j).2
  · change addressMeet B.after.skeleton
      (vertexAddress B.after.skeleton (B.after.skeleton.terminal B.second))
      (vertexAddress B.after.skeleton (B.after.skeleton.terminal B.second)) = 1
    simp [vertexAddress, addressMeet, B.after.skeleton.ends]

private theorem oldFresh_test_eq_of_contactsV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) {H : HistoryTree k} (b : TreeAddress H.vertices)
    (hb : legalAddress H.skeleton b) (i : Fin k) (P : SourceTest D k) (F : SourceSpin D → ℝ)
    (A B : AddressedAppend H) {va : Fin (A.after.vertices+1)} {vb : Fin (B.after.vertices+1)}
    (ha : Located A b va) (hb' : Located B b vb) (oldA : A.first = A.keep.spin i)
    (oldB : B.first = B.keep.spin i) (freshA : FreshExit A va A.second) (freshB : FreshExit B vb B.second) :
    rowTestValue D R A.after.original (oldFreshPairPayoffV4 D A P F) =
      rowTestValue D R B.after.original (oldFreshPairPayoffV4 D B P F) := by
  let a := Equiv.ofBijective (oldFreshNativeLabel A) (oldFreshNativeLabel_bijective A oldA freshA)
  let b' := Equiv.ofBijective (oldFreshNativeLabel B) (oldFreshNativeLabel_bijective B oldB freshB)
  let e := a.symm.trans b'
  have he (j : Fin k ⊕ Unit) : e (oldFreshNativeLabel A j) = oldFreshNativeLabel B j := by
    change e (a j) = b' j
    simp [e]
  have hm (j l : Fin A.arity) : meetLevel A.after.original.level (A.after.original.labels j)
      (A.after.original.labels l) =
      meetLevel (relabelOriginal B.after.original e).level
        ((relabelOriginal B.after.original e).labels j) ((relabelOriginal B.after.original e).labels l) := by
    obtain ⟨j,rfl⟩ := a.surjective j
    obtain ⟨l,rfl⟩ := a.surjective l
    change meetLevel A.after.original.level (A.after.original.labels (oldFreshNativeLabel A j))
      (A.after.original.labels (oldFreshNativeLabel A l)) = meetLevel B.after.original.level
      (B.after.original.labels (e (oldFreshNativeLabel A j)))
      (B.after.original.labels (e (oldFreshNativeLabel A l)))
    rw [he, he, oldFresh_nativeContacts A hb ha freshA, oldFresh_nativeContacts B hb hb' freshB]
  rw [rowTestValue_eq_of_meets D hR _ _ hm, rowTestValue_relabel]
  congr 1
  funext σ
  have hs : (σ ∘ e) ∘ A.keep.spin = σ ∘ B.keep.spin :=
    funext fun j => congrArg σ (he (.inl j))
  have hf : e A.first = B.first := oldA ▸ oldB.symm ▸ he (.inl i)
  have hl : e A.second = B.second := he (.inr ())
  simp only [oldFreshPairPayoffV4, hs, Function.comp_apply, hf, hl]

theorem oldFresh_conditional_atVertexV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (H : HistoryTree k) (i : Fin k) (v : Fin (H.vertices+1))
    (B : AddressedAppend H) {z : Fin (B.after.vertices+1)}
    (loc : Located B (v,H.skeleton.level v) z) (old : B.first = B.keep.spin i)
    (fresh : FreshExit B z B.second) (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    rowTestValue D R B.after.original (oldFreshPairPayoffV4 D B P F) =
      oldFreshConditionalPayoffV4 D R H (v,H.skeleton.level v) i P F := by
  obtain ⟨_,loc',old',fresh',_,_⟩ := StructuralGraft.oldFresh_geometry H v i
  rw [oldFresh_test_eq_of_contactsV4 D R hR _ (Or.inl rfl) i P F B _ loc loc' old old' fresh fresh']
  exact structuralOldFresh_conditionalV4 D R hR H v i P F

private theorem promoted_conditionalPayoff_eqV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (H : HistoryTree k) (b : TreeAddress H.vertices)
    (hb : legalAddress H.skeleton b) (Q : Promotion H b) (hQ : MarkedSubdivisionOn Q)
    (i : Fin k) (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    oldFreshConditionalPayoffV4 D R Q.after (Q.inserted,Q.after.skeleton.level Q.inserted) i P F =
      oldFreshConditionalPayoffV4 D R H b i P F := by
  let N := (D.N-1)+2
  have htime : Q.after.skeleton.level Q.inserted = b.2 :=
    (congrArg Prod.snd Q.position).symm.trans (Q.keep.same_time b hb)
  obtain ⟨j,hAnc⟩ := (observedAddress_of_sameOriginalTerminal sameOriginalTerminal_of_contraction
    N k R hR H b hb).1
  have hNew : onAncestry Q.after.skeleton Q.inserted (Q.after.skeleton.terminal j) := by
    have hj : legalAddress H.skeleton (H.skeleton.terminal j,1) := Or.inl (H.skeleton.ends j).symm
    have hmeet := Q.keep.ancestry b (H.skeleton.terminal j,1) hb hj
    rw [keep_terminal_address Q.keep j, Q.spin j, meet_to_terminal_of_path H.skeleton _ _ hAnc,
      Q.position, ← htime] at hmeet
    exact path_of_meet_to_terminal Q.after.skeleton (Q.inserted,Q.after.skeleton.level Q.inserted)
      (Q.after.skeleton.terminal j) (Q.after.skeleton.ends j) (Or.inl rfl) hmeet
  let p : Fin 1 → Fin k := fun _ => j
  let q : Fin 1 → Level := fun _ => b.2
  have hId : Q.keep.spin = id := funext Q.spin
  have hObs := hQ rowPathCompositionV3 N 1 R hR p q
  rw [hId, Function.id_comp] at hObs
  have hread : (fun z : ObservedTreeSample N k 1 => (z.1,z.2.1 ∘ id,z.2.2)) = id := by
    funext z
    rfl
  rw [hread, Measure.map_id] at hObs
  let f (z : ObservedTreeSample N k 1) :=
    P z.2.1 * F (z.2.1 i) * sourceConditionalMean R z.1 b.2 (z.2.2 0) F
  let κ := rowTerminalFromV3 R b.2
  let _ : IsMarkovKernel κ := rowTerminalFromV3_markov R hR b.2
  have hM : Measurable (fun y : RowEntrance N => ∫ s, F s ∂κ y) :=
    ((measurable_of_finite F).stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hf : Measurable f := by
    have hpair : Measurable (fun z : ObservedTreeSample N k 1 => (z.1,z.2.2 0)) :=
      measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)
    unfold f
    simp_rw [sourceConditionalMean_eq_terminalV4 R hR]
    exact (((measurable_of_finite P).comp measurable_snd.fst).mul
      ((measurable_of_finite F).comp ((measurable_pi_apply i).comp measurable_snd.fst))).mul
        (hM.comp hpair)
  unfold oldFreshConditionalPayoffV4
  have hOldMap : (∫ z, f (nativeObservation R H.original p q z) ∂rawLaw R H.original.level H.original.tree) =
      ∫ z, f z ∂observedTreeLaw R H.original p q :=
    (integral_map (measurable_nativeObservation R H.original p q).aemeasurable hf.aestronglyMeasurable).symm
  have hNewMap : (∫ z, f (nativeObservation R Q.after.original p q z) ∂
      rawLaw R Q.after.original.level Q.after.original.tree) =
      ∫ z, f z ∂observedTreeLaw R Q.after.original p q :=
    (integral_map (measurable_nativeObservation R Q.after.original p q).aemeasurable hf.aestronglyMeasurable).symm
  calc
    _ = ∫ z, f (nativeObservation R Q.after.original p q z) ∂
        rawLaw R Q.after.original.level Q.after.original.tree := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [sourceAddressField_eq_descendingV4 R Q.after _ (Or.inl rfl) j hNew z, htime]
      rfl
    _ = ∫ z, f z ∂observedTreeLaw R Q.after.original p q := hNewMap
    _ = ∫ z, f z ∂observedTreeLaw R H.original p q := by rw [hObs]
    _ = ∫ z, f (nativeObservation R H.original p q z) ∂rawLaw R H.original.level H.original.tree :=
      hOldMap.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [sourceAddressField_eq_descendingV4 R H b hb j hAnc z]
      rfl

theorem oldFresh_conditionalV4 (D : Trial) {k : ℕ} (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) (H : HistoryTree k) (b : TreeAddress H.vertices)
    (hb : legalAddress H.skeleton b) (i : Fin k) (B : AddressedAppend H)
    {z : Fin (B.after.vertices+1)} (loc : Located B b z) (old : B.first = B.keep.spin i)
    (fresh : FreshExit B z B.second) (P : SourceTest D k) (F : SourceSpin D → ℝ) :
    rowTestValue D R B.after.original (oldFreshPairPayoffV4 D B P F) =
      oldFreshConditionalPayoffV4 D R H b i P F := by
  rcases hb with hVertex | hEdge
  · have e : b = (b.1,H.skeleton.level b.1) := Prod.ext rfl hVertex
    exact e.symm ▸ oldFresh_conditional_atVertexV4 D R hR H i b.1 B (e ▸ loc) old fresh P F
  let Q := Subdivision.nativePromotion H b hEdge.1 hEdge.2
  let C := StructuralGraft.oldFresh Q.after Q.inserted i
  obtain ⟨v,hv,hold,hfresh,_,_⟩ := StructuralGraft.oldFresh_geometry Q.after Q.inserted i
  let A := Q.append C
  have hloc : Located A b v := by
    change C.keep.point (Q.keep.point b) = _
    rw [Q.position]
    exact hv
  have hold' : A.first = A.keep.spin i := by
    change C.first = C.keep.spin (Q.keep.spin i)
    rw [Q.spin i]
    exact hold
  have hfresh' : FreshExit A v A.second := Q.freshExit C hfresh
  rw [oldFresh_test_eq_of_contactsV4 D R hR b (Or.inr hEdge) i P F B A loc hloc old hold' fresh hfresh']
  have hPay : oldFreshPairPayoffV4 D A P F = oldFreshPairPayoffV4 D C P F := by
    funext σ
    have hs : σ ∘ A.keep.spin = σ ∘ C.keep.spin := by
      funext l
      change σ (C.keep.spin (Q.keep.spin l)) = σ (C.keep.spin l)
      rw [Q.spin l]
    simp only [oldFreshPairPayoffV4, hs]
    rfl
  rw [hPay]
  exact (structuralOldFresh_conditionalV4 D R hR Q.after Q.inserted i P F).trans
    (promoted_conditionalPayoff_eqV4 D R hR H b (Or.inr hEdge) Q
      (Subdivision.nativePromotion_observations H b hEdge.1 hEdge.2) i P F)

end SKUpper.Marked
