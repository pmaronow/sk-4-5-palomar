module
public import ShortMixedComparisonExact
public import ShortMixedResidualPayoff

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Placement
noncomputable section

open CompactShape SKSharp.Scalar
variable {X Y : Type}

def renameObservations (f : X→Y) (B : Observations X) : Observations Y :=
  B.map fun z => (z.1,f z.2.1,f z.2.2)

theorem renameObservations_clocks (f : X→Y) (B : Observations X) :
    (renameObservations f B).map Prod.fst=B.map Prod.fst := by
  simp only [renameObservations,List.map_map]
  rfl

theorem combTree_rename (f : X→Y) (a b : X) (p : ClockLevel) (B : Observations X) :
    (combTree a b p B).rename f=combTree (f a) (f b) p (renameObservations f B) := by
  induction B with
  | nil => simp only [renameObservations,List.map_nil,comb_empty,scalarPairTree,CompactTree.rename,CompactForest.rename,
    CompactTree.rename_twig]
  | cons z B ih =>
    obtain ⟨q,c,d⟩ := z
    rw [show renameObservations f ((q,c,d)::B)=(q,f c,f d)::renameObservations f B from rfl]
    simp only [comb_cons,CompactTree.rename,CompactForest.rename,CompactTree.rename_twig,ih]

end
end SKSharp.Heat.Placement

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Cavity CompactRow SKSharp.Heat.Placement Thermal

set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

variable {O P : Type} {n : ℕ}

def projectedNames (e : O ↪ P) (R : Finset O) (i : ℕ) : Finset (Name P) :=
  (R.map (Function.Embedding.trans e ⟨mixedOldLabel,Sum.inl_injective⟩)) ∪ {mark i false,mark i true}

theorem active_append_marks (i j : ℕ) (hij : i≠j) (T : CompactTree (Name O)) [Fintype O]
    (hT : T.labels=(active ∅).val) :
    (↑(marks (O:=O) i++marks (O:=O) j) : Multiset (Name O))+T.labels=(active {i,j}).val := by
  let V : CompactTree (Name O) := .leaf ((↑(marks (O:=O) i) : Multiset (Name O))+T.labels)
  let U : CompactTree (Name O) := .leaf ((↑(marks (O:=O) i++marks (O:=O) j) : Multiset (Name O))+T.labels)
  have hV := markedTree_insert_labels T V hT rfl
  exact markedTree_insert_second_labels V U hij hV (by
    change ((Multiset.ofList (marks (O:=O) i++marks (O:=O) j))+T.labels) =
      (↑(marks (O:=O) j) : Multiset (Name O))+((↑(marks (O:=O) i) : Multiset (Name O))+T.labels)
    rw [show (Multiset.ofList (marks (O:=O) i++marks (O:=O) j)) =
      (↑(marks (O:=O) i) : Multiset (Name O))+(↑(marks (O:=O) j) : Multiset (Name O)) from rfl]
    ac_rfl)

theorem mixedComparison_of_injection (D : Trial) [Fintype O] [Fintype P] (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ∈Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ q,freeMeasure D {q}=0)
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C)
    (R : Finset O) (e : O ↪ P) (a b : O) (hab : a≠b) (c d : P) (hc : c∉Set.range e) (hd : d∉Set.range e)
    (i j : ℕ) (hij : i≠j) (B : Observations (Name O)) (p : Level) (hp : p<1)
    (hB : StrictAt 0 (combTree (mixedOldLabel a) (mixedOldLabel b) p B))
    (hT : (combTree (mixedOldLabel a) (mixedOldLabel b) p B).labels=(active ∅).val)
    (hAug : (combTree (mixedOldLabel (e a)) (mixedOldLabel (e b)) p
      (renameObservations (renameObserved e) B++[(p,mixedOldLabel c,mixedOldLabel d)])).labels=(active ∅).val) :
    let Q := ofTrial D hn hρ clock
    let T := combTree (mixedOldLabel a) (mixedOldLabel b) p B
    let E := renameObservations (renameObserved e) B
    let U := combTree (mixedOldLabel (e a)) (mixedOldLabel (e b)) p E
    let H : (P → Configuration D.N) → ℝ := fun w => G (w∘e)
    let J := augmentedMixedTest D H p c d
    let M := projectedNames e R i
    ∃ K : RightFrame (Name P) (marks i++marks j),
      (∀ q, K.treeAt q=combTree (mixedOldLabel (e a)) (mixedOldLabel (e b)) q
        (E++[(p,mixedOldLabel c,mixedOldLabel d)])) ∧
      Tendsto (fun q => linearResponseSecond D hρ.1 Q J (e a) (e b) (K.treeAt q) i j q)
        (𝓝[>] p) (𝓝 (linearResponseSecondRight D hρ.1 J (e a) (e b) i j K p)) ∧
      Q.alpha^2/8 * gatedProductRun D hρ.1 Q G (pair a b) {i,j} p (mixedSplitGates i j) T (marks i++marks j) =
        (Q.alpha^2/(4*scalarSpeed D)) * linearResponseSecondRight D hρ.1 J (e a) (e b) i j K p +
        Q.alpha^2/8 * (mixedOriginalResidual D hρ.1 H p (e a) (e b) i j M U -
          mixedAugmentedResidual D hρ.1 H p (e a) (e b) c d i j M K) := by
  intro Q T E U H J M
  let f := renameObserved e
  let keep (x : Name P) := x∈Set.range f
  have hEU : U=T.rename f := (combTree_rename f (mixedOldLabel a) (mixedOldLabel b) p B).symm
  have hOrd : StrictAt 0 U := by
    apply (comb_order _ _ _ _ _).mpr
    rw [renameObservations_clocks]
    exact (comb_order _ _ _ _ _).mp hB
  let W := combTree (mixedOldLabel (e a)) (mixedOldLabel (e b)) p (E++[(p,mixedOldLabel c,mixedOldLabel d)])
  have hNames₀ := active_append_marks i j hij W hAug
  have hNames (z : Name P) (hz : z∈M) : z∈(↑(marks (O:=P) i++marks (O:=P) j) : Multiset (Name P))+W.labels := by
    rw [hNames₀]
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp hz
      exact active_original {i,j} (e o)
    · rcases Finset.mem_insert.mp hz with rfl|hz
      · exact (active_mark {i,j} i false).mpr (Finset.mem_insert_self ..)
      · rw [Finset.mem_singleton] at hz
        rw [hz]
        exact (active_mark {i,j} i true).mpr (Finset.mem_insert_self ..)
  have hKeep (z : Name P) (hz : z∈M) : keep z := by
    rcases Finset.mem_union.mp hz with hz|hz
    · obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp hz
      exact ⟨mixedOldLabel o,rfl⟩
    · rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨mark i false,rfl⟩
      · rw [Finset.mem_singleton] at hz
        exact hz.symm ▸ (show keep (mark i true) from ⟨mark i true,rfl⟩)
  have hNew (z : P) (hz : z∉Set.range e) : ¬keep (mixedOldLabel z) := by
    rintro ⟨w,hw⟩
    cases w with
    | inl o => exact hz ⟨o,Sum.inl.inj hw⟩
    | inr t =>
      change (Sum.inr t : Name P)=Sum.inl z at hw
      cases hw
  have hE (z : ClockLevel×Name P×Name P) (hz : z∈E) : keep z.2.1 ∧ keep z.2.2 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
    exact ⟨⟨v.2.1,rfl⟩,⟨v.2.2,rfl⟩⟩
  have hMarks (k : ℕ) (v : Bool) : keep (mark k v) := ⟨mark k v,rfl⟩
  have hi (v : Bool) : mark i v∈M := by
    cases v <;> simp [M,projectedNames]
  have hM (w : P → Configuration D.N) : ‖H w‖≤C := hG _
  obtain ⟨K,hK,hProj⟩ := mixedProjectedRight_comb D clock hρ.1 hν H hC hM p hp (e a) (e b) c d E i j M hOrd
    hNames (hNames₀.symm ▸ (active {i,j}).nodup) keep ⟨mixedOldLabel a,rfl⟩ ⟨mixedOldLabel b,rfl⟩
    (hNew c hc) (hNew d hd) hE (hMarks i) (hMarks j) hKeep hi
  refine ⟨K,hK,?_,?_⟩
  · have hOrd' : ∀ᶠ q in 𝓝[>] p, (K.treeAt q).orderedForks := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi p)] with q hq
      rw [hK]
      exact (augmentedComb_strict _ _ _ _ _ hOrd hq).2
    have hL : K.tree.labels=(active ∅).val :=
      (CompactTree.retime_labels _ _).symm.trans ((congrArg CompactTree.labels (hK p)).trans hAug)
    exact tendsto_linearResponseSecondRight D hn hN hρ clock hν J (mul_nonneg hC (by norm_num))
      (augmentedMixedTest_bound D H p c d hC hM) (e a) (e b) (e.injective.ne hab) i j hij K p hOrd' hL
  · have h₁ := gatedProductRun_eq_normalizedMixedRun D hn hN hρ clock G a b hab i j hij T hB.2 hT p
    have h₂ := normalizedMixedRun_rename D hρ.1 G e e.injective a b i j {i,j} T hB.2
      ((active_append_marks i j hij T hT).symm ▸ (active {i,j}).nodup) p
    rw [← hEU] at h₂
    rw [h₁,← h₂]
    exact mixedComparison_scaled D clock hρ.1 hν H hC hM p (e a) (e b) c d i j M U hOrd.2 K hProj Q.alpha

end
end SKSharp.Heat.Sites
