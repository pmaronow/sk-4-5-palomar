module
public import ShortMixedCombRight
public import ShortMixedRightRow
public import ShortMixedRelabel

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape MarkedNames Cavity CompactRow SKSharp.Heat.Placement

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {O : Type}

abbrev mixedOldLabel (o : O) : Name O := .inl o

theorem augmentedComb_strict {X : Type} (a b c d : X) (B : Observations X) {p r : ClockLevel}
    (hB : StrictAt 0 (combTree a b p B)) (hpr : p<r) :
    StrictAt 0 (combTree a b r (B++[(p,c,d)])) := by
  rw [comb_order] at hB ⊢
  have hExt : List.Pairwise (· < ·) ((0::(B.map Prod.fst++[p]))++[r]) := by
    apply List.pairwise_append.mpr
    refine ⟨hB,List.pairwise_singleton _ _,fun q hq z hz => ?_⟩
    rw [List.mem_singleton] at hz
    subst z
    rcases List.mem_cons.mp hq with hq|hq
    · exact hq.symm ▸ ((List.pairwise_cons.mp hB).1 p (List.mem_append_right _ (List.mem_singleton_self _))).trans hpr
    · rcases List.mem_append.mp hq with hk|hk
      · exact (List.pairwise_append.mp (List.pairwise_cons.mp hB).2).2.2 q hk p (List.mem_singleton_self _)|>.trans hpr
      · exact (List.mem_singleton.mp hk).symm ▸ hpr
  simpa only [List.cons_append,List.append_assoc,List.map_append,List.map_singleton] using hExt

theorem mixedProjectedRight_comb (D : Trial) (clock : WeakClock D) (ht : 0<D.ρ)
    (hν : ∀ r,freeMeasure D {r}=0) (G : (O → Configuration D.N) → ℝ)
    {C : ℝ} (hC : 0≤C) (hG : ∀ w,‖G w‖≤C) (p : Level) (h₁ : p<1)
    (a b c d : O) (B : Observations (Name O)) (i j : ℕ) (M : Finset (Name O))
    (hB : StrictAt 0 (combTree (mixedOldLabel a) (mixedOldLabel b) p B))
    (hNames : ∀ z∈M, z∈(↑(marks (O:=O) i++marks (O:=O) j) : Multiset (Name O))+
      (combTree (mixedOldLabel a) (mixedOldLabel b) p (B++[(p,mixedOldLabel c,mixedOldLabel d)])).labels)
    (hN : ((↑(marks (O:=O) i++marks (O:=O) j) : Multiset (Name O))+
      (combTree (mixedOldLabel a) (mixedOldLabel b) p (B++[(p,mixedOldLabel c,mixedOldLabel d)])).labels).Nodup)
    (keep : Name O → Prop) (hka : keep (mixedOldLabel a)) (hkb : keep (mixedOldLabel b))
    (hkc : ¬keep (mixedOldLabel c)) (hkd : ¬keep (mixedOldLabel d)) (hKeep : ∀ z∈B,keep z.2.1 ∧ keep z.2.2)
    (hi : ∀ e,keep (mark i e)) (hj : ∀ e,keep (mark j e))
    (hM : ∀ z∈M,keep z) (hmi : ∀ e,mark i e∈M) :
    ∃ K : RightFrame (Name O) (marks i++marks j),
      (∀ q, K.treeAt q=combTree (mixedOldLabel a) (mixedOldLabel b) q (B++[(p,mixedOldLabel c,mixedOldLabel d)])) ∧
      mixedProjectedRightValue D ht G p p a b i j M K =
        mixedProjectedRun D ht G p p a b i j M (combTree (mixedOldLabel a) (mixedOldLabel b) p B) := by
  obtain ⟨K,hK,_⟩ := exists_comb_rightFrame (mixedOldLabel a) (mixedOldLabel b) (B++[(p,mixedOldLabel c,mixedOldLabel d)]) (marks i++marks j)
  obtain ⟨J,hJ,hJ'⟩ := exists_comb_rightFrame (mixedOldLabel a) (mixedOldLabel b) B (marks i++marks j)
  refine ⟨K,hK,?_⟩
  have hLabels : K.tree.labels=(combTree (mixedOldLabel a) (mixedOldLabel b) p (B++[(p,mixedOldLabel c,mixedOldLabel d)])).labels :=
    (CompactTree.retime_labels _ _).symm.trans (congrArg CompactTree.labels (hK p))
  have ha : mixedOldLabel a∈K.tree.labels := by rw [hLabels,comb_labels]; simp
  have hEqualTrim : ∀ᶠ q in 𝓝[>] p, (K.treeAt q).trimKeep keep=some (J.treeAt q) ∧ (K.treeAt q).orderedForks := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi p)] with q hq
    rw [hK,hJ]
    exact ⟨comb_trim_last_pair (mixedOldLabel a) (mixedOldLabel b) B p q (mixedOldLabel c) (mixedOldLabel d) keep hka hkb hkc hkd hKeep,
      (augmentedComb_strict (mixedOldLabel a) (mixedOldLabel b) (mixedOldLabel c) (mixedOldLabel d) B hB hq).2⟩
  have hpB : p∉B.map Prod.fst := by
    intro hp
    have hPair := (comb_order (mixedOldLabel a) (mixedOldLabel b) B 0 p).mp hB
    rw [List.pairwise_cons] at hPair
    exact (lt_irrefl p) ((List.pairwise_append.mp hPair.2).2.2 p hp p (List.mem_singleton_self _))
  rw [mixedProjectedRight_eq_trim D clock ht hν G hC hG p p h₁ a b i j M K J keep hka hkb hi hj hM hmi
    hEqualTrim ha (by simpa only [hLabels] using hNames) (by simpa only [hLabels] using hN),← hJ]
  have he := J.run_eq_stampedValue D hν p (hJ' p hpB (ne_of_lt h₁)) (mixedSplitGates i j)
    (mixedProjectedCharge D ht G p a b i j M) (mixedProjectedCharge_admissible D clock ht G p a b i j M hC hG)
  unfold mixedProjectedRun
  have e : guardedProjectedMixed D ht G p p a b i j M =
      fun U => clockGateProduct (hardClockGate p) (mixedSplitGates i j) U*
        mixedProjectedCharge D ht G p a b i j M U := funext (guardedProjectedMixed_eq D ht G p p a b i j M)
  rw [e]
  exact he.symm

def augmentedMixedTest (D : Trial) (G : (O → Configuration D.N) → ℝ) (p : Level) (c d : O)
    (z : O → Configuration D.N) : ℝ :=
  G z * centeredDrawOverlap D p (z c,z d)

theorem augmentedMixedTest_bound (D : Trial) (G : (O → Configuration D.N) → ℝ)
    (p : Level) (c d : O) {C : ℝ} (hC : 0≤C) (hG : ∀ z,‖G z‖≤C) (z : O → Configuration D.N) :
    ‖augmentedMixedTest D G p c d z‖≤C*2 := by
  rw [augmentedMixedTest,norm_mul]
  exact mul_le_mul (hG z) (centeredDrawOverlap_bound D p _) (norm_nonneg _) hC

theorem mixedRowCharge_run_eq_normalized (D : Trial) (ht : 0<D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (i j : ℕ) (A : Labels)
    (T : CompactTree (Name O)) (hT : T.orderedForks) (q : ClockLevel) :
    T.run (.ofFree D.s (freeMeasure D)) 0 (marks i++marks j) (fun U =>
      clockGateProduct (hardClockGate q) (mixedSplitGates i j) U*mixedRowCharge D ht G a b i j A U)=
      normalizedMixedRun D ht G a b i j A T q := by
  unfold normalizedMixedRun
  apply T.run_congr_support (.ofFree D.s (freeMeasure D)) ∅ measure_empty 0 (marks i++marks j) hT
  intro U hU
  rw [mixedRowCharge,clippedProductMoment_eq D ht G A U (forward 0 U (Deletion.from_strict hU.1))]
  rfl

end
end SKSharp.Heat.Sites
