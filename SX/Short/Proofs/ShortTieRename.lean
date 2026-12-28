module
public import SX.Short.Statements.TiesTrace
public import SX.Move.Interface
public import ShortMixedRelabel
public import KSitesLinearPhysical

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Short.Proofs

open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.MarkedNames SKSharp.Scalar

mutual
  private theorem retime_rename_tree {X Y : Type} (f : X → Y) (g : ClockLevel → ClockLevel)
      (T : CompactTree X) : (T.rename f).retimeClocks g = (T.retimeClocks g).rename f := by
    cases T with
    | leaf A => rfl
    | fork q cs =>
      simp only [CompactTree.rename, CompactTree.retimeClocks]
      rw [retime_rename_forest f g cs]
  private theorem retime_rename_forest {X Y : Type} (f : X → Y) (g : ClockLevel → ClockLevel)
      (cs : CompactForest X) : (cs.rename f).retimeClocks g = (cs.retimeClocks g).rename f := by
    cases cs with
    | nil => rfl
    | cons T ts =>
      simp only [CompactForest.rename, CompactForest.retimeClocks]
      rw [retime_rename_tree f g T, retime_rename_forest f g ts]
end

private theorem active_map_eq {P R : Type} [Fintype P] [Fintype R] (e : P → R)
    (he : Function.Bijective e) (A : Cavity.Labels) :
    (active (O := P) A).val.map (renameObserved e) = (active (O := R) A).val := by
  have hinj : Function.Injective (renameObserved e) := renameObserved_injective he.1
  refine (Multiset.Nodup.ext ((active (O := P) A).nodup.map hinj) (active (O := R) A).nodup).mpr ?_
  intro x
  simp only [Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ⟨y, hy, rfl⟩
    cases y with
    | inl p => exact active_original A (e p)
    | inr c =>
      obtain ⟨k, b⟩ := c
      exact (active_mark (O := R) A k b).mpr ((active_mark (O := P) A k b).mp hy)
  · intro hx
    cases x with
    | inl r =>
      obtain ⟨p, rfl⟩ := he.2 r
      exact ⟨Sum.inl p, active_original A p, rfl⟩
    | inr c =>
      obtain ⟨k, b⟩ := c
      exact ⟨Sum.inr (k, b), (active_mark (O := P) A k b).mpr ((active_mark (O := R) A k b).mp hx), rfl⟩

private theorem gate_rename {P R : Type} (e : P → R) (he : Function.Injective e)
    (B : ClockLevel → ℝ) (i : ℕ) (b : Bool) (S : CompactTree (Name P)) :
    clockGateFactor B (mark (O := R) i false, mark (O := R) i true, b) (S.rename (renameObserved e)) =
      clockGateFactor B (mark (O := P) i false, mark (O := P) i true, b) S := by
  have hf := renameObserved_injective he
  have hs : (S.rename (renameObserved e)).shareLeaf (mark i false) (mark i true) ↔
      S.shareLeaf (mark i false) (mark i true) := by
    simpa only [renameObserved_mark] using
      S.shareLeaf_rename (renameObserved e) hf (mark i false) (mark i true)
  have hl : (S.rename (renameObserved e)).sharedLevel (mark i false) (mark i true) =
      S.sharedLevel (mark i false) (mark i true) := by
    simpa only [renameObserved_mark] using
      S.sharedLevel_rename (renameObserved e) hf (mark i false) (mark i true)
  simp only [clockGateFactor, hs, hl]

private theorem gate_pair_rename {P R : Type} (e : P → R) (he : Function.Injective e)
    (p : ClockLevel) (S : CompactTree (Name P)) :
    clockGateProduct (hardClockGate p)
        [(mark (O := R) 0 false, mark (O := R) 0 true, false),
          (mark (O := R) 1 false, mark (O := R) 1 true, true)] (S.rename (renameObserved e)) =
      clockGateProduct (hardClockGate p)
        [(mark (O := P) 0 false, mark (O := P) 0 true, false),
          (mark (O := P) 1 false, mark (O := P) 1 true, true)] S := by
  simp only [clockGateProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [gate_rename e he _ 0 false S, gate_rename e he _ 1 true S]

private theorem observed_rename {P R : Type} [Fintype P] [Fintype R] (D : Trial) (ht : 0 < D.ρ)
    (e : P → R) (he : Function.Injective e)
    (G : (P → Configuration D.N) → ℝ) (J : (R → Configuration D.N) → ℝ) (W : ℝ)
    (hGJ : ∀ w : R → Configuration D.N, G (w ∘ e) = W * J w)
    (S : CompactTree (Name P)) (hS : S.labels.Nodup) (i : ℕ) :
    observedCharge D ht G i S = W * observedCharge D ht J i (S.rename (renameObserved e)) := by
  have hf := renameObserved_injective he
  have hsh : (S.rename (renameObserved e)).shareLeaf (mark i false) (mark i true) ↔
      S.shareLeaf (mark i false) (mark i true) := by
    simpa only [renameObserved_mark] using
      S.shareLeaf_rename (renameObserved e) hf (mark i false) (mark i true)
  have hl : (S.rename (renameObserved e)).sharedLevel (mark i false) (mark i true) =
      S.sharedLevel (mark i false) (mark i true) := by
    simpa only [renameObserved_mark] using
      S.sharedLevel_rename (renameObserved e) hf (mark i false) (mark i true)
  unfold observedCharge
  by_cases hs : S.shareLeaf (mark i false) (mark i true)
  · have hs' := hsh.mpr hs
    simp [hs, hs']
  · have hs' : ¬ (S.rename (renameObserved e)).shareLeaf (mark i false) (mark i true) :=
      fun h => hs (hsh.mp h)
    simp only [hs, hs', ↓reduceIte]
    unfold SKSharp.Heat.Sites.response
    rw [hl]
    have key := CompactTree.namedEval_rename_on_range (Thermal.trialCompleted D ht) D.profile.val D.s
      S (renameObserved e) hf hS
      (fun σ => (atPair i σ - expectedSelfOverlap D (S.sharedLevel (mark i false) (mark i true))) *
        G (old σ))
    rw [← key, ← CompactTree.namedEval_const_mul]
    congr 1
    funext z
    have hz : G (old (z ∘ renameObserved e)) = W * J (old z) := hGJ (old z)
    simp only [atPair, Function.comp_apply, renameObserved_mark]
    rw [hz]
    ring

private theorem scalar_rename {P R : Type} [Fintype P] [Fintype R] {n : ℕ} (Q : CompactRow n)
    (μ : Paper.ParisiMeasure) (e : P → R) (he : Function.Bijective e) (a b : P) (hab : a ≠ b)
    (S : CompactTree (Name P)) (hF : S.forward 0) (hl : S.labels = (active ({0, 1} : Finset ℕ)).val) :
    scalarFactor Q μ (pair a b) ({0, 1} : Finset ℕ) S =
      scalarFactor Q μ (pair (e a) (e b)) ({0, 1} : Finset ℕ) (S.rename (renameObserved e)) := by
  have hf := renameObserved_injective he.1
  have hRL : (S.rename (renameObserved e)).labels = (active ({0, 1} : Finset ℕ)).val := by
    rw [CompactTree.rename_labels, hl]
    exact active_map_eq e he _
  have hRF : (S.rename (renameObserved e)).forward 0 := forward_rename (renameObserved e) S 0 hF
  rw [scalarFactor_two_selected Q μ a b hab 0 1 (by norm_num) S hF hl,
    scalarFactor_two_selected Q μ (e a) (e b) (he.1.ne hab) 0 1 (by norm_num)
      (S.rename (renameObserved e)) hRF hRL,
    retime_rename_tree, scalarThreeConnected_rename]
  have hA : (keepPair (Sum.inl (e a)) (Sum.inl (e b))) ∘ renameObserved e =
      keepPair (Sum.inl a) (Sum.inl b) := keepPair_rename (renameObserved e) hf (Sum.inl a) (Sum.inl b)
  have hI : (keepPair (mark (O := R) 0 false) (mark (O := R) 0 true)) ∘ renameObserved e =
      keepPair (mark (O := P) 0 false) (mark (O := P) 0 true) :=
    keepPair_rename (renameObserved e) hf (mark 0 false) (mark 0 true)
  have hJ : (keepPair (mark (O := R) 1 false) (mark (O := R) 1 true)) ∘ renameObserved e =
      keepPair (mark (O := P) 1 false) (mark (O := P) 1 true) :=
    keepPair_rename (renameObserved e) hf (mark 1 false) (mark 1 true)
  rw [hA, hI, hJ]

private theorem linear_rename {P R : Type} [Fintype P] [Fintype R] (D : Trial) (ht : 0 < D.ρ)
    {n : ℕ} (Q : CompactRow n) (e : P → R) (he : Function.Bijective e) (a b : P) (hab : a ≠ b)
    (G : (P → Configuration D.N) → ℝ) (J : (R → Configuration D.N) → ℝ) (W : ℝ)
    (hGJ : ∀ w : R → Configuration D.N, G (w ∘ e) = W * J w)
    (T : CompactTree (Name P)) (hO : T.orderedForks) (hL : T.labels = (active ∅).val) (p : ClockLevel) :
    linearResponseSecond D ht Q G a b T 0 1 p =
      W * linearResponseSecond D ht Q J (e a) (e b) (T.rename (renameObserved e)) 0 1 p := by
  have hf := renameObserved_injective he.1
  unfold linearResponseSecond
  rw [show (marks (O := R) 0 ++ marks (O := R) 1) =
      (marks (O := P) 0 ++ marks (O := P) 1).map (renameObserved e) from rfl,
    CompactTree.run_rename, mul_left_comm]
  congr 1
  rw [← CompactTree.run_mulConst]
  apply CompactTree.run_congr_support (CompactWeights.ofFree D.s (freeMeasure D)) ∅ measure_empty 0
    (marks (O := P) 0 ++ marks (O := P) 1) T hO
  intro S hS
  have hV := markedTree_insert_labels T (CompactTree.leaf ((↑(marks (O := P) 0) : Multiset (Name P)) + T.labels))
    hL rfl
  have hSL : S.labels = (active ({0, 1} : Finset ℕ)).val := by
    refine markedTree_insert_second_labels (CompactTree.leaf ((↑(marks (O := P) 0) : Multiset (Name P)) + T.labels))
      S (by norm_num) hV ?_
    rw [hS.2.2.1]
    change ((Multiset.ofList (marks (O := P) 0 ++ marks (O := P) 1)) + T.labels) =
      (↑(marks (O := P) 1) : Multiset (Name P)) + ((↑(marks (O := P) 0) : Multiset (Name P)) + T.labels)
    rw [show (Multiset.ofList (marks (O := P) 0 ++ marks (O := P) 1)) =
      (↑(marks (O := P) 0) : Multiset (Name P)) + (↑(marks (O := P) 1) : Multiset (Name P)) from rfl]
    ac_rfl
  have hfwd : S.forward 0 := forward 0 S (Deletion.from_strict hS.1)
  have hnd : S.labels.Nodup := hSL ▸ (active ({0, 1} : Finset ℕ)).nodup
  rw [scalar_rename Q D.profile.val e he a b hab S hfwd hSL,
    observed_rename D ht e he.1 G J W hGJ S hnd 0, gate_pair_rename e he.1 p S]
  ring

public theorem ShortTieRename : SKSharp.ShortTieRenameStatement := by
  intro d P R _ _ e he a b hab B v U hO hL G J W hGJ
  have hT : combTree (Sum.inl (e a)) (Sum.inl (e b)) v (renameObservations (renameObserved e) B) =
      (combTree (Sum.inl a) (Sum.inl b) v B).rename (renameObserved e) :=
    (combTree_rename (renameObserved e) (Sum.inl a) (Sum.inl b) v B).symm
  have key := linear_rename d.D d.ht.1 d.row e he a b hab G J W hGJ
    (combTree (Sum.inl a) (Sum.inl b) v B) hO.2 hL v
  unfold SKSharp.jointSecond
  rw [hT, key]
  ring

end SKSharp.Short.Proofs
