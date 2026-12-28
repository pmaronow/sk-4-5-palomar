module
public import SX.Short.Statements.Rows
import SpineTrim
import SitesNative
import ShortMixedInjectionCompare
import ShortThermalWarpNames

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open Cavity UpperFlank BudgetScale Heat.CompactRow Heat.Spine History
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.MarkedNames SKSharp.Heat.Sites

noncomputable section

private theorem combOrd {X : Type} (a p : ClockLevel) (x y : X) :
    ∀ B : Observations X,
      List.Pairwise (· ≤ ·) (a :: (B.map Prod.fst ++ [p])) →
        Deletion.Ordered a (combTree x y p B) := by
  intro B
  induction B generalizing a with
  | nil =>
      intro h
      have hap : a ≤ p := by simpa using h
      rw [comb_empty]
      simp [Deletion.Ordered, Deletion.OrderedForest, SKSharp.Scalar.scalarPairTree,
        CompactTree.twig, hap]
  | cons z B ih =>
      obtain ⟨q, c, d⟩ := z
      intro h
      have h0q : a ≤ q := (List.pairwise_cons.mp h).1 q (by simp)
      have htail : List.Pairwise (· ≤ ·) (q :: (B.map Prod.fst ++ [p])) :=
        (List.pairwise_cons.mp h).2
      rw [comb_cons]
      simp only [Deletion.Ordered, Deletion.OrderedForest, CompactTree.twig, true_and, and_true]
      exact ⟨h0q, ih q htail⟩

private theorem combTrimSnoc {X : Type} (K : X → Prop) (x y c d : X) (p : ClockLevel)
    (hx : ¬K x) (hy : ¬K y) (hc : ¬K c) (hd : ¬K d) :
    ∀ B : Observations X,
      (combTree x y p (B ++ [(p,c,d)])).trimKeep K = (combTree x y p B).trimKeep K
  | [] => by
    simp [comb_cons, comb_empty, SKSharp.Scalar.scalarPairTree, CompactTree.twig,
      CompactTree.trimKeep, CompactForest.trimKeep, hx, hy, hc, hd]
  | (q,c',d') :: B => by
    have ih := combTrimSnoc K x y c d p hx hy hc hd B
    rw [List.cons_append, comb_cons, comb_cons]
    simp only [CompactTree.trimKeep, CompactForest.trimKeep, ih]

private theorem pastSnoc {j : ℕ} (v : Fin j → Level) (q : Level) :
    jointPast (Fin.snoc v q) =
      renameObservations (renameObserved (shortTieEarlier (j := j))) (jointPast v) ++
        [(q, Sum.inl (some (Fin.last j), false), Sum.inl (some (Fin.last j), true))] := by
  unfold jointPast
  rw [List.ofFn_succ', List.concat_eq_append]
  simp [renameObservations, renameObserved, shortTieEarlier, Function.comp_def, Fin.snoc_castSucc,
    Fin.snoc_last]

private theorem pastMem {j : ℕ} (v : Fin j → Level) (a : Name (JointName j))
    (h : a ∈ (jointPast v).flatMap (fun z => [z.2.1, z.2.2])) :
    ∃ i c, a = Sum.inl (some i, c) := by
  obtain ⟨z, hz, ha⟩ := List.mem_flatMap.mp h
  unfold jointPast at hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  simp at ha
  rcases ha with rfl | rfl
  · exact ⟨i, false, rfl⟩
  · exact ⟨i, true, rfl⟩

private theorem pastNodup {j : ℕ} (v : Fin j → Level) :
    ((jointPast v).flatMap (fun z => [z.2.1, z.2.2])).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun z hz => ?_, ?_⟩
  · unfold jointPast at hz
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    simp
  · unfold jointPast
    rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    have hne : i ≠ k := ne_of_lt hik
    simp at ha hb
    rcases ha with rfl | rfl <;> simp_all

private theorem treeLabels {j : ℕ} (x : JointTimes j) :
    (jointTree x).labels = (((jointPast x.1).flatMap (fun z => [z.2.1, z.2.2]) ++
      [Sum.inl (none, false), Sum.inl (none, true)] : List (Name (JointName j))) :
        Multiset (Name (JointName j))) := by
  unfold jointTree
  rw [comb_labels]
  rfl

private theorem treeNodup {j : ℕ} (x : JointTimes j) : (jointTree x).labels.Nodup := by
  rw [treeLabels, Multiset.coe_nodup, List.nodup_append']
  refine ⟨pastNodup x.1, by simp, ?_⟩
  intro a ha hb
  obtain ⟨i, c, rfl⟩ := pastMem x.1 a ha
  simp at hb

private theorem treeMem {j : ℕ} (x : JointTimes j) (i : Fin j) (c : Bool) :
    (Sum.inl (some i, c) : Name (JointName j)) ∈ (jointTree x).labels := by
  rw [treeLabels, Multiset.mem_coe]
  have hz : (x.1 i, (Sum.inl (some i, false) : Name (JointName j)),
      (Sum.inl (some i, true) : Name (JointName j))) ∈ jointPast x.1 := by
    unfold jointPast
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hz, by cases c <;> simp⟩)

private theorem earlierInj {j : ℕ} : Function.Injective (shortTieEarlier (j := j)) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp only [shortTieEarlier, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have : a = c := Option.map_injective (Fin.castSucc_injective _) h1
  subst this
  subst h2
  rfl

private theorem expectDelete (D : Trial) (ht : 0 < D.ρ) {L : ℕ} (hL : 0 < L)
    (P : Fin L → Level) (p : Level)
    (hdom : List.Pairwise (· ≤ ·) (List.ofFn P ++ [p]))
    (A : JointTest L D.N) (hA : IgnoresMovingPair (D := D) A (none,false) (none,true)) :
    jointExpect D ht (jointTree (Fin.snoc P p, p)) (fun w => A (w ∘ shortTieEarlier)) =
      jointExpect D ht (jointTree (P, p)) A := by
  let f : Name (JointName L) → Name (JointName (L+1)) := renameObserved shortTieEarlier
  have hf : Function.Injective f := renameObserved_injective earlierInj
  let M : Finset (Name (JointName (L+1))) :=
    Finset.univ.image (fun q : Fin L × Bool =>
      (Sum.inl (some q.1.castSucc, q.2) : Name (JointName (L+1))))
  let E := renameObservations f (jointPast P)
  let a0 : Name (JointName (L+1)) := Sum.inl (none,false)
  let b0 : Name (JointName (L+1)) := Sum.inl (none,true)
  let c0 : Name (JointName (L+1)) := Sum.inl (some (Fin.last L),false)
  let d0 : Name (JointName (L+1)) := Sum.inl (some (Fin.last L),true)
  let T₁ := combTree a0 b0 p (E ++ [(p,c0,d0)])
  let T₂ := combTree a0 b0 p E
  have hT1 : jointTree (Fin.snoc P p, p) = T₁ := by
    show combTree _ _ p (jointPast (Fin.snoc P p)) = _
    rw [pastSnoc]
  have hT2 : (jointTree (P,p)).rename f = T₂ := combTree_rename f _ _ p _
  have hT2n : T₂.labels.Nodup := by
    rw [← hT2, CompactTree.rename_labels]
    exact (treeNodup _).map hf
  have hT1n : T₁.labels.Nodup := by
    rw [← hT1]
    exact treeNodup _
  have hKa : ¬ a0 ∈ M := by simp [M, a0]
  have hKb : ¬ b0 ∈ M := by simp [M, b0]
  have hKc : ¬ c0 ∈ M := by
    simp only [M, c0, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro ⟨i, c⟩ h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Option.some.injEq] at h
    exact Fin.castSucc_ne_last i h.1
  have hKd : ¬ d0 ∈ M := by
    simp only [M, d0, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro ⟨i, c⟩ h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Option.some.injEq] at h
    exact Fin.castSucc_ne_last i h.1
  have hM1 : ∀ x ∈ M, x ∈ T₁.labels := by
    intro x hx
    obtain ⟨⟨i,c⟩,-,rfl⟩ := Finset.mem_image.mp hx
    rw [← hT1]
    exact treeMem _ _ _
  have hM2 : ∀ x ∈ M, x ∈ T₂.labels := by
    intro x hx
    obtain ⟨⟨i,c⟩,-,rfl⟩ := Finset.mem_image.mp hx
    rw [← hT2, CompactTree.rename_labels]
    exact Multiset.mem_map.mpr ⟨Sum.inl (some i, c), treeMem _ i c, rfl⟩
  have hne : M.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0,hL⟩, false))⟩
  have htrim : T₁.trimKeep (· ∈ M) = T₂.trimKeep (· ∈ M) :=
    combTrimSnoc _ a0 b0 c0 d0 p hKa hKb hKc hKd E
  obtain ⟨U, hU⟩ : ∃ U, T₂.trimKeep (· ∈ M) = some U := by
    cases h : T₂.trimKeep (fun x => x ∈ M) with
    | some U => exact ⟨U, rfl⟩
    | none =>
      have h0 := CompactTree.trimKeep_none_label_filter _ T₂ h
      obtain ⟨m, hm⟩ := hne
      rw [@Multiset.filter_eq_nil _ (fun z => z ∈ M) (fun _ => Classical.propDecidable _)] at h0
      exact absurd hm (h0 m (hM2 m hm))
  have hEc : E.map Prod.fst = List.ofFn P := by
    rw [renameObservations_clocks]
    unfold jointPast
    rw [List.map_ofFn]
    rfl
  have h0 : ∀ x : ClockLevel, (0:ClockLevel) ≤ x := fun x => x.2.1
  have hclk : List.Pairwise (· ≤ ·) ((0:ClockLevel) :: (E.map Prod.fst ++ [p])) := by
    rw [hEc]
    exact List.pairwise_cons.mpr ⟨fun x _ => h0 x, hdom⟩
  have hclk1 : List.Pairwise (· ≤ ·)
      ((0:ClockLevel) :: ((E ++ [(p,c0,d0)]).map Prod.fst ++ [p])) := by
    rw [List.map_append, hEc]
    refine List.pairwise_cons.mpr ⟨fun x _ => h0 x, ?_⟩
    refine List.pairwise_append.mpr ⟨by simpa using hdom, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_singleton] at hy
    subst hy
    simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact (List.pairwise_append.mp hdom).2.2 x hx _ (List.mem_singleton_self _)
    · exact le_refl _
  have hF2 : T₂.forward 0 := Sites.forward 0 T₂ (combOrd 0 p a0 b0 E hclk)
  have hF1 : T₁.forward 0 := Sites.forward 0 T₁ (combOrd 0 p a0 b0 _ hclk1)
  let H : (Name (JointName (L+1)) → Configuration D.N) → ℝ :=
    fun σ => A (fun o => σ (Sum.inl (shortTieEarlier o)))
  have hH : ∀ z z', (∀ x ∈ M, z x = z' x) → H z = H z' := by
    intro z z' hz
    apply hA
    rintro ⟨o, c⟩ h1 h2
    cases o with
    | none => cases c <;> simp_all
    | some i => exact hz _ (Finset.mem_image.mpr ⟨(i,c), Finset.mem_univ _, rfl⟩)
  unfold jointExpect
  rw [← CompactTree.namedEval_rename_on_range _ _ _ (jointTree (P,p)) f hf (treeNodup _), hT2, hT1]
  change T₁.namedEval _ _ _ H = T₂.namedEval _ _ _ H
  rw [CompactTree.eval_trim _ _ _ hF1 hT1n hM1 (htrim.trans hU) H hH,
    CompactTree.eval_trim _ _ _ hF2 hT2n hM2 hU H hH]

private def gStep {D : Trial} {h n : ℕ} (E : JointTest h D.N → ℝ) (seed : ℕ)
    (pt : Fin h → Level) (clipped : Bool) (H W L : ℝ)
    (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  let c := if i.val < seed then 0 else E a.1
  (fun w => (a.1 w - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (pt i)
      (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (pt i)),
   fun w => (a.2.1 w - c) * SKUpper.clip L
      (shortGrowthSlot D H W (clipped && decide (i.val = 0)) (pt i)
        (overlap n (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (pt i))),
   fun q => (a.2.2 q - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (pt i)
      (rawPlanted D (pt i) q))

private def gInit (D : Trial) (h n : ℕ) : JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  (fun _ => 1, fun _ => 1, fun _ => 1)

private def gAcc (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (n : ℕ) (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) (H W L : ℝ) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  (List.finRange h).foldl
    (gStep (D := D) (h := h) (n := n) (fun G => jointExpect D ht (jointTree x) G) seed x.1
      clipped H W L)
    (gInit D h n)

private theorem gView (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (n : ℕ) (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) (H W L : ℝ) :
    (shortGrowthViews D ht x n seed clipped false H W L).1 =
      (gAcc D ht n x seed clipped H W L).1 := by
  funext w
  change (gAcc D ht n x seed clipped H W L).1 w - 0 = _
  rw [sub_zero]

private theorem foldRel {α β γ : Type} (f : α → γ → α) (g : β → γ → β) (R : α → β → Prop)
    (h : ∀ a b i, R a b → R (f a i) (g b i)) :
    ∀ (l : List γ) (a : α) (b : β), R a b → R (l.foldl f a) (l.foldl g b)
  | [], _, _, hab => hab
  | i :: l, a, b, hab => foldRel f g R h l (f a i) (g b i) (h a b i hab)

private theorem gStepIgn {D : Trial} {h n : ℕ} (E : JointTest h D.N → ℝ) (seed : ℕ)
    (p : Fin h → Level) (clipped : Bool) (H W L : ℝ)
    (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h)
    (ha : IgnoresMovingPair (D := D) a.1 (none, false) (none, true)) :
    IgnoresMovingPair (D := D)
      (gStep (D := D) (h := h) (n := n) E seed p clipped H W L a i).1 (none, false) (none, true) := by
  intro z z' hz
  have h1 : a.1 z = a.1 z' := ha z z' hz
  have hz1 : z (some i, false) = z' (some i, false) :=
    hz (some i, false) (by simp) (by simp)
  have hz2 : z (some i, true) = z' (some i, true) :=
    hz (some i, true) (by simp) (by simp)
  simp only [gStep, h1, hz1, hz2]

private theorem finRangeSnoc (L : ℕ) :
    List.finRange (L+1) = (List.finRange L).map Fin.castSucc ++ [Fin.last L] :=
  List.finRange_succ_last

private theorem gPrefix (D : Trial) (ht : 0 < D.ρ) {L : ℕ} (n : ℕ) (P : Fin L → Level)
    (q0 p : Level) (seed : ℕ) (clipped : Bool) (H W Lc : ℝ)
    (hE : ∀ G : JointTest L D.N, IgnoresMovingPair (D := D) G (none, false) (none, true) →
      jointExpect D ht (jointTree (Fin.snoc P p, p)) (fun w => G (w ∘ shortTieEarlier)) =
        jointExpect D ht (jointTree (P, q0)) G) :
    let a' := ((List.finRange L).map Fin.castSucc).foldl
      (gStep (D := D) (h := L+1) (n := n)
        (fun G => jointExpect D ht (jointTree (Fin.snoc P p, p)) G) seed (Fin.snoc P p)
        clipped H W Lc) (gInit D (L+1) n)
    a'.1 = (fun w => (gAcc D ht n (P, q0) seed clipped H W Lc).1 (w ∘ shortTieEarlier)) ∧
      IgnoresMovingPair (D := D) (gAcc D ht n (P, q0) seed clipped H W Lc).1
        (none, false) (none, true) := by
  intro a'
  simp only [a', List.foldl_map]
  unfold gAcc
  refine foldRel _ _
    (fun (a' : JointTest (L+1) D.N × JointTest (L+1) n × (Sample D → ℝ))
      (a : JointTest L D.N × JointTest L n × (Sample D → ℝ)) =>
      a'.1 = (fun w => a.1 (w ∘ shortTieEarlier)) ∧
        IgnoresMovingPair (D := D) a.1 (none, false) (none, true)) ?_ _ _ _ ?_
  · rintro a' a i ⟨h1, h2⟩
    refine ⟨?_, gStepIgn _ seed P clipped H W Lc a i h2⟩
    funext w
    simp only [gStep, Fin.val_castSucc, Fin.snoc_castSucc, h1]
    rw [hE a.1 h2]
    rfl
  · exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem rawChild (D : Trial) (ht : 0 < D.ρ) {L : ℕ} (n : ℕ) (P : Fin L → Level)
    (q0 p : Level) (seed : ℕ) (hs : seed ≤ L) (hL : 0 < L) (clipped : Bool) (H W Lc : ℝ)
    (hE : ∀ G : JointTest L D.N, IgnoresMovingPair (D := D) G (none, false) (none, true) →
      jointExpect D ht (jointTree (Fin.snoc P p, p)) (fun w => G (w ∘ shortTieEarlier)) =
        jointExpect D ht (jointTree (P, q0)) G) :
    (shortGrowthViews D ht (Fin.snoc P p, p) n seed clipped false H W Lc).1 =
      shortTieChild D (shortTieCenter D ht (P, q0)
        (shortGrowthViews D ht (P, q0) n seed clipped false H W Lc).1) p W := by
  have hsplit : gAcc D ht n (Fin.snoc P p, p) seed clipped H W Lc =
      gStep (D := D) (h := L+1) (n := n)
        (fun G => jointExpect D ht (jointTree (Fin.snoc P p, p)) G) seed (Fin.snoc P p)
        clipped H W Lc (((List.finRange L).map Fin.castSucc).foldl
          (gStep (D := D) (h := L+1) (n := n)
            (fun G => jointExpect D ht (jointTree (Fin.snoc P p, p)) G) seed (Fin.snoc P p)
            clipped H W Lc) (gInit D (L+1) n)) (Fin.last L) := by
    unfold gAcc
    rw [finRangeSnoc, List.foldl_append]
    rfl
  obtain ⟨h1, h2⟩ := gPrefix D ht n P q0 p seed clipped H W Lc hE
  rw [gView, gView, hsplit]
  generalize (((List.finRange L).map Fin.castSucc).foldl
          (gStep (D := D) (h := L+1) (n := n)
            (fun G => jointExpect D ht (jointTree (Fin.snoc P p, p)) G) seed (Fin.snoc P p)
            clipped H W Lc) (gInit D (L+1) n)) = a' at h1 ⊢
  have hnl : ¬ L < seed := by omega
  have hd : decide (L = 0) = false := by simp; omega
  funext w
  simp only [gStep, shortTieChild, shortTieCenter, h1, Fin.val_last, Fin.snoc_last, hnl,
    ↓reduceIte, hd, Bool.and_false]
  rw [hE _ h2]
  simp only [shortGrowthSlot, Bool.false_eq_true, ↓reduceIte]
  ring

private theorem histLen (r A : ℝ) : ∀ w : Word, (upperHistoryShifts r A w).length = w.length
  | [] => rfl
  | _ :: w => by
    show (_ :: upperHistoryShifts r A w).length = _
    rw [List.length_cons, histLen r A w, List.length_cons]

section Run
variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]

private theorem seedPos (u : ShortRun x Z) : 1 ≤ u.seed := by
  unfold ShortRun.seed
  split <;> omega

private theorem lenCons (u : ShortRun x Z) (b : Bool) (w : Word) :
    u.len (b::w) = u.len w + 1 := by
  unfold ShortRun.len
  rw [List.length_cons]
  omega

private theorem offOld (u : ShortRun x Z) (b : Bool) (w : Word) (i : Fin (u.len (b::w)))
    (hi : i.val < u.len w) : u.offsets (b::w) i = u.offsets w ⟨i.val, hi⟩ := by
  unfold ShortRun.offsets
  by_cases h : i.val < u.seed
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have hl : i.val - u.seed < (upperHistoryShifts x.r x.A w).reverse.length := by
      rw [List.length_reverse, histLen]
      unfold ShortRun.len at hi
      omega
    show (upperChoiceShift x.r x.A w.length b :: upperHistoryShifts x.r x.A w).reverse[i.val-u.seed]? = _
    rw [List.reverse_cons, List.getElem?_append_left hl]

private theorem offNew (u : ShortRun x Z) (b : Bool) (w : Word) (i : Fin (u.len (b::w)))
    (hi : i.val = u.len w) :
    u.offsets (b::w) i = some (upperChoiceShift x.r x.A w.length b) := by
  unfold ShortRun.offsets
  have h : ¬ i.val < u.seed := by
    unfold ShortRun.len at hi
    omega
  simp only [h, ↓reduceIte]
  have hl : (upperHistoryShifts x.r x.A w).reverse.length ≤ i.val - u.seed := by
    rw [List.length_reverse, histLen]
    unfold ShortRun.len at hi
    omega
  show (upperChoiceShift x.r x.A w.length b :: upperHistoryShifts x.r x.A w).reverse[i.val-u.seed]? = _
  rw [List.reverse_cons, List.getElem?_append_right hl, List.length_reverse, histLen]
  have h0 : i.val - u.seed - w.length = 0 := by
    unfold ShortRun.len at hi
    omega
  rw [h0]
  rfl

private theorem pastCons (u : ShortRun x Z) (b : Bool) (w : Word) (z : Z)
    (i : Fin (u.len (b::w))) :
    u.past (b::w) z i = (Fin.snoc (α := fun _ => Level) (u.past w z) (u.p w.length b z)
      (Fin.cast (lenCons u b w) i) : Level) := by
  by_cases hi : i.val < u.len w
  · have hc : Fin.cast (lenCons u b w) i = Fin.castSucc ⟨i.val, hi⟩ := Fin.ext rfl
    rw [hc, Fin.snoc_castSucc]
    unfold ShortRun.past
    rw [offOld u b w i hi]
  · have he : i.val = u.len w := by
      have h2 : i.val < u.len (b::w) := i.2
      have h3 := lenCons u b w
      omega
    have hc : Fin.cast (lenCons u b w) i = Fin.last (u.len w) := Fin.ext he
    rw [hc, Fin.snoc_last]
    unfold ShortRun.past
    rw [offNew u b w i he]
    rfl

private theorem baseCons (u : ShortRun x Z) (b : Bool) (w : Word) (z : Z) :
    u.base (b::w) z = u.p w.length b z := rfl

end Run

private theorem castEq {N : ℕ} (S : ∀ j, JointTimes j × JointTest j N → ℝ)
    (F : ∀ j, JointTimes j → JointTest j N) {k m : ℕ} (hk : k = m)
    (y : JointTimes k) (y' : JointTimes m)
    (h1 : ∀ i : Fin k, y.1 i = y'.1 (Fin.cast hk i)) (h2 : y.2 = y'.2) :
    S k (y, F k y) = S m (y', F m y') := by
  subst hk
  obtain ⟨a, c⟩ := y
  obtain ⟨a', c'⟩ := y'
  have ha : a = a' := funext fun i => by simpa using h1 i
  simp only at h2
  subst ha
  subst h2
  rfl

public theorem ShortChild : SKSharp.ShortChildStatement := by
  intro hE s n x Z _ u _hV f w hMarks hStage _hHist b
  obtain ⟨-, -, hSpine, -, -⟩ := hE
  have hN : 2 ≤ x.D.N := by
    have h1 := f.size
    have h2 := f.hm
    omega
  have hmass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  unfold ShortRun.Marks at hMarks
  unfold ShortRun.Stage at hStage
  filter_upwards [hMarks.2.2.2.2, hStage.2.2] with z hLow hUp
  obtain ⟨hdl, -, -⟩ := hLow
  obtain ⟨-, -, -, -, -, -, -, hdom⟩ := hUp
  have hdb := hdom b
  let L := u.len w
  let P := u.past w z
  let q0 := u.base w z
  let p := u.p w.length b z
  have hs : u.seed ≤ L := by
    show u.seed ≤ w.length + u.seed
    omega
  have hL : 0 < L := lt_of_lt_of_le (seedPos u) hs
  have hE : ∀ G : JointTest L x.D.N, IgnoresMovingPair (D := x.D) G (none, false) (none, true) →
      jointExpect x.D f.ht.1 (jointTree (Fin.snoc P p, p)) (fun w => G (w ∘ shortTieEarlier)) =
        jointExpect x.D f.ht.1 (jointTree (P, q0)) G := by
    intro G hG
    rw [expectDelete x.D f.ht.1 hL P p hdb.1 G hG]
    have h1 := (hSpine x.D f.ht hN f.hc hmass L (P, q0) hdl G hG).2.1
    have h2 := (hSpine x.D f.ht hN f.hc hmass L (P, p) hdb G hG).2.1
    rw [h1, h2]
    rfl
  have hraw := rawChild x.D f.ht.1 f.m P q0 p u.seed hs hL u.clip x.H x.W ((ell x.D.N)^32) hE
  show f.T.slope (u.len (b::w)) (u.lower (b::w) z, u.raw f (b::w) z) = _
  change _ = f.T.slope (L+1) ((Fin.snoc P p, p), shortTieChild x.D (shortTieCenter x.D f.ht.1 (P, q0)
    (shortGrowthViews x.D f.ht.1 (P, q0) f.m u.seed u.clip false x.H x.W ((ell x.D.N)^32)).1) p x.W)
  rw [← hraw]
  exact castEq f.T.slope
    (fun j y => (shortGrowthViews x.D f.ht.1 y f.m u.seed u.clip false x.H x.W
      ((ell x.D.N)^32)).1) (lenCons u b w) (u.lower (b::w) z) (Fin.snoc P p, p)
    (fun i => pastCons u b w z i) (baseCons u b w z)

end

end SKSharp.Short.Proofs
