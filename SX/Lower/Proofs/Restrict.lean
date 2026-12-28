module
public import SX.Lower.Statements.Start
public import HeatPairTrialMarginal
public import PlacementComb
public import PlacementCombFrame
public import HeatCubicSidePrefix

namespace SKSharp.Lower.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Heat.Placement
open SKSharp.Heat.MarkedNames SKSharp.Thermal CompactShape

private def combNames {X : Type} (x y : X) (b : List (ClockLevel × X × X)) : List X :=
  (b.flatMap fun w => [w.2.1, w.2.2]) ++ [x, y]

private theorem combNames_cons {X : Type} (x y : X) (q : ClockLevel) (c d : X)
    (b : List (ClockLevel × X × X)) :
    combNames x y ((q,c,d)::b) = c :: d :: combNames x y b := by
  simp [combNames]

private theorem combLabels_eq {X : Type} (x y : X) (p : ClockLevel)
    (b : List (ClockLevel × X × X)) :
    (combTree x y p b).labels = (combNames x y b : Multiset X) := by
  have h2 : (x ::ₘ y ::ₘ 0 : Multiset X) = (([x,y] : List X) : Multiset X) := rfl
  rw [comb_labels, h2]
  simp only [combNames, Multiset.coe_add]

private theorem combMemLabels {X : Type} (x y : X) (p : ClockLevel)
    (b : List (ClockLevel × X × X)) (z : X) :
    z ∈ (combTree x y p b).labels ↔ z ∈ combNames x y b := by
  rw [combLabels_eq, Multiset.mem_coe]

private theorem combNodupHead {X : Type} (x y : X) (q : ClockLevel) (c d : X)
    (b : List (ClockLevel × X × X))
    (h : (combNames x y ((q,c,d)::b)).Nodup) :
    c ≠ d ∧ c ∉ combNames x y b ∧ d ∉ combNames x y b ∧ (combNames x y b).Nodup := by
  rw [combNames_cons] at h
  obtain ⟨hcd,h2⟩ := List.nodup_cons.mp h
  obtain ⟨hd,h3⟩ := List.nodup_cons.mp h2
  exact ⟨fun e => hcd (e ▸ List.mem_cons_self),
    fun hc => hcd (List.mem_cons_of_mem _ hc), hd, h3⟩

private theorem sharedLevelMem {X : Type} (x y : X) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)) (q : ClockLevel) (c d : X),
      (q,c,d) ∈ b → (combNames x y b).Nodup →
      (combTree x y p b).sharedLevel c d = q := by
  intro b
  induction b with
  | nil => intro q c d h; simp at h
  | cons z b ih =>
      intro q c d hm hnd
      obtain ⟨q',c',d'⟩ := z
      obtain ⟨hcd',hc',hd',hN⟩ := combNodupHead x y q' c' d' b hnd
      rw [comb_cons]
      rcases List.mem_cons.mp hm with h | h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest, CompactTree.twig,
          CompactTree.labels, combMemLabels, hc', hd', hcd', Ne.symm hcd']
      · have hcN : c ∈ combNames x y b := by
          have hc0 : c ∈ b.flatMap fun w => [w.2.1,w.2.2] :=
            List.mem_flatMap.mpr ⟨(q,c,d),h,by simp⟩
          exact List.mem_append_left _ hc0
        have hdN : d ∈ combNames x y b := by
          have hd0 : d ∈ b.flatMap fun w => [w.2.1,w.2.2] :=
            List.mem_flatMap.mpr ⟨(q,c,d),h,by simp⟩
          exact List.mem_append_left _ hd0
        have hcc : c ≠ c' := fun e => hc' (e ▸ hcN)
        have hcd2 : c ≠ d' := fun e => hd' (e ▸ hcN)
        have hdc : d ≠ c' := fun e => hc' (e ▸ hdN)
        have hdd : d ≠ d' := fun e => hd' (e ▸ hdN)
        have hI := ih q c d h hN
        simp [CompactTree.sharedLevel, CompactTree.sharedLevelForest, CompactTree.twig,
          CompactTree.labels, combMemLabels, hI, hcN, hdN, hcc, hcd2, hdc, hdd]

private theorem noShareLeafComb {X : Type} (x y : X) (p : ClockLevel) :
    ∀ (b : List (ClockLevel × X × X)) (a c : X), a ≠ c →
      ¬ (combTree x y p b).shareLeaf a c := by
  intro b
  induction b with
  | nil =>
      intro a c hac h
      simp only [comb_empty, SKSharp.Scalar.scalarPairTree, CompactTree.shareLeaf,
        CompactTree.shareLeafForest, CompactTree.twig, Multiset.mem_cons,
        Multiset.notMem_zero, or_false] at h
      rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · exact hac (h1.trans h2.symm)
      · exact hac (h1.trans h2.symm)
  | cons z b ih =>
      intro a c hac h
      obtain ⟨q,c',d'⟩ := z
      rw [comb_cons] at h
      simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest, CompactTree.twig,
        Multiset.mem_cons, Multiset.notMem_zero, or_false] at h
      rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | h3
      · exact hac (h1.trans h2.symm)
      · exact hac (h1.trans h2.symm)
      · exact ih a c hac h3

private theorem jointNodup {j : ℕ} (x : SKSharp.JointTimes j)
    (hnd : (SKSharp.jointTree x).labels.Nodup) :
    (combNames (Sum.inl (none,false)) (Sum.inl (none,true))
      (SKSharp.jointPast x.1)).Nodup := by
  have h := hnd
  unfold SKSharp.jointTree at h
  rw [combLabels_eq, Multiset.coe_nodup] at h
  exact h

private theorem jointCutShare {j : ℕ} (x : SKSharp.JointTimes j)
    (hnd : (SKSharp.jointTree x).labels.Nodup) (i : Fin j) :
    (SKSharp.jointTree x).sharedLevel (Sum.inl (some i,false)) (Sum.inl (some i,true)) = x.1 i := by
  unfold SKSharp.jointTree
  refine sharedLevelMem _ _ _ _ _ _ _ ?_ (jointNodup x hnd)
  simp [SKSharp.jointPast]

private theorem jointNoShare {j : ℕ} (x : SKSharp.JointTimes j)
    (a c : SKSharp.JointName j ⊕ (ℕ × Bool)) (hac : a ≠ c) :
    ¬ (SKSharp.jointTree x).shareLeaf a c :=
  noShareLeafComb _ _ _ _ _ _ hac

private def prefixName {m n : ℕ} (h : m ≤ n) (o : SKSharp.JointName m) : SKSharp.JointName n :=
  (o.1.map (Fin.castLE h), o.2)

private def prefixLabel {m n : ℕ} (h : m ≤ n) :
    Name (SKSharp.JointName m) → Name (SKSharp.JointName n) :=
  Sum.map (prefixName h) id

private def mapObservations {X Y : Type} (f : X → Y) (B : Observations X) : Observations Y :=
  B.map fun z => (z.1, f z.2.1, f z.2.2)

private def obsNames {Y : Type} (B : Observations Y) : List Y :=
  B.flatMap fun z => [z.2.1, z.2.2]

private theorem obsNames_cons {Y : Type} (q : ClockLevel) (c d : Y) (B : Observations Y) :
    obsNames ((q,c,d)::B) = c :: d :: obsNames B := by
  simp [obsNames]

private theorem obsNames_append {Y : Type} (B C : Observations Y) :
    obsNames (B ++ C) = obsNames B ++ obsNames C := by
  simp [obsNames, List.flatMap_append]

private theorem obsNames_map {Y' Y : Type} (f : Y' → Y) (B : Observations Y') :
    obsNames (mapObservations f B) = (obsNames B).map f := by
  induction B with
  | nil => rfl
  | cons z B ih =>
      obtain ⟨q,c,d⟩ := z
      have e : mapObservations f ((q,c,d)::B) = (q, f c, f d) :: mapObservations f B := rfl
      rw [e, obsNames_cons, obsNames_cons, ih]
      rfl

private theorem mapObservations_id {Y : Type} (B : Observations Y) :
    mapObservations id B = B := by
  induction B with
  | nil => rfl
  | cons z B ih =>
      obtain ⟨q,c,d⟩ := z
      change (q, c, d) :: mapObservations id B = _
      rw [ih]

private theorem offsets_append_prefix {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (a t : History.Word) :
    ∀ i : Fin t.length,
      X.offsets (a ++ t) (Fin.castLE (by simp) i) = X.offsets t i := by
  induction a with
  | nil =>
      intro i
      rfl
  | cons e a ih =>
      intro i
      have hcast : Fin.castLE (by simp only [List.length_append, List.length_cons]; omega :
          t.length ≤ ((e :: a) ++ t).length) i =
          (Fin.castLE (by simp only [List.length_append]; omega : t.length ≤ (a ++ t).length) i).castSucc := by
        apply Fin.ext
        rfl
      change X.offsets (e :: (a ++ t)) _ = X.offsets t i
      rw [hcast]
      simp only [SKSharp.Low.Sample.offsets, Fin.snoc_castSucc]
      exact ih i

private theorem jointPast_take {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (a t : History.Word) (x : ℝ) :
    (SKSharp.jointPast (X.past (a ++ t) x)).take t.length =
      mapObservations (prefixLabel (by simp only [List.length_append]; omega))
        (SKSharp.jointPast (X.past t x)) := by
  let hlen : t.length ≤ (a ++ t).length := by simp only [List.length_append]; omega
  change (List.ofFn fun i : Fin (a ++ t).length =>
      (X.past (a ++ t) x i, Sum.inl (some i,false), Sum.inl (some i,true))).take t.length =
    mapObservations (prefixLabel hlen) (List.ofFn fun i : Fin t.length =>
      (X.past t x i, Sum.inl (some i,false), Sum.inl (some i,true)))
  rw [← Fin.ofFn_take_eq_take_ofFn hlen]
  simp only [mapObservations, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  apply Prod.ext
  · exact congrArg (fun u => LowerFork.translatedMark u x) (offsets_append_prefix X a t i)
  · apply Prod.ext <;> rfl

private theorem mem_obsNames_jointPast {j : ℕ} (u : Fin j → Level) (i : Fin j) (b : Bool) :
    (Sum.inl (some i, b) : Name (SKSharp.JointName j)) ∈ obsNames (SKSharp.jointPast u) := by
  unfold obsNames SKSharp.jointPast
  rw [List.mem_flatMap]
  refine ⟨(u i, Sum.inl (some i,false), Sum.inl (some i,true)), ?_, ?_⟩
  · rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  · cases b <;> simp

private theorem combSpine_labels {X : Type} (B : Observations X) :
    (Placement.comb B).labels =
      (↑(B.flatMap fun z => [z.2.1,z.2.2]) : Multiset X) := by
  induction B with
  | nil => simp [Placement.comb, Spine.labels]
  | cons z B ih =>
      obtain ⟨q,c,d⟩ := z
      simp [Placement.comb, Spine.labels, CompactTree.forestLabels, CompactTree.labels,
        CompactTree.twig, ih]

private theorem comb_count {Y : Type} (R : Observations Y) (h : (obsNames R).Nodup) (x : Y) :
    (shapeLabels (.fork (Placement.comb R).sideShape)).count x ≤ 1 := by
  rw [shapeLabels, sideShape_labels, combSpine_labels]
  exact Multiset.nodup_iff_count_le_one.mp (Multiset.coe_nodup.mpr h) x

private theorem read_head (D : Trial) {Y : Type} (q : ClockLevel) (c d : Y) (R : Observations Y)
    (hnd : (obsNames ((q,c,d)::R)).Nodup)
    (y : SideOutcome D.N (Placement.comb ((q,c,d)::R))) :
    readSideName D (Placement.comb ((q,c,d)::R)) y c = y.1.1 ∧
    readSideName D (Placement.comb ((q,c,d)::R)) y d = y.1.2.1 ∧
    ∀ z ∈ obsNames R,
      readSideName D (Placement.comb ((q,c,d)::R)) y z =
        readSideName D (Placement.comb R) y.2.2 z := by
  have hcnt := comb_count _ hnd
  have hndR : (obsNames R).Nodup := by
    rw [obsNames_cons] at hnd
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
  refine ⟨readName_of_occurs _ y c (hcnt c) (Or.inl (Or.inl ⟨by simp, rfl⟩)),
    readName_of_occurs _ y d (hcnt d) (Or.inl (Or.inr (Or.inl ⟨by simp, rfl⟩))),
    ?_⟩
  intro z hz
  have hzS : z ∈ forestShapeLabels (Placement.comb R).sideShape := by
    rw [sideShape_labels, combSpine_labels]
    exact Multiset.mem_coe.mpr hz
  obtain ⟨σ, hσ⟩ := occursForest_exists z _ y.2.2 hzS
  exact (readName_of_occurs _ y z (hcnt z) (Or.inr (Or.inr hσ))).trans
    (readName_of_occurs (.fork (Placement.comb R).sideShape) y.2.2 z (comb_count R hndR z)
      (show occurs z σ (.fork (Placement.comb R).sideShape) y.2.2 from hσ)).symm

private theorem fork_integral (D : Trial) {Y : Type} (q : ClockLevel) (L Rf : CompactForest Y)
    (S : Spine Y) (ω : Sample D)
    (F : SideOutcome D.N (Spine.fork q L S Rf) → ℝ)
    (g : ForestOutcome (Configuration D.N) (forestShapeOf L).1 → SideOutcome D.N S → ℝ)
    (hF : ∀ y, F y = g y.1 y.2.2) :
    (∫ y, F y ∂(Spine.fork q L S Rf).trialSideKernel D ω) =
      ∫ l, (∫ s, g l s ∂S.trialSideKernel D ω)
        ∂trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2 ω := by
  let _ := forestOutcomeSingleton (S:=Configuration D.N) (forestShapeOf L).1
  let _ := forestOutcomeSingleton (S:=Configuration D.N) (forestShapeOf Rf).1
  let _ := forestOutcomeSingleton (S:=Configuration D.N) S.sideShape
  let KL := trialPathForest D q (forestShapeOf L).1 (forestShapeOf L).2
  let KR := trialPathForest D q (forestShapeOf Rf).1 (forestShapeOf Rf).2
  let KS := S.trialSideKernel D
  let _ : IsMarkovKernel KL := trialPathForest_markov D q _ _
  let _ : IsMarkovKernel KR := trialPathForest_markov D q _ _
  let _ : IsMarkovKernel KS := S.trialSideKernel_markov D
  have e : (fun y => F y) = fun y => g y.1 y.2.2 := funext hF
  rw [e]
  change (∫ y : ForestOutcome (Configuration D.N) (forestShapeOf L).1 ×
    (ForestOutcome (Configuration D.N) (forestShapeOf Rf).1 × SideOutcome D.N S),
    g y.1 y.2.2 ∂(KL ×ₖ (KR ×ₖ KS)) ω) = _
  rw [Kernel.prod_apply, integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (Filter.Eventually.of_forall fun l => ?_)
  dsimp only
  rw [Kernel.prod_apply, integral_prod _ Integrable.of_finite]
  simp only [integral_const, probReal_univ, one_smul]
  rfl

private abbrev twigUnit : CompactForest Unit :=
  .cons (CompactTree.twig ()) (.cons (CompactTree.twig ()) .nil)

private noncomputable def canon (D : Trial) (ω : Sample D) {Y : Type} :
    Observations Y → ((Y → Configuration D.N) → ℝ) → ℝ
  | [], H => H (fun _ => default)
  | (q,c,d)::B, H =>
      ∫ l : ForestOutcome (Configuration D.N) (forestShapeOf twigUnit).1,
        canon D ω B (fun w => H (fun o => if o = c then l.1 else if o = d then l.2.1 else w o))
        ∂trialPathForest D q (forestShapeOf twigUnit).1 (forestShapeOf twigUnit).2 ω

private theorem canon_eq (D : Trial) (ω : Sample D) {Y' Y : Type} (f : Y' → Y)
    (C : Observations Y) :
    ∀ (B : Observations Y') (B'' : Observations Y), B'' = mapObservations f B ++ C →
    (obsNames B'').Nodup →
    ∀ H : (Y' → Configuration D.N) → ℝ,
      (∀ w w', (∀ o ∈ obsNames B, w o = w' o) → H w = H w') →
      (∫ y, H (fun o => readSideName D (Placement.comb B'') y (f o))
        ∂(Placement.comb B'').trialSideKernel D ω) = canon D ω B H := by
  intro B
  induction B with
  | nil =>
      intro B'' _ _ H hH
      have hc : ∀ w, H w = H (fun _ => default) := fun w =>
        hH _ _ (fun o ho => by simp [obsNames] at ho)
      have e : (fun y => H (fun o => readSideName D (Placement.comb B'') y (f o))) =
          fun _ => H (fun _ => default) := funext fun y => hc _
      let _ := (Placement.comb B'').trialSideKernel_markov D
      rw [e, integral_const, probReal_univ, one_smul]
      rfl
  | cons z B ih =>
      obtain ⟨q,c,d⟩ := z
      intro B'' hB hnd H hH
      subst hB
      have hnd' : (obsNames ((q, f c, f d) :: (mapObservations f B ++ C))).Nodup := hnd
      have hndR : (obsNames (mapObservations f B ++ C)).Nodup := by
        rw [obsNames_cons] at hnd'
        exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
      refine (fork_integral D q (.cons (CompactTree.twig (f c)) (.cons (CompactTree.twig (f d)) .nil))
        .nil (Placement.comb (mapObservations f B ++ C)) ω _
        (fun l s => H (fun o => if o = c then l.1 else if o = d then l.2.1 else
          readSideName D (Placement.comb (mapObservations f B ++ C)) s (f o))) ?_).trans ?_
      · intro y
        obtain ⟨h1, h2, h3⟩ := read_head D q (f c) (f d) _ hnd' y
        apply hH
        intro o ho
        rw [obsNames_cons] at ho
        by_cases hoc : o = c
        · subst hoc
          exact h1.trans (by simp; rfl)
        by_cases hod : o = d
        · subst hod
          exact h2.trans (by simp [hoc]; rfl)
        · have hoB : o ∈ obsNames B := by
            rcases List.mem_cons.mp ho with h | h
            · exact absurd h hoc
            rcases List.mem_cons.mp h with h | h
            · exact absurd h hod
            exact h
          exact (h3 (f o) (by
            rw [obsNames_append, obsNames_map]
            exact List.mem_append_left _ (List.mem_map_of_mem hoB))).trans (by simp [hoc, hod])
      · let Lf : CompactForest Y :=
          .cons (CompactTree.twig (f c)) (.cons (CompactTree.twig (f d)) .nil)
        refine (integral_congr_ae
          (g := fun l : ForestOutcome (Configuration D.N) (forestShapeOf Lf).1 =>
            canon D ω B (fun w => H (fun o => if o = c then l.1 else if o = d then l.2.1 else w o)))
          (Filter.Eventually.of_forall fun l => ?_)).trans ?_
        · refine ih _ rfl hndR
            (fun w => H (fun o => if o = c then l.1 else if o = d then l.2.1 else w o)) ?_
          intro w w' hw
          apply hH
          intro o ho
          rw [obsNames_cons] at ho
          by_cases hoc : o = c
          · simp [hoc]; rfl
          by_cases hod : o = d
          · simp [hod]
          rcases List.mem_cons.mp ho with h | h
          · exact absurd h hoc
          rcases List.mem_cons.mp h with h | h
          · exact absurd h hod
          simp [hoc, hod, hw o h]
        · rfl

private theorem namedEvalBridge {Z : Type} (D : Trial) (ht : 0 < D.ρ) (T : CompactTree Z)
    (ho : T.orderedForks) (M : Finset Z) {x y : Z} (hx : x ∈ M) (hy : y ∈ M)
    (F : SKSharp.Path.PairSpin D → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => F (w x,w y)) =
      namedTrialEndpoint D ht M (fun a => F (readAssignment a x,readAssignment a y)) T := by
  unfold CompactTree.namedEval namedTrialEndpoint endpointValue
  dsimp only
  rw [CompactShape.clip_eq _ _ _ (Sites.forward 0 T (Deletion.from_strict ho)), mapClocks_id]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hx, read_mem _ hy]

private theorem jointExpectPair {n j : ℕ} (D : Trial) (hn : 0 < n) (hN : D.N = n+1)
    (ht : D.ρ ∈ Set.Ioo (0:ℝ) 1) (hc : WeakClock D)
    (hν : ∀ q, freeMeasure D {q} = 0)
    (T : CompactTree (Name (SKSharp.JointName j))) (ho : T.orderedForks) (hd : T.labels.Nodup)
    (a b : SKSharp.JointName j) (hab : a ≠ b)
    (ha : (Sum.inl a : Name (SKSharp.JointName j)) ∈ T.labels)
    (hb : (Sum.inl b : Name (SKSharp.JointName j)) ∈ T.labels)
    (hs : ¬ T.shareLeaf (Sum.inl a) (Sum.inl b)) (F : SKSharp.Path.PairSpin D → ℝ) :
    SKSharp.jointExpect D ht.1 T (fun v => F (v a,v b)) =
      ∫ ω, F ω.2 ∂replicaLaw D (T.sharedLevel (Sum.inl a) (Sum.inl b)) := by
  have hp := trialNamedEndpoint_pair D hn hN ht hc hν T ho hd
    (Sum.inl_injective.ne hab) ha hb hs F
  dsimp only at hp
  exact (namedEvalBridge D ht.1 T ho _ (by simp) (by simp) F).trans hp

private theorem jointDomain_le_of_lt {D : Trial} {j : ℕ} {x : SKSharp.JointTimes j}
    (h : x ∈ SKSharp.jointDomain D j (· < ·)) : x ∈ SKSharp.jointDomain D j (· ≤ ·) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.imp fun hab => hab.le, h2⟩

public theorem Restrict : SKSharp.Low.RestrictStatement := by
  intro hShared hGeo hCharts P
  have hG := hGeo P
  have hC := hCharts P
  unfold SKSharp.Low.Along at hG hC ⊢
  rcases hG with ⟨C,hG⟩
  refine (hG.and hC).mono ?_
  intro b hb
  refine (hb.1.and hb.2).mono ?_
  intro n hn X hbX hnX
  have charts := hn.2 X hbX hnX
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; omega
  have hν := (hShared.norm.1 X.D (X.n - 1) hn hN X.ht X.hc X.mass).2.2.1
  intro s hs e x hx
  have hdep : SKSharp.Low.depth s ≤ X.d := hs
  have hJ := charts.strict s hdep e x hx
  have hS := hShared.expand.2.2.2.1 X.D (X.n - 1) hn hN X.ht X.hc X.mass
    s.length 3 (Finset.range 4) (by norm_num) (by simp) (X.times s e x) hJ
    (fun _ => 0) (X.atSize (X.n - 1 + 1) s x) (X.test s x)
    (charts.cast s x).1 (charts.cast s x).2 (charts.ignore s x)
  have Tord := hS.1
  have Tlabels := hS.2.2.1
  have Tnd : (SKSharp.jointTree (X.times s e x)).labels.Nodup := by
    rw [Tlabels]
    exact (Heat.Sites.emptyNames _).nodup
  refine ⟨?_, ?_⟩
  · intro i k
    have hiA : (Sum.inl (some i,false) : Name (SKSharp.JointName s.length)) ∈
        (SKSharp.jointTree (X.times s e x)).labels := by
      rw [Tlabels]; exact active_original ∅ _
    have hiB : (Sum.inl (some i,true) : Name (SKSharp.JointName s.length)) ∈
        (SKSharp.jointTree (X.times s e x)).labels := by
      rw [Tlabels]; exact active_original ∅ _
    have hne : ((some i,false) : SKSharp.JointName s.length) ≠ (some i,true) := by simp
    have hp := jointExpectPair X.D hn hN X.ht X.hc hν
      (SKSharp.jointTree (X.times s e x)) Tord Tnd
      (some i,false) (some i,true) hne hiA hiB
      (jointNoShare (X.times s e x) _ _ (Sum.inl_injective.ne hne))
      (fun p => |(overlap X.D.N p.1 p.2 - expectedSelfOverlap X.D (X.past s x i)) /
        X.widths s i|^k)
    have hcut : (SKSharp.jointTree (X.times s e x)).sharedLevel
        (Sum.inl (some i,false)) (Sum.inl (some i,true)) = X.past s x i :=
      jointCutShare (X.times s e x) Tnd i
    rw [hcut] at hp
    simpa [SKSharp.Low.Sample.charge, SKSharp.Path.replicaMoment] using hp
  · intro a t h k
    subst h
    have hle : t.length ≤ (a ++ t).length := by simp only [List.length_append]; omega
    have hdt : SKSharp.Low.depth t ≤ X.d := by
      have : SKSharp.Low.depth t ≤ SKSharp.Low.depth (a ++ t) := by
        unfold SKSharp.Low.depth
        simp only [List.length_append]
        omega
      exact this.trans hdep
    have hJt := charts.strict t hdt false x hx
    have h2N : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
    have hSR := hShared.expand.2.2.1
    have hig : ∀ z z' : SKSharp.JointName t.length → Configuration X.D.N,
        (∀ (i : Fin t.length) (b : Bool), z (some i, b) = z' (some i, b)) →
        X.test t x z = X.test t x z' := by
      intro z z' hz
      refine charts.ignore t x z z' (fun o h1 h2 => ?_)
      obtain ⟨_ | i, b⟩ := o
      · cases b <;> simp at h1 h2
      · exact hz i b
    have hL := hSR X.D X.ht h2N X.hc X.mass (a ++ t).length (X.times (a ++ t) e x)
      (jointDomain_le_of_lt hJ)
      (fun w => |X.test t x (fun o => w (o.1.map (Fin.castLE hle), o.2))|^k)
      (fun z z' hz => by
        dsimp only
        rw [hig (fun o => z (o.1.map (Fin.castLE hle), o.2))
          (fun o => z' (o.1.map (Fin.castLE hle), o.2))
          (fun i b => hz _ (by simp) (by simp))])
    have hR := hSR X.D X.ht h2N X.hc X.mass t.length (X.times t false x)
      (jointDomain_le_of_lt hJt) (fun w => |X.test t x w|^k)
      (fun z z' hz => by
        dsimp only
        rw [charts.ignore t x z z' hz])
    refine hL.2.1.trans (Eq.trans ?_ hR.2.1.symm)
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    let Ht : (Name (SKSharp.JointName t.length) → Configuration X.D.N) → ℝ :=
      fun r => |X.test t x (fun o => r (Sum.inl o))|^k
    have hHt : ∀ r r', (∀ o ∈ obsNames (SKSharp.jointPast (X.past t x)), r o = r' o) →
        Ht r = Ht r' := by
      intro r r' hr
      show |X.test t x (fun o => r (Sum.inl o))|^k = |X.test t x (fun o => r' (Sum.inl o))|^k
      rw [hig (fun o => r (Sum.inl o)) (fun o => r' (Sum.inl o))
        (fun i b => hr _ (mem_obsNames_jointPast _ i b))]
    have hndS : (obsNames (SKSharp.jointPast (X.past (a ++ t) x))).Nodup :=
      (List.nodup_append.mp (jointNodup (X.times (a ++ t) e x) Tnd)).1
    have hB : SKSharp.jointPast (X.past (a ++ t) x) =
        mapObservations (prefixLabel hle) (SKSharp.jointPast (X.past t x)) ++
          (SKSharp.jointPast (X.past (a ++ t) x)).drop t.length := by
      calc SKSharp.jointPast (X.past (a ++ t) x)
          = (SKSharp.jointPast (X.past (a ++ t) x)).take t.length ++
              (SKSharp.jointPast (X.past (a ++ t) x)).drop t.length :=
            (List.take_append_drop _ _).symm
        _ = _ := by rw [jointPast_take]
    have hBt : SKSharp.jointPast (X.past t x) =
        mapObservations id (SKSharp.jointPast (X.past t x)) ++ [] := by
      rw [mapObservations_id, List.append_nil]
    have hndT : (obsNames (SKSharp.jointPast (X.past t x))).Nodup := by
      have h1 := hndS
      rw [hB, obsNames_append, obsNames_map] at h1
      exact (List.nodup_append.mp h1).1.of_map _
    have e1 := canon_eq X.D ω (prefixLabel hle) _ _ _ hB hndS Ht hHt
    have e2 := canon_eq X.D ω id [] _ _ hBt hndT Ht hHt
    exact e1.trans e2.symm

end SKSharp.Lower.Proofs
