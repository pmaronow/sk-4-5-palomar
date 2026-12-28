module
public import SX.Long.Statements.ExteriorTwig

namespace SKSharp.Long.Proofs

open SKSharp.Long.Exterior
open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open SKSharp.Thermal
open scoped InnerProductSpace
open scoped Classical
open Heat Heat.Sites Heat.Placement Heat.MarkedNames Heat.CompactShape Heat.Cubic Cavity UpperFlank LongTwig

private def spineOf (q : Level) (u : Choice) (U : Tree) : Spine X :=
  .fork q (.cons (if u.1 then CompactTree.twig (.inl (side false)) else U)
    (.cons (if u.1 then U else CompactTree.twig (.inl (side true))) .nil)) .hole .nil

private def armsOf (u : Choice) (V W : Tree) : Fin 2 → Tree :=
  ![if u.2.1 then W else V, if u.2.1 then V else W]

private theorem pack_eq (p q : Level) (u : Choice) (U V W : Tree) :
    pack p q u U V W = physicalFork (spineOf q u U) p (armsOf u V W) := rfl

private theorem cut_eq (q : Level) (u : Choice) (U : Tree) : (spineOf q u U).cut 0 = q := rfl

private theorem leafKernel (D : Trial) (q : Level) (A : Multiset X) :
    exteriorTreeKernel D q (.leaf A) () = exteriorTreeKernel D q (.leaf (X := Unit) 0) () := by
  simp only [exteriorTreeKernel, trialTreeKernel]

set_option maxHeartbeats 1000000 in
private theorem weak_active {O : Type} (D : Trial) (ht : 0 < D.ρ) {S : Spine (Name O)} {k : ℕ}
    {T : Fin k → CompactTree (Name O)} {p p' : Level} {i j : ℕ} {r s : Fin k} (hpp : p ≤ p')
    (hS : S.ordered 0) (hcut : S.cut 0 ≤ p)
    (hT : ∀ m, clockOrdered p (shapeOf (T m)).1 (shapeOf (T m)).2)
    (hT' : ∀ m, clockOrdered p' (shapeOf (T m)).1 (shapeOf (T m)).2)
    (hclock : ∀ q ∈ ({p,p'} : Finset Level),
      clockOrdered 0 (shapeOf (physicalFork S q T)).1 (shapeOf (physicalFork S q T)).2)
    (hn : (physicalFork S p T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    (hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S p T).labels ∧
      markRight m∈(physicalFork S p T).labels)
    (hc : Compatible T {i,j} markLeft markRight) (h : TwoUsed T markLeft markRight i j r s) :
    productMoment D ht G {i,j} (physicalFork S p' T) - productMoment D ht G {i,j} (physicalFork S p T) =
      twoValue D (sitePairPayoff D (physicalFork S p T)) (G ∘ old) S T markLeft markRight i j r s p p' := by
  have hSame := compatible_payoff D hn hA hc p'
  have eij : @insert ℕ (Finset ℕ) (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a=b))) i {j}
      = ({i,j}:Finset ℕ) := by
    ext m
    simp
  let E := S.labels.toFinset
  have hG' (u v : Name O → Configuration D.N) (hu : ∀ z∈E,u z=v z) :
      (G ∘ old) u = (G ∘ old) v := hG u v (fun x hx => hu x (Multiset.mem_toFinset.mpr hx))
  have he := forkPairValue_active D ht S hS hcut hpp T hT hT' hn hclock i j markLeft
    markRight (sitePairPayoff D (physicalFork S p T)) (G ∘ old) E hG'
    (fun _ hz => Multiset.mem_toFinset.mp hz) (by rw [eij]; exact hA) (by rw [eij]; exact hc) h
  dsimp only at he
  rw [eij] at he
  refine Eq.trans ?_ he
  apply congrArg (· - productMoment D ht G {i,j} (physicalFork S p T))
  unfold productMoment forkPairValue
  congr 1
  funext z
  apply congrArg (G (old z)*·)
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [hSame m hm]
  rfl

set_option maxHeartbeats 1000000 in
private theorem weak_exterior {O : Type} (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {S : Spine (Name O)} {k : ℕ} {T : Fin k → CompactTree (Name O)} {q p : Level} (hqp : q ≤ p)
    (hS : S.ordered 0) (hcut : S.cut 0 ≤ q)
    (hT : ∀ m, clockOrdered q (shapeOf (T m)).1 (shapeOf (T m)).2)
    (hT' : ∀ m, clockOrdered p (shapeOf (T m)).1 (shapeOf (T m)).2)
    (hclock : ∀ a ∈ ({q,p} : Finset Level),
      clockOrdered 0 (shapeOf (physicalFork S a T)).1 (shapeOf (physicalFork S a T)).2)
    (ho' : (physicalFork S p T).orderedForks)
    (hn : (physicalFork S q T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    {L : ℝ} (hL : ∀ ζ, |G ζ| ≤ L)
    {i j : ℕ} {r s : Fin k} (hrs : r ≠ s)
    {x y : Name O} (he : OutsideOne S T i r x) (hl : OutsideOne S T j s y) :
    productMoment D hρ G {i,j} (physicalFork S p T) - productMoment D hρ G {i,j} (physicalFork S q T) =
      exteriorBothIncrement D S x y q p (fun ζ => G (old (sideSpin D S ζ))) := by
  have hI := he.evidence hn
  have hJ := hl.evidence hn
  have hUsed : TwoUsed T markLeft markRight i j r s := ⟨hI.1,hJ.1,hrs⟩
  have hC : Compatible T {i,j} markLeft markRight := by
    intro m hm t ht
    rcases Finset.mem_insert.mp hm with rfl|hm
    · obtain rfl := Option.some.inj (ht.symm.trans hI.1)
      exact ⟨hI.2.1,hI.2.2.1⟩
    · obtain rfl := Finset.mem_singleton.mp hm
      obtain rfl := Option.some.inj (ht.symm.trans hJ.1)
      exact ⟨hJ.2.1,hJ.2.2.1⟩
  have hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S q T).labels ∧
      markRight m∈(physicalFork S q T).labels := by
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl|hm
    · exact hI.2.2.2
    · obtain rfl := Finset.mem_singleton.mp hm
      exact hJ.2.2.2
  rw [weak_active D hρ hqp hS hcut hT hT' hclock hn G hG hA hC hUsed]
  exact twoValue_eq_exteriorBothIncrement D hN hρ S T _ (G ∘ old)
    markLeft markRight i j r s q p x y (fun ζ => hL (old (sideSpin D S ζ)))
    (he.armDelta D hN hρ hqp ho' hn) (hl.armDelta D hN hρ hqp ho' hn)

private theorem zero_le_level (q : Level) : (0 : Level) ≤ q := q.property.1

private theorem ordered_U {q : Level} {U : Tree} (ho : U.orderedForks) (hb : Before q U) :
    Deletion.Ordered q U := by
  cases U with
  | leaf A => trivial
  | fork r cs => exact ⟨(hb r cs rfl).le, (Deletion.from_strict ho).2⟩

private theorem pack_weak (a q : Level) (u : Choice) (f : Panel) (U : Tree) (hqa : q ≤ a)
    (hU : Deletion.Ordered q U) :
    Deletion.Ordered 0 (pack a q u U (Exterior.leaf (hName u) (xMate f u))
      (Exterior.leaf (kName u) (yMate f u))) := by
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h <;> simp only [pack, Bool.false_eq_true, ↓reduceIte] <;>
  first
    | exact ⟨zero_le_level q, hU, trivial, ⟨hqa, trivial, trivial, trivial⟩, trivial⟩
    | exact ⟨zero_le_level q, trivial, hU, ⟨hqa, trivial, trivial, trivial⟩, trivial⟩

private theorem pack_strict (p q : Level) (u : Choice) (f : Panel) (U : Tree) (hqp : q < p)
    (ho : U.orderedForks) (hb : Before q U) :
    (pack p q u U (Exterior.leaf (hName u) (xMate f u))
      (Exterior.leaf (kName u) (yMate f u))).orderedForks := by
  obtain ⟨c, h, e, g⟩ := u
  have hP : ∀ (A B : Tree), (∀ r cs, A ≠ .fork r cs) → (∀ r cs, B ≠ .fork r cs) →
      A.orderedForks → B.orderedForks →
      CompactTree.orderedForest q (.cons (.fork p (.cons A (.cons B .nil))) .nil) := by
    intro A B hA hB oA oB
    exact ⟨fun r cs h => by cases h; exact hqp,
      ⟨fun r cs h => absurd h (hA r cs), oA, fun r cs h => absurd h (hB r cs), oB, trivial⟩, trivial⟩
  have hl : ∀ x y : X, ∀ r cs, Exterior.leaf x y ≠ .fork r cs := fun _ _ _ _ h => by cases h
  have ht : ∀ x : X, ∀ r cs, CompactTree.twig x ≠ .fork r cs := fun _ _ _ h => by cases h
  cases c <;> cases h <;> simp only [pack, Bool.false_eq_true, ↓reduceIte] <;>
  first
    | exact ⟨hb, ho, fun r cs h => absurd h (ht _ r cs), trivial, hP _ _ (hl _ _) (hl _ _) trivial trivial⟩
    | exact ⟨fun r cs h => absurd h (ht _ r cs), trivial, hb, ho, hP _ _ (hl _ _) (hl _ _) trivial trivial⟩

private abbrev V0 (f : Panel) (u : Choice) : Tree := Exterior.leaf (hName u) (xMate f u)
private abbrev W0 (f : Panel) (u : Choice) : Tree := Exterior.leaf (kName u) (yMate f u)

private theorem pack_nodup (a q : Level) (u : Choice) (f : Panel) (U : Tree)
    (hl : U.labels = (cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)) :
    (physicalFork (spineOf q u U) a (armsOf u (V0 f u) (W0 f u))).labels.Nodup := by
  have hij := f.ne
  rw [Spine.plug_labels]
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases h <;> cases e <;> cases g <;>
    simp [spineOf, armsOf, Spine.labels, CompactTree.labels, CompactTree.forestLabels, hl,
      CompactTree.twig, Exterior.leaf, cName, xName, yName, hName, kName, xMate, yMate, mark,
      side, current, indexedForest, hij, Ne.symm hij]

private theorem side_mem (q : Level) (u : Choice) (f : Panel) (U : Tree)
    (hl : U.labels = (cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)) (b : Bool) :
    (.inl (side b) : X) ∈ (spineOf q u U).labels := by
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases b <;>
    simp [spineOf, Spine.labels, CompactTree.labels, CompactTree.forestLabels, hl,
      CompactTree.twig, cName]

private theorem outside_x (q : Level) (u : Choice) (f : Panel) (U : Tree)
    (hl : U.labels = (cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)) :
    OutsideOne (spineOf q u U) (armsOf u (V0 f u) (W0 f u)) f.i (if u.2.1 then 1 else 0)
      (xName f u) := by
  obtain ⟨c, h, e, g⟩ := u
  constructor
  · cases c <;> simp [spineOf, Spine.labels, CompactTree.labels, CompactTree.forestLabels, hl,
      CompactTree.twig]
  · cases h <;> cases e <;>
      simp [armsOf, CompactTree.labels, Exterior.leaf, xName, xMate, markLeft, markRight]

private theorem outside_y (q : Level) (u : Choice) (f : Panel) (U : Tree)
    (hl : U.labels = (cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)) :
    OutsideOne (spineOf q u U) (armsOf u (V0 f u) (W0 f u)) f.j (if u.2.1 then 0 else 1)
      (yName f u) := by
  obtain ⟨c, h, e, g⟩ := u
  constructor
  · cases c <;> simp [spineOf, Spine.labels, CompactTree.labels, CompactTree.forestLabels, hl,
      CompactTree.twig]
  · cases h <;> cases g <;>
      simp [armsOf, CompactTree.labels, Exterior.leaf, yName, yMate, markLeft, markRight]

private theorem arms_ordered (a : Level) (u : Choice) (f : Panel) (m : Fin 2) :
    clockOrdered a (shapeOf (armsOf u (V0 f u) (W0 f u) m)).1
      (shapeOf (armsOf u (V0 f u) (W0 f u) m)).2 := by
  obtain ⟨c, h, e, g⟩ := u
  fin_cases m <;> cases h <;> exact trivial

private theorem step1 (d : Row) (t : ℝ) (hd : Data d t) (f : Panel) (u : Choice) (z : LongList)
    (hz : Good d z) (U : Tree) (hU : Legal f u z.2 U) :
    collapsed d f u z U - collapsed d f u (diag z) U =
      exteriorBothIncrement d.D (spineOf z.2 u U) (xName f u) (yName f u) z.2 z.1
        (fun ζ => LongTwig.seed d.D d.H z.2 (old (sideSpin d.D (spineOf z.2 u U) ζ))) := by
  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have hH : 0 ≤ d.H := le_of_lt hd.scale.pos.2.2.1
  have hqp : z.2 < z.1 := hz.1.2.1
  have hUo : Deletion.Ordered z.2 U := ordered_U hU.1 hU.2.1
  have hl := hU.2.2.2
  have hclock : ∀ a ∈ ({z.2, z.1} : Finset Level),
      clockOrdered 0 (shapeOf (physicalFork (spineOf z.2 u U) a (armsOf u (V0 f u) (W0 f u)))).1
        (shapeOf (physicalFork (spineOf z.2 u U) a (armsOf u (V0 f u) (W0 f u)))).2 := by
    intro a ha
    have hqa : z.2 ≤ a := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact le_rfl
      · rw [Finset.mem_singleton.mp ha]
        exact hqp.le
    exact Sites.forward 0 _ (pack_weak a z.2 u f U hqa hUo)
  have hG : SideTest d.D (spineOf z.2 u U) (LongTwig.seed d.D d.H z.2) := by
    intro v w hvw
    simp only [LongTwig.seed, old]
    rw [hvw _ (side_mem z.2 u f U hl false), hvw _ (side_mem z.2 u f U hl true)]
  have hrs : (if u.2.1 then 1 else 0 : Fin 2) ≠ (if u.2.1 then 0 else 1) := by
    cases u.2.1 <;> decide
  have h := weak_exterior d.D hN d.ht.1 (S := spineOf z.2 u U) (T := armsOf u (V0 f u) (W0 f u))
    hqp.le ⟨zero_le_level _, trivial⟩ le_rfl (arms_ordered z.2 u f) (arms_ordered z.1 u f) hclock
    (pack_strict z.1 z.2 u f U hqp hU.1 hU.2.1) (pack_nodup z.2 z.2 u f U hl)
    (LongTwig.seed d.D d.H z.2) hG (L := 2*d.H) (fun ζ => centeredPairClipAt_bound d.D hH z.2 _ _)
    (i := f.i) (j := f.j) hrs (outside_x z.2 u f U hl) (outside_y z.2 u f U hl)
  exact h

private theorem path_nil (D : Trial) (q : Level) (ω : Sample D) :
    trialPathForest D q (.nil : CompactForestShape X) () ω = Measure.dirac () := by
  rw [trialPathForest, Kernel.comap_apply, trialForestKernel, Kernel.const_apply]

private theorem side_kernel_false (D : Trial) (q : Level) (U : Tree) (ω : Sample D) :
    Spine.trialSideKernel D (.fork q (.cons U (.cons (CompactTree.twig (.inl (side true))) .nil))
      .hole .nil) ω =
    ((exteriorTreeKernel D q (shapeOf U).1 (shapeOf U).2 ω).prod
      ((exteriorTreeKernel D q (.leaf (X := X) ((Sum.inl (side true) : X) ::ₘ 0)) () ω).prod
        (Measure.dirac ()))).prod ((Measure.dirac ()).prod (Measure.dirac ())) := by
  let _ := trialPathForest_markov D q (.cons (shapeOf U).1 (.cons (.leaf ((Sum.inl (side true) : X) ::ₘ 0)) .nil))
    ((shapeOf U).2, ((), ()))
  let _ := trialPathForest_markov D q (.cons (.leaf ((Sum.inl (side true) : X) ::ₘ 0)) .nil) ((), ())
  let _ := trialPathForest_markov D q (.nil : CompactForestShape X) ()
  let _ := exteriorTreeKernel_markov D q (shapeOf U).1 (shapeOf U).2
  let _ := exteriorTreeKernel_markov D q (.leaf (X := X) ((Sum.inl (side true) : X) ::ₘ 0)) ()
  change ((trialPathForest D q (.cons (shapeOf U).1 (.cons (.leaf ((Sum.inl (side true) : X) ::ₘ 0)) .nil))
    ((shapeOf U).2, ((), ())) ×ₖ (trialPathForest D q (.nil : CompactForestShape X) () ×ₖ
      Kernel.const (Sample D) (Measure.dirac ()))) ω) = _
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, exteriorTreeKernel_cons,
    Kernel.prod_apply, exteriorTreeKernel_cons, Kernel.prod_apply, path_nil]

private theorem side_kernel_true (D : Trial) (q : Level) (U : Tree) (ω : Sample D) :
    Spine.trialSideKernel D (.fork q (.cons (CompactTree.twig (.inl (side false))) (.cons U .nil))
      .hole .nil) ω =
    ((exteriorTreeKernel D q (.leaf (X := X) ((Sum.inl (side false) : X) ::ₘ 0)) () ω).prod
      ((exteriorTreeKernel D q (shapeOf U).1 (shapeOf U).2 ω).prod
        (Measure.dirac ()))).prod ((Measure.dirac ()).prod (Measure.dirac ())) := by
  let _ := trialPathForest_markov D q (.cons (.leaf ((Sum.inl (side false) : X) ::ₘ 0))
    (.cons (shapeOf U).1 .nil)) ((), ((shapeOf U).2, ()))
  let _ := trialPathForest_markov D q (.cons (shapeOf U).1 .nil) ((shapeOf U).2, ())
  let _ := trialPathForest_markov D q (.nil : CompactForestShape X) ()
  let _ := exteriorTreeKernel_markov D q (shapeOf U).1 (shapeOf U).2
  let _ := exteriorTreeKernel_markov D q (.leaf (X := X) ((Sum.inl (side false) : X) ::ₘ 0)) ()
  change ((trialPathForest D q (.cons (.leaf ((Sum.inl (side false) : X) ::ₘ 0))
    (.cons (shapeOf U).1 .nil)) ((), ((shapeOf U).2, ())) ×ₖ
      (trialPathForest D q (.nil : CompactForestShape X) () ×ₖ
      Kernel.const (Sample D) (Measure.dirac ()))) ω) = _
  rw [Kernel.prod_apply, Kernel.prod_apply, Kernel.const_apply, exteriorTreeKernel_cons,
    Kernel.prod_apply, exteriorTreeKernel_cons, Kernel.prod_apply, path_nil]

private theorem int_shape {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [Finite α]
    [Finite β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (Ψ : (α × (β × Unit)) × (Unit × Unit) → ℝ) :
    ∫ ζ, Ψ ζ ∂((μ.prod (ν.prod (Measure.dirac ()))).prod
      ((Measure.dirac ()).prod (Measure.dirac ()))) =
      ∫ a, ∫ b, Ψ ((a, (b, ())), ((), ())) ∂ν ∂μ := by
  rw [integral_prod _ Integrable.of_finite]
  simp only [Measure.dirac_prod_dirac, integral_dirac]
  rw [integral_prod _ Integrable.of_finite]
  refine integral_congr_ae (.of_forall fun a => ?_)
  dsimp only
  rw [integral_prod _ Integrable.of_finite]
  simp only [integral_dirac]

private theorem shape_labels (U : Tree) : shapeLabels (shapeOf U).1 = U.labels := by
  rw [← labels_realize (shapeOf U).1 (shapeOf U).2, realize_shapeOf]

private theorem side_count {S : Spine X} (hn : S.labels.Nodup) (n : X) :
    (shapeLabels (.fork S.sideShape : CompactShape X)).count n ≤ 1 := by
  change (forestShapeLabels S.sideShape).count n ≤ 1
  rw [Spine.sideShape_labels]
  exact Multiset.nodup_iff_count_le_one.mp hn n

private theorem read_false (D : Trial) (q : Level) (U : Tree) (h e g : Bool)
    (hn : (spineOf q (false, h, e, g) U).labels.Nodup) (hUn : U.labels.Nodup)
    (o : Outcome (Configuration D.N) (shapeOf U).1) (s : Configuration D.N) :
    (∀ n ∈ U.labels, sideSpin D (spineOf q (false, h, e, g) U) ((o, (s, ())), ((), ())) n =
      readName (shapeOf U).1 o n) ∧
    sideSpin D (spineOf q (false, h, e, g) U) ((o, (s, ())), ((), ())) (.inl (side true)) = s := by
  constructor
  · intro n hnU
    have hTU : (shapeLabels (shapeOf U).1).count n ≤ 1 := by
      rw [shape_labels]
      exact Multiset.nodup_iff_count_le_one.mp hUn n
    obtain ⟨s', hs'⟩ := occurs_exists n (shapeOf U).1 o (by rw [shape_labels]; exact hnU)
    rw [readName_of_occurs _ _ n (by convert hTU) hs']
    exact readName_of_occurs _ _ n (by convert side_count hn n) (Or.inl (Or.inl hs'))
  · exact readName_of_occurs _ _ _ (by convert side_count hn _)
      (Or.inl (Or.inr (Or.inl ⟨Multiset.mem_cons_self _ _, rfl⟩)))

private theorem read_true (D : Trial) (q : Level) (U : Tree) (h e g : Bool)
    (hn : (spineOf q (true, h, e, g) U).labels.Nodup) (hUn : U.labels.Nodup)
    (o : Outcome (Configuration D.N) (shapeOf U).1) (s : Configuration D.N) :
    (∀ n ∈ U.labels, sideSpin D (spineOf q (true, h, e, g) U) ((s, (o, ())), ((), ())) n =
      readName (shapeOf U).1 o n) ∧
    sideSpin D (spineOf q (true, h, e, g) U) ((s, (o, ())), ((), ())) (.inl (side false)) = s := by
  constructor
  · intro n hnU
    have hTU : (shapeLabels (shapeOf U).1).count n ≤ 1 := by
      rw [shape_labels]
      exact Multiset.nodup_iff_count_le_one.mp hUn n
    obtain ⟨s', hs'⟩ := occurs_exists n (shapeOf U).1 o (by rw [shape_labels]; exact hnU)
    rw [readName_of_occurs _ _ n (by convert hTU) hs']
    exact readName_of_occurs _ _ n (by convert side_count hn n) (Or.inl (Or.inr (Or.inl hs')))
  · exact readName_of_occurs _ _ _ (by convert side_count hn _)
      (Or.inl (Or.inl ⟨Multiset.mem_cons_self _ _, rfl⟩))

private theorem cpc_symm (D : Trial) (H : ℝ) (q : Level) (σ τ : Configuration D.N) :
    centeredPairClipAt D H q σ τ = centeredPairClipAt D H q τ σ := by
  have h : overlap D.N σ τ = overlap D.N τ σ := by
    simp only [overlap]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  unfold centeredPairClipAt
  rw [h]

private theorem U_mem (u : Choice) (f : Panel) (U : Tree)
    (hl : U.labels = (cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)) :
    cName u ∈ U.labels ∧ xName f u ∈ U.labels ∧ yName f u ∈ U.labels := by
  rw [hl]
  simp

private theorem cpc_meas0 (D : Trial) (H : ℝ) (q : Level) :
    Measurable (fun w : Configuration D.N × Configuration D.N =>
      centeredPairClipAt D H q w.1 w.2) := measurable_of_finite _

private theorem pair_meas (D : Trial) :
    Measurable (fun z : (Sample D × Configuration D.N) × Configuration D.N => (z.1.2, z.2)) :=
  measurable_fst.snd.prodMk measurable_snd

private theorem cpc_meas (D : Trial) (H : ℝ) (q : Level) :
    Measurable ((fun w : Configuration D.N × Configuration D.N =>
      centeredPairClipAt D H q w.1 w.2) ∘
        (fun z : (Sample D × Configuration D.N) × Configuration D.N => (z.1.2, z.2))) :=
  (cpc_meas0 D H q).comp (pair_meas D)

private noncomputable def Jf (D : Trial) (H : ℝ) (q p : Level) (S : Spine X) (x y : X)
    (w : Sample D × Spine.SideOutcome D.N S) : ℝ :=
  LongTwig.seed D H q (old (sideSpin D S w.2)) *
    (⟪continuingIncrement D q p w.1, Path.unitSpin D (sideSpin D S w.2 x)⟫_ℝ *
      ⟪continuingIncrement D q p w.1, Path.unitSpin D (sideSpin D S w.2 y)⟫_ℝ)

private noncomputable def Ff (D : Trial) (H : ℝ) (q p : Level) (T : CompactShape X) (o x y : X)
    (z : Sample D × (Outcome (Configuration D.N) T × Configuration D.N)) : ℝ :=
  centeredPairClipAt D H q (readName T z.2.1 o) z.2.2 *
    ⟪continuingIncrement D q p z.1, Path.unitSpin D (readName T z.2.1 x)⟫_ℝ *
    ⟪continuingIncrement D q p z.1, Path.unitSpin D (readName T z.2.1 y)⟫_ℝ

private theorem inc_meas (D : Trial) (q p : Level) :
    Measurable (continuingIncrement D q p) :=
  (raw_mean_measurable D p).sub (raw_mean_measurable D q)

private theorem inc_bound (D : Trial) (q p : Level) (ω : Sample D) (σ : Configuration D.N) :
    |⟪continuingIncrement D q p ω, Path.unitSpin D σ⟫_ℝ| ≤ 2 :=
  (abs_real_inner_le_norm _ _).trans (by
    rw [Path.unitSpin_norm, mul_one]
    exact (norm_sub_le _ _).trans ((add_le_add (Path.meanNorm D p ω)
      (Path.meanNorm D q ω)).trans_eq (by norm_num)))

set_option maxHeartbeats 1000000 in
private theorem left_eq (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q p : Level) {H : ℝ}
    (hH : 0 ≤ H) (S : Spine X) (x y : X) :
    exteriorBothIncrement D S x y q p (fun ζ => LongTwig.seed D H q (old (sideSpin D S ζ))) =
      ∫ ω, ∫ ζ, Jf D H q p S x y (ω, ζ) ∂(Spine.trialSideKernel D S ω) ∂physicalLaw D := by
  let _ := forestOutcomeSingleton (S := Configuration D.N) S.sideShape
  let _ := Spine.trialSideKernel_markov D S
  let G : Spine.SideOutcome D.N S → ℝ := fun ζ => LongTwig.seed D H q (old (sideSpin D S ζ))
  have hG : MemLp (fun w : ExteriorSideSample D S => G w.2) ⊤ (exteriorSideLaw D S) :=
    MemLp.of_bound ((measurable_of_finite G).comp measurable_snd).aestronglyMeasurable (2*H)
      (.of_forall fun w => (Real.norm_eq_abs _).trans_le (centeredPairClipAt_bound D hH q _ _))
  have hJ := (Delay.bounded_mul hG (Delay.bounded_mul (exteriorIncrement_memLp D hN hρ S
    x q p) (exteriorIncrement_memLp D hN hρ S y q p))).integrable le_top
  have hm (j : X) : Measurable (fun w : Sample D × Spine.SideOutcome D.N S =>
      ⟪continuingIncrement D q p w.1, Path.unitSpin D (sideSpin D S w.2 j)⟫_ℝ) :=
    ((inc_meas D q p).comp measurable_fst).inner ((measurable_of_finite
      (fun ζ : Spine.SideOutcome D.N S => Path.unitSpin D (sideSpin D S ζ j))).comp measurable_snd)
  have hJm : Measurable (Jf D H q p S x y) :=
    ((measurable_of_finite G).comp measurable_snd).mul ((hm x).mul (hm y))
  have hInner : Measurable (fun ω => ∫ ζ, Jf D H q p S x y (ω, ζ) ∂(Spine.trialSideKernel D S ω)) :=
    (hJm.stronglyMeasurable.integral_kernel_prod_right' (κ := Spine.trialSideKernel D S)).measurable
  unfold exteriorBothIncrement
  rw [exteriorSideLaw, Measure.integral_compProd hJ, ← Thermal.integralCompletion (physicalLaw D) hInner]
  rfl

set_option maxHeartbeats 1000000 in
private theorem right_eq (D : Trial) (q p : Level) {H : ℝ} (hH : 0 ≤ H)
    (T : CompactShape X) (t : clocks T) (o x y : X) :
    rawExteriorPayoff D q p T t o x y (clippedExteriorWeight D H q) =
      ∫ ω, ∫ w, Ff D H q p T o x y (ω, w)
        ∂((exteriorTreeKernel D q T t ×ₖ exteriorTreeKernel D q (.leaf (X := Unit) 0) ()) ω)
        ∂physicalLaw D := by
  let K := exteriorTreeKernel D q (.leaf (X := Unit) 0) ()
  let A := exteriorTreeKernel D q T t
  let _ : IsProbabilityMeasure (physicalLaw D) :=
    vectorMeasureSpinPathLaw_probability _ _ _ _ _
  let _ : IsMarkovKernel K := exteriorTreeKernel_markov D q _ _
  let _ : IsMarkovKernel A := exteriorTreeKernel_markov D q _ _
  let Gs : (Sample D × Configuration D.N) × Configuration D.N → ℝ :=
    fun z => centeredPairClipAt D H q z.1.2 z.2
  have hGs : Measurable Gs := cpc_meas D H q
  let _ := outcomeSingleton (S := Configuration D.N) T
  have hGb : ∀ z, |Gs z| ≤ 2*H := fun z => centeredPairClipAt_bound D hH q _ _
  rw [show clippedExteriorWeight D H q = siblingExteriorWeight D K Gs from rfl,
    rawExteriorPayoff_with_sibling D q p T t o x y K hGs (by positivity) hGb]
  have ha (j : X) : Measurable (fun z : Sample D × (Outcome (Configuration D.N) T × Configuration D.N) =>
      ⟪continuingIncrement D q p z.1, Path.unitSpin D (readName T z.2.1 j)⟫_ℝ) :=
    ((inc_meas D q p).comp measurable_fst).inner ((measurable_of_finite
      (fun s : Outcome (Configuration D.N) T => Path.unitSpin D (readName T s j))).comp
        measurable_snd.fst)
  have hF : Measurable (Ff D H q p T o x y) :=
    ((hGs.comp ((measurable_fst.prodMk ((measurable_of_finite
      (fun s : Outcome (Configuration D.N) T => readName T s o)).comp
        measurable_snd.fst)).prodMk measurable_snd.snd)).mul (ha _)).mul (ha _)
  have hFb (z) : ‖Ff D H q p T o x y z‖ ≤ 2*H*2*2 := by
    rw [Real.norm_eq_abs]
    unfold Ff
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (centeredPairClipAt_bound D hH q _ _) (inc_bound D q p _ _)
      (abs_nonneg _) (by positivity)) (inc_bound D q p _ _) (abs_nonneg _) (by positivity)
  change ∫ z, Ff D H q p T o x y z ∂(physicalLaw D ⊗ₘ (A ×ₖ K)) = _
  rw [Measure.integral_compProd (Integrable.of_bound hF.aestronglyMeasurable _ (.of_forall hFb))]

private theorem nodups (q : Level) (u : Choice) (f : Panel) (U : Tree)
    (hl : U.labels = (cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)) :
    (spineOf q u U).labels.Nodup ∧ U.labels.Nodup := by
  have hS := pack_nodup q q u f U hl
  rw [Spine.plug_labels] at hS
  refine ⟨(Multiset.nodup_add.mp hS).1, ?_⟩
  have hij := f.ne
  rw [hl]
  obtain ⟨c, h, e, g⟩ := u
  cases c <;> cases e <;> cases g <;>
    simp [cName, xName, yName, mark, side, hij]

set_option maxHeartbeats 1000000 in
private theorem inner_false (D : Trial) (q p : Level) (H : ℝ) (h e g : Bool) (f : Panel)
    (U : Tree) (hl : U.labels = (cName (false, h, e, g) ::ₘ xName f (false, h, e, g) ::ₘ
      yName f (false, h, e, g) ::ₘ 0)) (ω : Sample D) :
    ∫ ζ, Jf D H q p (spineOf q (false, h, e, g) U) (xName f (false, h, e, g))
        (yName f (false, h, e, g)) (ω, ζ) ∂(Spine.trialSideKernel D (spineOf q (false, h, e, g) U) ω) =
      ∫ w, Ff D H q p (shapeOf U).1 (cName (false, h, e, g)) (xName f (false, h, e, g))
        (yName f (false, h, e, g)) (ω, w)
        ∂((exteriorTreeKernel D q (shapeOf U).1 (shapeOf U).2 ×ₖ
          exteriorTreeKernel D q (.leaf (X := Unit) 0) ()) ω) := by
  let _ : IsMarkovKernel (exteriorTreeKernel D q (shapeOf U).1 (shapeOf U).2) :=
    exteriorTreeKernel_markov D q _ _
  let _ : IsMarkovKernel (exteriorTreeKernel D q (.leaf (X := Unit) 0) ()) :=
    exteriorTreeKernel_markov D q _ _
  let _ : IsMarkovKernel (exteriorTreeKernel D q (.leaf ((Sum.inl (side true) : X) ::ₘ 0)) ()) :=
    exteriorTreeKernel_markov D q _ _
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf U).1
  have hmem := U_mem _ f U hl
  obtain ⟨hnS, hUn⟩ := nodups q _ f U hl
  rw [Kernel.prod_apply, integral_prod _ Integrable.of_finite]
  change ∫ ζ, _ ∂(Spine.trialSideKernel D (.fork q (.cons U
      (.cons (CompactTree.twig (.inl (side true))) .nil)) .hole .nil) ω) = _
  rw [side_kernel_false]
  refine (int_shape _ _ _).trans ?_
  rw [leafKernel]
  refine integral_congr_ae (.of_forall fun o => integral_congr_ae (.of_forall fun s => ?_))
  have r := read_false D q U h e g hnS hUn o s
  simp only [Jf, Ff, LongTwig.seed, old]
  erw [r.1 _ hmem.2.1, r.1 _ hmem.2.2, r.2, r.1 _ hmem.1]
  ring

set_option maxHeartbeats 1000000 in
private theorem inner_true (D : Trial) (q p : Level) (H : ℝ) (h e g : Bool) (f : Panel)
    (U : Tree) (hl : U.labels = (cName (true, h, e, g) ::ₘ xName f (true, h, e, g) ::ₘ
      yName f (true, h, e, g) ::ₘ 0)) (ω : Sample D) :
    ∫ ζ, Jf D H q p (spineOf q (true, h, e, g) U) (xName f (true, h, e, g))
        (yName f (true, h, e, g)) (ω, ζ) ∂(Spine.trialSideKernel D (spineOf q (true, h, e, g) U) ω) =
      ∫ w, Ff D H q p (shapeOf U).1 (cName (true, h, e, g)) (xName f (true, h, e, g))
        (yName f (true, h, e, g)) (ω, w)
        ∂((exteriorTreeKernel D q (shapeOf U).1 (shapeOf U).2 ×ₖ
          exteriorTreeKernel D q (.leaf (X := Unit) 0) ()) ω) := by
  let _ : IsMarkovKernel (exteriorTreeKernel D q (shapeOf U).1 (shapeOf U).2) :=
    exteriorTreeKernel_markov D q _ _
  let _ : IsMarkovKernel (exteriorTreeKernel D q (.leaf (X := Unit) 0) ()) :=
    exteriorTreeKernel_markov D q _ _
  let _ : IsMarkovKernel (exteriorTreeKernel D q (.leaf ((Sum.inl (side false) : X) ::ₘ 0)) ()) :=
    exteriorTreeKernel_markov D q _ _
  let _ := outcomeSingleton (S := Configuration D.N) (shapeOf U).1
  have hmem := U_mem _ f U hl
  obtain ⟨hnS, hUn⟩ := nodups q _ f U hl
  rw [Kernel.prod_apply, integral_prod _ Integrable.of_finite]
  change ∫ ζ, _ ∂(Spine.trialSideKernel D (.fork q (.cons (CompactTree.twig (.inl (side false)))
      (.cons U .nil)) .hole .nil) ω) = _
  rw [side_kernel_true]
  refine (int_shape _ _ _).trans ?_
  rw [leafKernel, integral_integral_swap Integrable.of_finite]
  refine integral_congr_ae (.of_forall fun o => integral_congr_ae (.of_forall fun s => ?_))
  have r := read_true D q U h e g hnS hUn o s
  simp only [Jf, Ff, LongTwig.seed, old]
  erw [r.1 _ hmem.2.1, r.1 _ hmem.2.2, r.2, r.1 _ hmem.1]
  rw [cpc_symm]
  ring

private theorem step2 (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q p : Level) {H : ℝ}
    (hH : 0 ≤ H) (u : Choice) (f : Panel) (U : Tree)
    (hl : U.labels = (cName u ::ₘ xName f u ::ₘ yName f u ::ₘ 0)) :
    exteriorBothIncrement D (spineOf q u U) (xName f u) (yName f u) q p
        (fun ζ => LongTwig.seed D H q (old (sideSpin D (spineOf q u U) ζ))) =
      rawExteriorPayoff D q p (shapeOf U).1 (shapeOf U).2 (cName u) (xName f u) (yName f u)
        (clippedExteriorWeight D H q) := by
  rw [left_eq D hN hρ q p hH, right_eq D q p hH]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  obtain ⟨c, h, e, g⟩ := u
  cases c
  · exact inner_false D q p H h e g f U hl ω
  · exact inner_true D q p H h e g f U hl ω

private theorem names_ne (f : Panel) (u : Choice) :
    cName u ≠ xName f u ∧ cName u ≠ yName f u ∧ xName f u ≠ yName f u := by
  refine ⟨by simp [cName, xName, Heat.MarkedNames.mark], by simp [cName, yName, Heat.MarkedNames.mark], ?_⟩
  intro hh
  have hp : (f.i, u.2.2.1) = (f.j, u.2.2.2) := by
    simpa [xName, yName, Heat.MarkedNames.mark] using hh
  exact f.ne (congrArg Prod.fst hp)

private theorem valid_of_legal (f : Panel) (u : Choice) (q : Level) (U : Tree)
    (hU : Legal f u q U) : exteriorValid q (cName u) (xName f u) (yName f u) U := by
  classical
  obtain ⟨hcx, hcy, hxy⟩ := names_ne f u
  refine ⟨hU.2.1, ?_, ?_, ?_⟩ <;> rw [hU.2.2.2] <;> simp [hcx, hcy, hxy, hcx.symm, hcy.symm, hxy.symm]

private theorem twigIncrement_bound (d : Row) (t : ℝ) (hd : Data d t) (f : Panel) (u : Choice)
    (z : LongList) (hz : Good d z) (U : Tree) (hU : Legal f u z.2 U) :
    |SKSharp.Long.Exterior.increment d f u z U| ≤ 8*d.H*physicalThermalSquare d.D z.2 := by
  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have hρ : 0 < d.D.ρ := d.ht.1
  have hH : 0 ≤ d.H := le_of_lt hd.scale.pos.2.2.1
  have hqp : z.2 ≤ z.1 := hz.1.2.1.le
  have hValid := valid_of_legal f u z.2 U hU
  unfold SKSharp.Long.Exterior.increment sameChildPhysical
  rw [ite_eq_left hValid]
  have hA : shapeLabels (shapeOf U).1 = U.labels := shape_labels U
  have hxA : (shapeLabels (shapeOf U).1).count (xName f u) = 1 := by
    rw [hA]; convert hValid.2.2.1
  have hyA : (shapeLabels (shapeOf U).1).count (yName f u) = 1 := by
    rw [hA]; convert hValid.2.2.2
  have hRaw := rawExteriorPayoff_thermal d.D hN hρ hqp (shapeOf U).1
    (CompactShape.clip z.2 (shapeOf U).1 (shapeOf U).2) (clip_ordered z.2 (shapeOf U).1 (shapeOf U).2)
    (cName u) (xName f u) (yName f u) (by convert hxA) (by convert hyA)
    (clippedExteriorWeight_measurable d.D d.H z.2) (by positivity)
    (clippedExteriorWeight_bound d.D hH z.2)
  exact hRaw.trans_eq (by ring)

public theorem ExteriorTwigIncrement : SKSharp.Long.Exterior.TwigIncrementStatement := by
  intro d t hd f u z hz U hU
  refine ⟨?_, twigIncrement_bound d t hd f u z hz U hU⟩
  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have hH : 0 ≤ d.H := le_of_lt hd.scale.pos.2.2.1
  have hUo : Deletion.Ordered z.2 U := ordered_U hU.1 hU.2.1
  rw [step1 d t hd f u z hz U hU, step2 d.D hN d.ht.1 z.2 z.1 hH u f U hU.2.2.2]
  unfold SKSharp.Long.Exterior.increment sameChildPhysical
  rw [ite_eq_left (valid_of_legal f u z.2 U hU),
    clip_eq (shapeOf U).1 z.2 (shapeOf U).2 (Sites.forward z.2 U hUo)]

end SKSharp.Long.Proofs
