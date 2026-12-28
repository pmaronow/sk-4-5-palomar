module
public import SKUpper.MarkedAdapters.CompensatedSourcePrunedRecordV3
public import SKUpper.MarkedAdapters.RetainedFiveGaussianV4
public import SKUpper.MarkedAdapters.RoundedRankGeometryV4
public import SKUpper.Marked.GenealogySourceLeaves
public import SKUpper.Marked.ComparisonJetMass
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import all SKUpper.MarkedAdapters.RoundedRankGeometryV4
import all SKUpper.Marked.GenealogyRanks
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section

open FourPapersCommon MeasureTheory QuantitativePaper Set Filter

set_option maxHeartbeats 1200000

namespace SKUpper.Marked.FiveScore

open SourceConstruction

open private roundedGraftTestValue from SKUpper.MarkedAdapters.RetainedFiveGaussianV4
open private vertexAddress vertexMeet_swap vertexMeet_parent_left vertexMeet_parent_right
  settledOutside_not_ancestor freshExit_meet_left freshExit_meet_right freshTerminal_ne_old
  twoFresh_vertexMeet vertexMeet_old_left_at_location vertexMeet_old_right_at_location
  vertexMeet_old_pair nativeMeet_eq_vertexMeet from SKUpper.MarkedAdapters.RoundedRankGeometryV4
open private measurable_legalChoice from SKUpper.Marked.GenealogyRanks

private abbrev AppendLabel (k : ℕ) := Fin k ⊕ Bool

private def appendLabel {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H) :
    AppendLabel k → Fin A.arity
  | .inl i => A.keep.spin i
  | .inr false => A.first
  | .inr true => A.second

private theorem appendLabel_surjective {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H) :
    Function.Surjective (appendLabel A) := by
  intro i
  rcases A.exhaustive i with ⟨j, e⟩ | e | e
  · exact ⟨Sum.inl j, e⟩
  · exact ⟨Sum.inr false, e.symm⟩
  · exact ⟨Sum.inr true, e.symm⟩

private def appendixRelabel {k : ℕ} {H : HistoryTree k} (A B : AddressedAppend H)
    (h : ∀ i j, appendLabel A i = appendLabel A j ↔ appendLabel B i = appendLabel B j) :
    Fin A.arity ≃ Fin B.arity := by
  let sectionA := fun i => (appendLabel_surjective A i).choose
  let f := fun i => appendLabel B (sectionA i)
  have he (i : Fin A.arity) : appendLabel A (sectionA i) = i :=
    (appendLabel_surjective A i).choose_spec
  have hf (i : AppendLabel k) : f (appendLabel A i) = appendLabel B i :=
    (h (sectionA (appendLabel A i)) i).mp (he _)
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    exact (he i).symm.trans (((h (sectionA i) (sectionA j)).mpr hij).trans (he j))
  · intro j
    obtain ⟨i, hi⟩ := appendLabel_surjective B j
    exact ⟨appendLabel A i, (hf i).trans hi⟩

private theorem appendixRelabel_apply {k : ℕ} {H : HistoryTree k} (A B : AddressedAppend H)
    (h : ∀ i j, appendLabel A i = appendLabel A j ↔ appendLabel B i = appendLabel B j)
    (i : AppendLabel k) :
    appendixRelabel A B h (appendLabel A i) = appendLabel B i := by
  change appendLabel B ((appendLabel_surjective A (appendLabel A i)).choose) = appendLabel B i
  exact (h _ _).mp ((appendLabel_surjective A (appendLabel A i)).choose_spec)

private def relabelOriginal {a b : ℕ} (G : OriginalTree b) (e : Fin a ≃ Fin b) : OriginalTree a :=
  ⟨G.depth, G.tree, G.level, G.schedule, e.trans G.labels⟩

private theorem rowTestValue_relabel (D : Trial) {a b : ℕ} (R : CascadeRow ((D.N - 1) + 2))
    (G : OriginalTree b) (e : Fin a ≃ Fin b) (F : SourceTest D a) :
    rowTestValue D R (relabelOriginal G e) F = rowTestValue D R G (fun σ => F (σ ∘ e)) := rfl

private theorem rowTestValue_eq_of_meets (D : Trial) {k : ℕ} {R : CascadeRow ((D.N - 1) + 2)}
    (hR : AdmissibleRow R) (G J : OriginalTree k)
    (h : ∀ i j, meetLevel G.level (G.labels i) (G.labels j) =
      meetLevel J.level (J.labels i) (J.labels j)) (F : SourceTest D k) :
    rowTestValue D R G F = rowTestValue D R J F := by
  let spin (K : OriginalTree k) := fun z : RawSample ((D.N - 1) + 2) K.tree =>
    fun i => spinAt (K.labels i) z.2
  have hs (K : OriginalTree k) : Measurable (spin K) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin K.tree (K.labels i)).comp measurable_snd
  have hf : Measurable F := measurable_of_finite F
  unfold rowTestValue
  change (∫ z, F (spin G z) ∂rawLaw R G.level G.tree) =
    ∫ z, F (spin J z) ∂rawLaw R J.level J.tree
  rw [← integral_map (hs G).aemeasurable hf.aestronglyMeasurable,
    ← integral_map (hs J).aemeasurable hf.aestronglyMeasurable,
    rawSpinLaw_eq_of_sameMeetsV3 R hR G J h]

private def roundedAppendMeet {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (i l : AppendLabel k) : Level :=
  let G := M.tree A.after.original j
  meetLevel G.level (G.labels (appendLabel A i)) (G.labels (appendLabel A l))

private theorem roundedGraft_eq_of_labeledMeets (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A B : AddressedAppend H) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow (M.row (twoProbeRow D ζ) j))
    (sameLabels : ∀ i l, appendLabel A i = appendLabel A l ↔ appendLabel B i = appendLabel B l)
    (sameMeets : ∀ i l, roundedAppendMeet A M j i l = roundedAppendMeet B M j i l) :
    roundedGraftTestValue D A ζ color P M j = roundedGraftTestValue D B ζ color P M j := by
  let R := M.row (twoProbeRow D ζ) j
  let G := M.tree A.after.original j
  let K := M.tree B.after.original j
  let e := appendixRelabel A B sameLabels
  let J := relabelOriginal K e
  have eOld (i : Fin k) : e (A.keep.spin i) = B.keep.spin i :=
    appendixRelabel_apply A B sameLabels (.inl i)
  have eFirst : e A.first = B.first := appendixRelabel_apply A B sameLabels (.inr false)
  have eSecond : e A.second = B.second := appendixRelabel_apply A B sameLabels (.inr true)
  have hmeet (i l : Fin A.arity) :
      meetLevel G.level (G.labels i) (G.labels l) = meetLevel J.level (J.labels i) (J.labels l) := by
    obtain ⟨u, rfl⟩ := appendLabel_surjective A i
    obtain ⟨w, rfl⟩ := appendLabel_surjective A l
    change roundedAppendMeet A M j u w = meetLevel K.level
      (K.labels (e (appendLabel A u))) (K.labels (e (appendLabel A w)))
    simp only [e, appendixRelabel_apply]
    exact sameMeets u w
  let level := roundedAppendMeet A M j (.inr false) (.inr true)
  let F : SourceTest D A.arity := fun σ => P (σ ∘ A.keep.spin) *
    sourcePairTest D color (sourceDefect D) level (σ A.first) (σ A.second)
  calc
    roundedGraftTestValue D A ζ color P M j = rowTestValue D R G F := rfl
    _ = rowTestValue D R J F := rowTestValue_eq_of_meets D hR G J hmeet F
    _ = rowTestValue D R K (fun σ => F (σ ∘ e)) := rowTestValue_relabel D R K e F
    _ = roundedGraftTestValue D B ζ color P M j := by
      unfold roundedGraftTestValue
      change rowTestValue D R K _ = rowTestValue D R K _
      congr 1
      funext σ
      have hOld : (σ ∘ e) ∘ A.keep.spin = σ ∘ B.keep.spin :=
        funext fun i => congrArg σ (eOld i)
      change P ((σ ∘ e) ∘ A.keep.spin) * sourcePairTest D color (sourceDefect D)
        level (σ (e A.first)) (σ (e A.second)) = _
      rw [hOld, eFirst, eSecond, show level = roundedAppendMeet B M j (.inr false) (.inr true) from
        sameMeets (.inr false) (.inr true)]
      rfl

private def oldTerminal {k : ℕ} (H : HistoryTree k) (i : Fin k) : TreeAddress H.vertices :=
  (H.skeleton.terminal i, 1)

private def contactTable {k : ℕ} (H : HistoryTree k) (p q : TreeAddress H.vertices)
    (pq qp : Level) : AppendLabel k × AppendLabel k → Level
  | (.inl i, .inl l) => addressMeet H.skeleton (oldTerminal H i) (oldTerminal H l)
  | (.inl i, .inr false) => addressMeet H.skeleton (oldTerminal H i) p
  | (.inl i, .inr true) => addressMeet H.skeleton (oldTerminal H i) q
  | (.inr false, .inl i) => addressMeet H.skeleton p (oldTerminal H i)
  | (.inr true, .inl i) => addressMeet H.skeleton q (oldTerminal H i)
  | (.inr false, .inr true) => pq
  | (.inr true, .inr false) => qp
  | _ => 1

private def terminalMeet {k : ℕ} (J : HistoryTree k) (i l : Fin k) : Level :=
  addressMeet J.skeleton (vertexAddress J.skeleton (J.skeleton.terminal i))
    (vertexAddress J.skeleton (J.skeleton.terminal l))

private theorem roundedMeet_eq_contactTable {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (p q : TreeAddress H.vertices) (pq qp : Level)
    (hFirstRight : ∀ i, terminalMeet A.after (A.keep.spin i) A.first =
      addressMeet H.skeleton (oldTerminal H i) p)
    (hFirstLeft : ∀ i, terminalMeet A.after A.first (A.keep.spin i) =
      addressMeet H.skeleton p (oldTerminal H i))
    (hSecondRight : ∀ i, terminalMeet A.after (A.keep.spin i) A.second =
      addressMeet H.skeleton (oldTerminal H i) q)
    (hSecondLeft : ∀ i, terminalMeet A.after A.second (A.keep.spin i) =
      addressMeet H.skeleton q (oldTerminal H i))
    (hPair : terminalMeet A.after A.first A.second = pq)
    (hPairRev : terminalMeet A.after A.second A.first = qp)
    (i l : AppendLabel k) :
    roundedAppendMeet A M j i l = M.round j (contactTable H p q pq qp (i,l)) := by
  change M.round j (meetLevel A.after.original.level
    (A.after.original.labels (appendLabel A i)) (A.after.original.labels (appendLabel A l))) = _
  rw [nativeMeet_eq_vertexMeet]
  change M.round j (terminalMeet A.after (appendLabel A i) (appendLabel A l)) = _
  apply congrArg (M.round j)
  rcases i with i | i <;> rcases l with l | l
  · exact vertexMeet_old_pair A i l
  · cases l
    · exact hFirstRight i
    · exact hSecondRight i
  · cases i
    · exact hFirstLeft l
    · exact hSecondLeft l
  · cases i <;> cases l
    · simp [terminalMeet, appendLabel, contactTable, vertexAddress, addressMeet, A.after.skeleton.ends]
    · exact hPair
    · exact hPairRev
    · simp [terminalMeet, appendLabel, contactTable, vertexAddress, addressMeet, A.after.skeleton.ends]

private theorem oldExit_contacts {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {p : TreeAddress H.vertices} {v : Fin (A.after.vertices+1)} {l : Fin A.arity}
    (hp : legalAddress H.skeleton p) (placed : Located A p v) (fresh : FreshExit A v l) (i : Fin k) :
    terminalMeet A.after (A.keep.spin i) l = addressMeet H.skeleton (oldTerminal H i) p ∧
    terminalMeet A.after l (A.keep.spin i) = addressMeet H.skeleton p (oldTerminal H i) := by
  unfold terminalMeet
  constructor
  · rw [freshExit_meet_right A fresh _ (freshTerminal_ne_old A fresh i)]
    exact vertexMeet_old_left_at_location A i hp placed
  · rw [freshExit_meet_left A fresh _ (freshTerminal_ne_old A fresh i)]
    exact vertexMeet_old_right_at_location A i hp placed

private theorem choice_legalAddress {D : Trial} {k : ℕ} {H : HistoryTree k}
    {b : AddressChoice H.vertices} (hb : legalChoice D H.skeleton b) :
    legalAddress H.skeleton (choiceAddress D H.skeleton b) := by
  cases b with
  | inl i => exact Or.inl rfl
  | inr z => exact hb.2

private theorem oldFresh_contactTable (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) (i : Fin k) (b : AddressChoice H.vertices)
    (hb : legalChoice D H.skeleton b) (geo : OldFreshGeometry D H i b A)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (u w : AppendLabel k) :
    roundedAppendMeet A M j u w = M.round j (contactTable H (oldTerminal H i)
      (choiceAddress D H.skeleton b)
      (addressMeet H.skeleton (oldTerminal H i) (choiceAddress D H.skeleton b))
      (addressMeet H.skeleton (choiceAddress D H.skeleton b) (oldTerminal H i)) (u,w)) := by
  rcases geo with ⟨v, placed, first, fresh, _, _⟩
  have contacts := oldExit_contacts A (choice_legalAddress hb) placed fresh
  have left (l : Fin k) : terminalMeet A.after (A.keep.spin l) A.first =
      addressMeet H.skeleton (oldTerminal H l) (oldTerminal H i) := by
    rw [first]
    exact vertexMeet_old_pair A l i
  have right (l : Fin k) : terminalMeet A.after A.first (A.keep.spin l) =
      addressMeet H.skeleton (oldTerminal H i) (oldTerminal H l) := by
    rw [first]
    exact vertexMeet_old_pair A i l
  apply roundedMeet_eq_contactTable A M j _ _ _ _ left right
    (fun i => (contacts i).1) (fun i => (contacts i).2)
  · rw [first]
    exact (contacts i).1
  · rw [first]
    exact (contacts i).2

private theorem twoExit_contactTable {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {p q : TreeAddress H.vertices} {v z : Fin (A.after.vertices+1)}
    (hp : legalAddress H.skeleton p) (hq : legalAddress H.skeleton q)
    (placeP : Located A p v) (placeQ : Located A q z)
    (f₁ : FreshExit A v A.first) (f₂ : FreshExit A z A.second) (distinct : DistinctExitFields A v z)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (i l : AppendLabel k) :
    roundedAppendMeet A M j i l = M.round j (contactTable H p q
      (addressMeet H.skeleton p q) (addressMeet H.skeleton q p) (i,l)) := by
  have left := oldExit_contacts A hp placeP f₁
  have right := oldExit_contacts A hq placeQ f₂
  apply roundedMeet_eq_contactTable A M j _ _ _ _ (fun i => (left i).1) (fun i => (left i).2)
    (fun i => (right i).1) (fun i => (right i).2)
  · unfold terminalMeet
    rw [twoFresh_vertexMeet A f₁ f₂ distinct]
    rw [← show A.keep.point p = vertexAddress A.after.skeleton v from placeP,
      ← show A.keep.point q = vertexAddress A.after.skeleton z from placeQ]
    exact A.keep.ancestry p q hp hq
  · unfold terminalMeet
    rw [vertexMeet_swap _ _ _, twoFresh_vertexMeet A f₁ f₂ distinct, vertexMeet_swap _ v z]
    rw [← show A.keep.point q = vertexAddress A.after.skeleton z from placeQ,
      ← show A.keep.point p = vertexAddress A.after.skeleton v from placeP]
    exact A.keep.ancestry q p hq hp

private theorem futureExit_contacts {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {p : TreeAddress H.vertices} {v z : Fin (A.after.vertices+1)} {l : Fin A.arity}
    (hp : legalAddress H.skeleton p) (placed : Located A p v)
    (outside : OutsideOld A z) (parent : A.after.skeleton.parent z = v)
    (fresh : FreshExit A z l) (i : Fin k) :
    terminalMeet A.after (A.keep.spin i) l = addressMeet H.skeleton (oldTerminal H i) p ∧
    terminalMeet A.after l (A.keep.spin i) = addressMeet H.skeleton p (oldTerminal H i) := by
  unfold terminalMeet
  have notAncestor := settledOutside_not_ancestor A outside i
  constructor
  · rw [freshExit_meet_right A fresh _ (freshTerminal_ne_old A fresh i),
      vertexMeet_parent_right _ notAncestor, parent]
    exact vertexMeet_old_left_at_location A i hp placed
  · rw [freshExit_meet_left A fresh _ (freshTerminal_ne_old A fresh i),
      vertexMeet_parent_left _ notAncestor, parent]
    exact vertexMeet_old_right_at_location A i hp placed

private theorem future_contactTable (D : Trial) {k : ℕ} {H : HistoryTree k}
    (A : AddressedAppend H) (b : AddressChoice H.vertices) (w : ℝ)
    (hb : legalChoice D H.skeleton b) (geo : FutureGeometry D H b w A)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) (i l : AppendLabel k) :
    let p := choiceAddress D H.skeleton b
    roundedAppendMeet A M j i l = M.round j (contactTable H p p (freeQuantile D w) (freeQuantile D w) (i,l)) := by
  obtain ⟨v,z,placed,outside,level,_,parent,f₁,f₂,distinct,_,_⟩ := geo
  have left := futureExit_contacts A (choice_legalAddress hb) placed outside parent f₁
  have right := futureExit_contacts A (choice_legalAddress hb) placed outside parent f₂
  dsimp only
  apply roundedMeet_eq_contactTable A M j _ _ _ _ (fun i => (left i).1) (fun i => (left i).2)
    (fun i => (right i).1) (fun i => (right i).2)
  · unfold terminalMeet
    rw [twoFresh_vertexMeet A f₁ f₂ distinct]
    simp [vertexAddress, addressMeet, level]
  · unfold terminalMeet
    rw [vertexMeet_swap _ _ _, twoFresh_vertexMeet A f₁ f₂ distinct]
    simp [vertexAddress, addressMeet, level]

private def oldFreshLabel {k : ℕ} (i : Fin k) : AppendLabel k → Fin k ⊕ Unit
  | .inl l => .inl l
  | .inr false => .inl i
  | .inr true => .inr ()

private theorem oldFresh_labelPattern {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {i : Fin k} {z : Fin (A.after.vertices+1)} (first : A.first = A.keep.spin i)
    (fresh : FreshExit A z A.second) (a b : AppendLabel k) :
    appendLabel A a = appendLabel A b ↔ oldFreshLabel i a = oldFreshLabel i b := by
  let label (u : Fin k ⊕ Unit) := Sum.elim A.keep.spin (fun _ => A.second) u
  have inj : Function.Injective label := by
    intro u w h
    rcases u with u | ⟨⟩ <;> rcases w with w | ⟨⟩
    · exact congrArg Sum.inl (A.keep.spin_injective h)
    · exact (fresh.1 u h).elim
    · exact (fresh.1 w h.symm).elim
    · rfl
  have factor (l : AppendLabel k) : appendLabel A l = label (oldFreshLabel i l) := by
    rcases l with l | b
    · rfl
    · cases b
      · exact first
      · rfl
  rw [factor a, factor b]
  exact ⟨fun e => inj e, congrArg label⟩

private theorem freshLabels_injective {k : ℕ} {H : HistoryTree k} (A : AddressedAppend H)
    {v z : Fin (A.after.vertices+1)} (f₁ : FreshExit A v A.first) (f₂ : FreshExit A z A.second) :
    Function.Injective (appendLabel A) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (A.keep.spin_injective h)
  · cases b
    · exact (f₁.1 a h).elim
    · exact (f₂.1 a h).elim
  · cases a
    · exact (f₁.1 b h.symm).elim
    · exact (f₂.1 b h.symm).elim
  · cases a <;> cases b
    · rfl
    · exact (A.distinct h).elim
    · exact (A.distinct h.symm).elim
    · rfl

private theorem measurable_contactTable {I : Type} [MeasurableSpace I] {k : ℕ} (H : HistoryTree k)
    {p q : I → TreeAddress H.vertices} {pq qp : I → Level}
    (hp : Measurable p) (hq : Measurable q) (hpq : Measurable pq) (hqp : Measurable qp)
    (a b : AppendLabel k) : Measurable (fun x => contactTable H (p x) (q x) (pq x) (qp x) (a,b)) := by
  have hmeet := measurable_addressMeetV4 H.skeleton
  rcases a with a | a <;> rcases b with b | b
  · exact measurable_const
  · cases b
    · exact hmeet.comp (measurable_const.prodMk hp)
    · exact hmeet.comp (measurable_const.prodMk hq)
  · cases a
    · exact hmeet.comp (hp.prodMk measurable_const)
    · exact hmeet.comp (hq.prodMk measurable_const)
  · cases a <;> cases b
    · exact measurable_const
    · exact hpq
    · exact hqp
    · exact measurable_const

private theorem measurable_roundedGraft_of_contactTable {I : Type} [MeasurableSpace I]
    (D : Trial) {k : ℕ} {H : HistoryTree k} (A : I → AddressedAppend H)
    (η : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ)
    (hR : AdmissibleRow (M.row (twoProbeRow D η) j))
    {table : I → AppendLabel k × AppendLabel k → Level}
    (hm : ∀ i l, Measurable (fun x => table x (i,l)))
    (hlabels : ∀ x y i l, appendLabel (A x) i = appendLabel (A x) l ↔
      appendLabel (A y) i = appendLabel (A y) l)
    (hmeets : ∀ x i l, roundedAppendMeet (A x) M j i l = M.round j (table x (i,l))) :
    Measurable (fun x => roundedGraftTestValue D (A x) η color P M j) := by
  classical
  let _ : Finite (Set.range (M.round j)) := (M.finite j).to_subtype
  let code (x : I) : (AppendLabel k × AppendLabel k) → Set.range (M.round j) :=
    fun p => ⟨M.round j (table x p), ⟨table x p, rfl⟩⟩
  let decode (c : (AppendLabel k × AppendLabel k) → Set.range (M.round j)) :=
    if h : ∃ x, code x = c then roundedGraftTestValue D (A h.choose) η color P M j else 0
  have hcode : Measurable code := Measurable.of_eval fun p =>
    ((M.measurable j).comp (hm p.1 p.2)).subtype_mk
  have heq : (fun x => roundedGraftTestValue D (A x) η color P M j) = decode ∘ code := by
    funext x
    change _ = decode (code x)
    have h : ∃ y, code y = code x := ⟨x,rfl⟩
    have hd : decode (code x) = roundedGraftTestValue D (A h.choose) η color P M j := dite_eq_left h
    rw [hd]
    apply roundedGraft_eq_of_labeledMeets D (A x) (A h.choose) η color P M j hR (hlabels x h.choose)
    intro i l
    rw [hmeets, hmeets]
    exact (congrArg (fun c => (c (i,l)).val) h.choose_spec).symm
  rw [heq]
  exact (measurable_of_finite decode).comp hcode

private theorem roundedGraft_ae_of_chart {I : Type} [MeasurableSpace I] {μ : Measure I} {s : Set I}
    (hs : MeasurableSet s) (hμ : ∀ᵐ x ∂μ, x ∈ s)
    {f : I → ℝ} (hf : Measurable (fun x : s => f x.val)) : AEStronglyMeasurable f μ := by
  classical
  exact (hf.dite (measurable_const (a := (0 : ℝ))) hs).aestronglyMeasurable.congr
    (hμ.mono fun _ hx => dite_eq_left hx)

open private admissible_rounded from SKUpper.W.K_III_1_9_12556cecc4cc.Main

theorem roundedRankSectionsV4 : RoundedRankSectionsV4 := by
  classical
  intro D K tag domain choices realized k H hk η color P j
  let A := choices k H
  let T := H.skeleton
  let M := sourceMesh H.original
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let addr := choiceAddress D T
  let b : Set (AddressChoice H.vertices) := {x | legalChoice D T x}
  let r : Set ℝ := Ioo 0 (1-D.s)
  let graft := fun B : AddressedAppend H => roundedGraftTestValue D B η color P M j
  let _ := finite_addressRankMeasure D T
  let _ := freeRanks_finite D
  have geom : CanonicalAppendGeometry A := (realized k H hk).1
  have hR := admissible_rounded _ ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 η) M j
  have hb : MeasurableSet b := measurable_legalChoice D T
  have hr : MeasurableSet r := measurableSet_Ioo
  have hbAe : ∀ᵐ x ∂ω, x ∈ b := (addressRankMeasureLaw D _ _ T hk).2.1
  have hrAe : ∀ᵐ x ∂ν, x ∈ r := ae_restrict_mem hr
  have hpAe : ∀ᵐ x ∂ω.prod ω, x ∈ b ×ˢ b := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hb.prod hb)).mpr
    filter_upwards [hbAe] with a ha
    filter_upwards [hbAe] with c hc
    exact ⟨ha,hc⟩
  have hprAe : ∀ᵐ x ∂ω.prod ν, x ∈ b ×ˢ r := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hb.prod hr)).mpr
    filter_upwards [hbAe] with a ha
    filter_upwards [hrAe] with w hw
    exact ⟨ha,hw⟩
  have ha : Measurable addr := measurable_choiceAddress D T
  have meet := measurable_addressMeetV4 T
  have fresh (i : Fin k) : Measurable (fun x : b => graft (A.oldFresh i x.val)) := by
    let p := fun _ : b => oldTerminal H i
    let q := fun x : b => addr x.val
    have hp : Measurable p := measurable_const
    have hq : Measurable q := ha.comp measurable_subtype_coe
    have geo (x : b) : OldFreshGeometry D H i x.val (A.oldFresh i x.val) :=
      geom.2.1 i x.val x.property
    have hPattern (x : b) (a c : AppendLabel k) :
        appendLabel (A.oldFresh i x.val) a = appendLabel (A.oldFresh i x.val) c ↔
          oldFreshLabel i a = oldFreshLabel i c := by
      obtain ⟨_, _, same, fr, _, _⟩ := geo x
      exact oldFresh_labelPattern _ same fr a c
    exact measurable_roundedGraft_of_contactTable D _ η color P M j hR
      (measurable_contactTable H hp hq (meet.comp (hp.prodMk hq)) (meet.comp (hq.prodMk hp)))
      (fun x y a c => (hPattern x a c).trans (hPattern y a c).symm)
      (fun x a c => oldFresh_contactTable D _ i x.val x.property (geo x) M j a c)
  have separate : Measurable (fun x : b ×ˢ b => graft (A.separate x.val.1 x.val.2)) := by
    let p := fun x : b ×ˢ b => addr x.val.1
    let q := fun x : b ×ˢ b => addr x.val.2
    have hp : Measurable p := ha.comp (measurable_fst.comp measurable_subtype_coe)
    have hq : Measurable q := ha.comp (measurable_snd.comp measurable_subtype_coe)
    have geo (x : b ×ˢ b) : SeparateGeometry D H x.val.1 x.val.2 (A.separate x.val.1 x.val.2) :=
      geom.2.2.1 _ _ x.property.1 x.property.2
    have inj (x : b ×ˢ b) : Function.Injective (appendLabel (A.separate x.val.1 x.val.2)) := by
      obtain ⟨_,_,_,_,f₁,f₂,_,_,_⟩ := geo x
      exact freshLabels_injective _ f₁ f₂
    apply measurable_roundedGraft_of_contactTable D _ η color P M j hR
      (measurable_contactTable H hp hq (meet.comp (hp.prodMk hq)) (meet.comp (hq.prodMk hp)))
      (fun x y a c => ⟨fun h => congrArg _ (inj x h), fun h => congrArg _ (inj y h)⟩)
    intro x a c
    obtain ⟨_,_,placedP,placedQ,f₁,f₂,dist,_,_⟩ := geo x
    exact twoExit_contactTable _ (choice_legalAddress x.property.1) (choice_legalAddress x.property.2)
      placedP placedQ f₁ f₂ dist M j a c
  have same : Measurable (fun x : b => graft (A.same x.val)) := by
    let q := fun x : b => addr x.val
    have hq : Measurable q := ha.comp measurable_subtype_coe
    have geo (x : b) : SameGeometry D H x.val (A.same x.val) := geom.2.2.2.1 x.val x.property
    have inj (x : b) : Function.Injective (appendLabel (A.same x.val)) := by
      obtain ⟨_,_,f₁,f₂,_,_,_⟩ := geo x
      exact freshLabels_injective _ f₁ f₂
    apply measurable_roundedGraft_of_contactTable D _ η color P M j hR
      (measurable_contactTable H hq hq (meet.comp (hq.prodMk hq)) (meet.comp (hq.prodMk hq)))
      (fun x y a c => ⟨fun h => congrArg _ (inj x h), fun h => congrArg _ (inj y h)⟩)
    intro x a c
    obtain ⟨_,placed,f₁,f₂,dist,_,_⟩ := geo x
    have legal := choice_legalAddress x.property
    exact twoExit_contactTable _ legal legal placed placed f₁ f₂ dist M j a c
  let mask : Set (AddressChoice H.vertices × ℝ) :=
    {x | M.round j (addr x.1).2 < M.round j (freeQuantile D x.2)}
  let strict := (b ×ˢ r) ∩ mask
  have hq : Measurable (freeQuantile D) := QuantitativeFollowup.parisiFreeQuantile_measurable _ _
  have hmask : MeasurableSet mask := measurableSet_lt
    ((M.measurable j).comp (measurable_snd.comp (ha.comp measurable_fst)))
    ((M.measurable j).comp (hq.comp measurable_snd))
  have hstrict : MeasurableSet strict := (hb.prod hr).inter hmask
  have branch : Measurable (fun x : strict => graft (A.branch x.val.1 x.val.2)) := by
    let p := fun x : strict => addr x.val.1
    let q := fun x : strict => freeQuantile D x.val.2
    have hp : Measurable p := ha.comp (measurable_fst.comp measurable_subtype_coe)
    have hq' : Measurable q := hq.comp (measurable_snd.comp measurable_subtype_coe)
    have geo (x : strict) : FutureGeometry D H x.val.1 x.val.2 (A.branch x.val.1 x.val.2) :=
      geom.2.2.2.2.1 _ _ x.property.1.1 x.property.1.2
        (lt_of_not_ge fun h => x.property.2.not_ge (M.monotone j h))
    have inj (x : strict) : Function.Injective (appendLabel (A.branch x.val.1 x.val.2)) := by
      obtain ⟨_,_,_,_,_,_,_,f₁,f₂,_,_,_⟩ := geo x
      exact freshLabels_injective _ f₁ f₂
    exact measurable_roundedGraft_of_contactTable D _ η color P M j hR
      (measurable_contactTable H hp hp hq' hq')
      (fun x y a c => ⟨fun h => congrArg _ (inj x h), fun h => congrArg _ (inj y h)⟩)
      (fun x a c => future_contactTable D _ _ _ x.property.1.1 (geo x) M j a c)
  refine ⟨fun i => roundedGraft_ae_of_chart hb hbAe (fresh i),
    roundedGraft_ae_of_chart (hb.prod hb) hpAe separate, ?_, ?_⟩
  · exact ((Paper.parisiCDF_monotone (D.profile.val.map (M.round j))).measurable.comp
      (measurable_subtype_coe.comp ((M.measurable j).comp (measurable_snd.comp ha)))).aestronglyMeasurable.mul
        (roundedGraft_ae_of_chart hb hbAe same)
  · have hExt := branch.dite (measurable_const (a := (0 : ℝ))) hstrict
    apply hExt.aestronglyMeasurable.congr
    filter_upwards [hprAe] with x hx
    change (if h : x ∈ strict then graft (A.branch (⟨x,h⟩ : strict).val.1 (⟨x,h⟩ : strict).val.2)
      else 0) = if M.round j (addr x.1).2 < M.round j (freeQuantile D x.2) then
        graft (A.branch x.1 x.2) else 0
    by_cases hm : M.round j (addr x.1).2 < M.round j (freeQuantile D x.2)
    · have h : x ∈ strict := ⟨hx,hm⟩
      rw [dite_eq_left h, ite_eq_left hm]
    · have h : x ∉ strict := fun hx => hm hx.2
      rw [dite_eq_right h, ite_eq_right hm]

end SKUpper.Marked.FiveScore
