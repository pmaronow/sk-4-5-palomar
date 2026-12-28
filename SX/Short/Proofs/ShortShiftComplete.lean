module
public import SX.Short.Statements.ShiftGroups
import HeatNamedReadout
import HeatGridLabels
import ShortThermalTensorPrune
import KCompactChoiceSupport

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree
open SKSharp.Heat.Sites SKSharp.Heat.MarkedNames

private theorem namedEval_congr_projected {N : ℕ} {X : Type}
    (D : AnisotropicSpinModel N) (μ : Paper.ParisiMeasure) (s : ℝ)
    (T U : CompactTree X) (M : Finset X)
    (f : Assignment (Configuration N) M → ℝ)
    (hT : ∀ x ∈ M, T.labels.count x = 1)
    (hU : ∀ x ∈ M, U.labels.count x = 1)
    (h : ∀ a : Assignment (Configuration N) M, ∀ z : AnisotropicObservationState N,
      conditionalTensor D μ (indicatorObs (fun _ _ => (1:ℝ)) M a) 0 T z =
        conditionalTensor D μ (indicatorObs (fun _ _ => (1:ℝ)) M a) 0 U z) :
    T.namedEval D μ s (fun σ => f (fun x => σ x)) =
      U.namedEval D μ s (fun σ => f (fun x => σ x)) := by
  let t := (shapeOf T).1
  let q := (shapeOf T).2
  let u := (shapeOf U).1
  let r := (shapeOf U).2
  have htEq : CompactShape.realize t q = T := realize_shapeOf T
  have huEq : CompactShape.realize u r = U := realize_shapeOf U
  have hT' (x : X) (hx : x ∈ M) : (shapeLabels t).count x = 1 := by
    rw [← labels_realize t q, realize_shapeOf]
    exact hT x hx
  have hU' (x : X) (hx : x ∈ M) : (shapeLabels u).count x = 1 := by
    rw [← labels_realize u r, realize_shapeOf]
    exact hU x hx
  let _ := outcomeSingleton (S := Configuration N) t
  let _ := outcomeSingleton (S := Configuration N) u
  let _ : IsProbabilityMeasure (spinLaw D μ s t q) := spinLaw_probability D μ s t q
  let _ : IsProbabilityMeasure (spinLaw D μ s u r) := spinLaw_probability D μ s u r
  rw [← htEq, ← huEq, CompactTree.namedEval_realize, CompactTree.namedEval_realize]
  rw [← joint_integral M f t (spinLaw D μ s t q) hT',
    ← joint_integral M f u (spinLaw D μ s u r) hU']
  apply Finset.sum_congr rfl
  intro a _
  apply congrArg (f a * ·)
  rw [conditionalTensor_root, conditionalTensor_root]
  apply integral_congr_ae
  exact .of_forall fun z => by
    have he := h a z
    rw [← htEq, ← huEq] at he
    exact he

private def ctx {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel) (c : Fin l → Bool → CompactTree Y)
    (xs : List (Fin l)) (X : CompactTree Y) : CompactTree Y :=
  xs.foldr (fun i T => .fork (τ i) (.cons (c i false) (.cons (c i true) (.cons T .nil)))) X

private theorem ctx_cons {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (i : Fin l) (xs : List (Fin l)) (X : CompactTree Y) :
    ctx τ c (i :: xs) X =
      .fork (τ i) (.cons (c i false) (.cons (c i true) (.cons (ctx τ c xs X) .nil))) := rfl

private theorem ctx_labels {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (xs : List (Fin l)) (X₁ X₀ : CompactTree Y)
    (h : X₁.labels = X₀.labels) : (ctx τ c xs X₁).labels = (ctx τ c xs X₀).labels := by
  induction xs with
  | nil => exact h
  | cons i xs ih =>
    rw [ctx_cons, ctx_cons]
    simp only [CompactTree.labels, CompactTree.forestLabels, ih]

private theorem ctx_share {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (x y : Y) (xs : List (Fin l)) (X₁ X₀ : CompactTree Y)
    (h : X₁.shareLeaf x y ↔ X₀.shareLeaf x y) :
    (ctx τ c xs X₁).shareLeaf x y ↔ (ctx τ c xs X₀).shareLeaf x y := by
  induction xs with
  | nil => exact h
  | cons i xs ih =>
    rw [ctx_cons, ctx_cons]
    simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest, ih]

private theorem ctx_level {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (x y : Y) (xs : List (Fin l)) (X₁ X₀ : CompactTree Y)
    (hl : X₁.labels = X₀.labels) (h : X₁.sharedLevel x y = X₀.sharedLevel x y) :
    (ctx τ c xs X₁).sharedLevel x y = (ctx τ c xs X₀).sharedLevel x y := by
  induction xs with
  | nil => exact h
  | cons i xs ih =>
    rw [ctx_cons, ctx_cons]
    simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest,
      ctx_labels τ c xs X₁ X₀ hl, ih]

private theorem ctx_tensor {N : ℕ} {Y : Type} {l : ℕ} (D : AnisotropicSpinModel N)
    (μ : Paper.ParisiMeasure) (F : Y → Configuration N → ℝ) (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (xs : List (Fin l)) (X₁ X₀ : CompactTree Y)
    (h : ∀ a z, conditionalTensor D μ F a X₁ z = conditionalTensor D μ F a X₀ z) :
    ∀ a z, conditionalTensor D μ F a (ctx τ c xs X₁) z =
      conditionalTensor D μ F a (ctx τ c xs X₀) z := by
  induction xs with
  | nil => exact h
  | cons i xs ih =>
    intro a z
    rw [ctx_cons, ctx_cons]
    simp only [conditionalTensor, conditionalForestTensor, ih]

private theorem ctx_mem_X {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (xs : List (Fin l)) (X : CompactTree Y) (z : Y)
    (hz : z ∈ X.labels) : z ∈ (ctx τ c xs X).labels := by
  induction xs with
  | nil => exact hz
  | cons i xs ih =>
    rw [ctx_cons]
    simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.mem_add]
    exact Or.inr (Or.inr (Or.inl ih))

private theorem ctx_mem_c {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (xs : List (Fin l)) (X : CompactTree Y) (z : Y)
    (i : Fin l) (b : Bool) (hi : i ∈ xs) (hz : z ∈ (c i b).labels) :
    z ∈ (ctx τ c xs X).labels := by
  induction xs with
  | nil => cases hi
  | cons j xs ih =>
    rw [ctx_cons]
    simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.mem_add]
    rcases List.mem_cons.mp hi with h | h
    · subst h
      cases b
      · exact Or.inl hz
      · exact Or.inr (Or.inl hz)
    · exact Or.inr (Or.inr (Or.inl (ih h)))

private theorem ctx_card {Y : Type} {l : ℕ} (τ : Fin l → ClockLevel)
    (c : Fin l → Bool → CompactTree Y) (slot : Fin l)
    (hc : ∀ i, Multiset.card (c i false).labels + Multiset.card (c i true).labels ≤
      2 + if i = slot then 2 else 0)
    (xs : List (Fin l)) (X : CompactTree Y) :
    Multiset.card (ctx τ c xs X).labels ≤
      2 * xs.length + 2 * xs.count slot + Multiset.card X.labels := by
  induction xs with
  | nil => simp [ctx]
  | cons i xs ih =>
    rw [ctx_cons]
    simp only [CompactTree.labels, CompactTree.forestLabels, Multiset.card_add,
      Multiset.card_zero, List.length_cons, List.count_cons]
    have h := hc i
    by_cases hi : i = slot
    · subst hi
      simp only [ite_true, beq_self_eq_true] at h ⊢
      omega
    · have hb : (i == slot) = false := by simpa using hi
      simp only [hi, ite_false, hb] at h ⊢
      omega

private def TermShape {Y : Type} (x y : Y) (p : ClockLevel) (L : CompactTree Y) : Prop :=
  L = .leaf (x ::ₘ y ::ₘ 0) ∨ ∃ r ∈ Ioc p 1, L = CompactTree.branchAt r x (.leaf (y ::ₘ 0))

private theorem TermShape.labels {Y : Type} {x y : Y} {p : ClockLevel} {L : CompactTree Y}
    (h : TermShape x y p L) : L.labels = x ::ₘ y ::ₘ 0 := by
  rcases h with rfl | ⟨r, _, rfl⟩
  · rfl
  · simp only [CompactTree.branchAt, CompactTree.twig, CompactTree.labels,
      CompactTree.forestLabels, add_zero, Multiset.cons_add, zero_add]
    exact Multiset.cons_swap y x 0

private theorem TermShape.tensor {N : ℕ} {Y : Type} {x y : Y} {p : ClockLevel}
    {L : CompactTree Y} (h : TermShape x y p L)
    (D : AnisotropicSpinModel N) (μ : Paper.ParisiMeasure)
    (F : Y → Configuration N → ℝ) (hy : ∀ σ, F y σ = 1)
    (z : AnisotropicObservationState N) :
    conditionalTensor D μ F p L z = conditionalTensor D μ F p (.leaf (x ::ₘ y ::ₘ 0)) z := by
  rcases h with rfl | ⟨r, hr, rfl⟩
  · rfl
  · have h1 : conditionalTensor D μ F p (.leaf (x ::ₘ y ::ₘ 0)) z =
        conditionalTensor D μ F p (.leaf (x ::ₘ 0)) z := by
      simp [conditionalTensor, SKSharp.Thermal.terminalRead, hy]
    rw [h1]
    change conditionalTensor D μ F p
        (.fork r (.cons (.twig y) (.cons (.twig x) .nil))) z = _
    calc
      _ = conditionalTensor D μ F p (.fork r (.cons (.twig x) .nil)) z := by
        simpa only [CompactForest.append] using
          conditionalTensor_prune D μ F p r .nil (.cons (.twig x) .nil) (.twig y)
            (by
              intro v hv σ
              have hvo : v = y := by simpa [CompactTree.twig, CompactTree.labels] using hv
              subst v
              exact hy σ) z
      _ = conditionalTensor D μ F p (.leaf (x ::ₘ 0)) z :=
        conditionalTensor_unaryLeaf D μ F hr.1.le (x ::ₘ 0) z

private abbrev cU {l : ℕ} (slot : Fin l) (side : Bool) (U : Twig.Tree l) :
    Fin l → Bool → Twig.Tree l :=
  fun i b => if i = slot ∧ b = side then U else CompactTree.twig (.inl (some i, b))

private theorem tree_eq {l : ℕ} (τ : Fin l → Level) (slot : Fin l) (side : Bool)
    (U : Twig.Tree l) (p : Level) (L R : Twig.Tree l) :
    shortTwigTree τ slot side U p L R =
      ctx τ (cU slot side U) (List.finRange l) (.fork p (.cons L (.cons R .nil))) := rfl

private theorem card_active_two {l : ℕ} (i j : ℕ) (hij : i ≠ j) :
    (active (O := JointName l) {i, j}).card = 2 * (l + 1) + 4 := by
  have h0 : (active (O := JointName l) ∅).card = 2 * (l + 1) := by
    simp [active]
    ring
  let _ : DecidableEq (Name (JointName l)) := instDecidableEqName
  have hj := active_insert (O := JointName l) ∅ j
  rw [Finset.insert_empty] at hj
  have hi := active_insert (O := JointName l) {j} i
  have n1 : mark (O := JointName l) j true ∉ active ∅ := by simp
  have n2 : mark (O := JointName l) j false ∉ insert (mark j true) (active ∅) := by
    simp [mark_distinct]
  have n3 : mark (O := JointName l) i true ∉ active {j} := by simp [hij]
  have n4 : mark (O := JointName l) i false ∉ insert (mark i true) (active {j}) := by
    simp [mark_distinct, hij]
  rw [hi, Finset.card_insert_of_notMem n4, Finset.card_insert_of_notMem n3, hj,
    Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n1, h0]

private theorem labels_eq {l : ℕ} (e : Twig.Arm l) (τ : Fin l → Level) (U : Twig.Tree l)
    (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0) (p : Level) :
    (shortTwigTree τ e.slot e.side U p (.leaf (e.left ::ₘ .inl (none,false) ::ₘ 0))
      (.leaf (e.right ::ₘ .inl (none,true) ::ₘ 0))).labels =
      (active (O := JointName l) {e.i, e.j}).val := by
  set L : Twig.Tree l := .leaf (e.left ::ₘ .inl (none,false) ::ₘ 0)
  set R : Twig.Tree l := .leaf (e.right ::ₘ .inl (none,true) ::ₘ 0)
  rw [tree_eq]
  set M := (ctx τ (cU e.slot e.side U) (List.finRange l)
    (.fork p (.cons L (.cons R .nil)))).labels with hM
  have hXl : (CompactTree.fork p (.cons L (.cons R .nil))).labels = L.labels + (R.labels + 0) := rfl
  have hLx : e.left ∈ L.labels := by simp [L, CompactTree.labels]
  have hLo : (.inl (none,false) : Twig.Label l) ∈ L.labels := by simp [L, CompactTree.labels]
  have hRx : e.right ∈ R.labels := by simp [R, CompactTree.labels]
  have hRo : (.inl (none,true) : Twig.Label l) ∈ R.labels := by simp [R, CompactTree.labels]
  have hLc : Multiset.card L.labels = 2 := by simp [L, CompactTree.labels]
  have hRc : Multiset.card R.labels = 2 := by simp [R, CompactTree.labels]
  have memL : ∀ z, z ∈ L.labels → z ∈ M := fun z hz =>
    ctx_mem_X _ _ _ _ z (by rw [hXl]; exact Multiset.mem_add.mpr (Or.inl hz))
  have memR : ∀ z, z ∈ R.labels → z ∈ M := fun z hz =>
    ctx_mem_X _ _ _ _ z (by
      rw [hXl]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl hz))))
  have memC : ∀ z (i : Fin l) (b : Bool), z ∈ (cU e.slot e.side U i b).labels → z ∈ M :=
    fun z i b hz => ctx_mem_c _ _ _ _ z i b (List.mem_finRange i) hz
  have hUmem : ∀ z, z ∈ U.labels → z ∈ M := fun z hz =>
    memC z e.slot e.side (by simp only [cU, and_self, ite_true]; exact hz)
  have hcard : Multiset.card M ≤ 2 * (l + 1) + 4 := by
    have h := ctx_card τ (cU e.slot e.side U) e.slot ?_ (List.finRange l)
      (.fork p (.cons L (.cons R .nil)))
    · rw [List.length_finRange, List.count_eq_one_of_mem (List.nodup_finRange l)
        (List.mem_finRange _), hXl] at h
      simp only [Multiset.card_add, Multiset.card_zero, hLc, hRc] at h
      rw [hM]
      omega
    · intro i
      by_cases hi : i = e.slot
      · subst hi
        cases e.side <;> simp [cU, hU, CompactTree.twig, CompactTree.labels]
      · simp [cU, hi, CompactTree.twig, CompactTree.labels]
  have hle : (active (O := JointName l) {e.i, e.j}).val ≤ M := by
    rw [Multiset.le_iff_subset (active _).nodup]
    intro z hz
    rcases z with ⟨k, bb⟩ | ⟨n, bb⟩
    · rcases k with _ | k
      · cases bb
        · exact memL _ hLo
        · exact memR _ hRo
      · by_cases hk : k = e.slot ∧ bb = e.side
        · obtain ⟨rfl, rfl⟩ := hk
          exact hUmem _ (by rw [hU]; simp)
        · exact memC _ k bb (by simp [cU, hk, CompactTree.twig, CompactTree.labels])
    · have hn : n = e.i ∨ n = e.j := by
        have := (active_mark (O := JointName l) {e.i, e.j} n bb).mp (Finset.mem_val.mp hz)
        simpa using this
      have hx : mark e.i e.ex ∈ M := hUmem _ (by rw [hU]; simp)
      have hy : mark e.j e.ey ∈ M := hUmem _ (by rw [hU]; simp)
      have hl : e.left ∈ M := memL _ hLx
      have hr : e.right ∈ M := memR _ hRx
      have hl' : mark e.i (!e.ex) ∈ M := by
        cases hs : e.swap
        · simpa [Twig.Arm.left, hs] using hl
        · simpa [Twig.Arm.right, hs] using hr
      have hr' : mark e.j (!e.ey) ∈ M := by
        cases hs : e.swap
        · simpa [Twig.Arm.right, hs] using hr
        · simpa [Twig.Arm.left, hs] using hl
      change mark n bb ∈ M
      rcases hn with rfl | rfl
      · by_cases hb : bb = e.ex
        · rw [hb]; exact hx
        · have : bb = !e.ex := by cases bb <;> cases h : e.ex <;> simp_all
          rw [this]; exact hl'
      · by_cases hb : bb = e.ey
        · rw [hb]; exact hy
        · have : bb = !e.ey := by cases bb <;> cases h : e.ey <;> simp_all
          rw [this]; exact hr'
  have hcA : Multiset.card (active (O := JointName l) {e.i, e.j}).val = 2 * (l + 1) + 4 := by
    rw [Finset.card_val]; exact card_active_two e.i e.j e.distinct
  exact (Multiset.eq_of_le_of_card_le hle (by rw [hcA]; exact hcard)).symm

private theorem notBoth {l : ℕ} (x : Twig.Label l) (o : JointName l) (k : ℕ) :
    ¬(mark k false ∈ (x ::ₘ (.inl o : Twig.Label l) ::ₘ 0) ∧
      mark k true ∈ (x ::ₘ (.inl o : Twig.Label l) ::ₘ 0)) := by
  rintro ⟨h1, h2⟩
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false, mark, reduceCtorEq] at h1 h2
  subst h1
  simp at h2

private theorem base_facts {l : ℕ} (p : Level) (xL xR : Twig.Label l) (L V : Twig.Tree l)
    (hL : TermShape xL (.inl (none,false)) p L) (hV : TermShape xR (.inl (none,true)) p V)
    (k : ℕ) :
    ¬(CompactTree.fork p (.cons L (.cons V .nil))).shareLeaf (mark k false) (mark k true) ∧
    (CompactTree.fork p (.cons L (.cons V .nil))).sharedLevel (mark k false) (mark k true) =
      p := by
  have h1 := notBoth xL (none,false) k
  have h2 := notBoth xR (none,true) k
  rw [← hL.labels] at h1
  rw [← hV.labels] at h2
  constructor
  · intro h
    simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest] at h
    rcases h with h | h | h
    · exact h1 (GridTree.shareLeaf_names _ _ _ h)
    · exact h2 (GridTree.shareLeaf_names _ _ _ h)
    · exact h
  · simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, h1, h2, ite_false]

private noncomputable def observed {l : ℕ} (i j : ℕ) : Finset (Twig.Label l) :=
  ((active (O := JointName l) {i,j}).erase (.inl (none,false))).erase (.inl (none,true))

private theorem mem_observed_active {l : ℕ} {i j : ℕ} {x : Twig.Label l}
    (hx : x ∈ observed (l := l) i j) : x ∈ active (O := JointName l) {i,j} :=
  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)

set_option maxHeartbeats 1000000 in
private theorem product_const {l : ℕ} {D : Trial} (ht : 0 < D.ρ) (G : JointTest l D.N)
    (hG : IgnoresMovingPair G (none,false) (none,true)) (τ : Fin l → Level) (e : Twig.Arm l)
    (p : Level) (U L V : Twig.Tree l)
    (hU : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0)
    (hL : TermShape e.left (.inl (none,false)) p L)
    (hV : TermShape e.right (.inl (none,true)) p V) :
    productMoment D ht G {e.i,e.j} (shortTwigTree τ e.slot e.side U p L V) =
      productMoment D ht G {e.i,e.j} (shortTwigTree τ e.slot e.side U p
        (.leaf (e.left ::ₘ .inl (none,false) ::ₘ 0))
        (.leaf (e.right ::ₘ .inl (none,true) ::ₘ 0))) := by
  have hL₀ : TermShape e.left (.inl (none,false)) p
      (.leaf (e.left ::ₘ .inl (none,false) ::ₘ 0) : Twig.Tree l) := Or.inl rfl
  have hV₀ : TermShape e.right (.inl (none,true)) p
      (.leaf (e.right ::ₘ .inl (none,true) ::ₘ 0) : Twig.Tree l) := Or.inl rfl
  have hXl : (CompactTree.fork p (.cons L (.cons V .nil))).labels =
      (CompactTree.fork p (.cons (.leaf (e.left ::ₘ .inl (none,false) ::ₘ 0))
        (.cons (.leaf (e.right ::ₘ .inl (none,true) ::ₘ 0)) .nil)) : Twig.Tree l).labels := by
    change L.labels + (V.labels + 0) = _ + (_ + 0)
    rw [hL.labels, hV.labels]
    rfl
  have hlab0 := labels_eq e τ U hU p
  have hlab1 : (shortTwigTree τ e.slot e.side U p L V).labels =
      (active (O := JointName l) {e.i, e.j}).val := by
    rw [← hlab0]
    exact ctx_labels τ (cU e.slot e.side U) (List.finRange l) _ _ hXl
  have hmf : ∀ k w, markedFluctuation D k (shortTwigTree τ e.slot e.side U p L V) w =
      markedFluctuation D k (shortTwigTree τ e.slot e.side U p
        (.leaf (e.left ::ₘ .inl (none,false) ::ₘ 0))
        (.leaf (e.right ::ₘ .inl (none,true) ::ₘ 0))) w := by
    intro k w
    have hb1 := base_facts p e.left e.right L V hL hV k
    have hb0 := base_facts p e.left e.right _ _ hL₀ hV₀ k
    have hs := ctx_share τ (cU e.slot e.side U) (mark k false) (mark k true) (List.finRange l)
      _ _ (iff_of_false hb1.1 hb0.1)
    have hlv := ctx_level τ (cU e.slot e.side U) (mark k false) (mark k true) (List.finRange l)
      _ _ hXl (hb1.2.trans hb0.2.symm)
    rw [← tree_eq, ← tree_eq] at hs hlv
    unfold markedFluctuation
    simp only [hs, hlv]
  unfold productMoment
  simp only [hmf]
  set T₀ : Twig.Tree l := shortTwigTree τ e.slot e.side U p
    (.leaf (e.left ::ₘ .inl (none,false) ::ₘ 0)) (.leaf (e.right ::ₘ .inl (none,true) ::ₘ 0))
    with hT₀
  let M : Finset (Twig.Label l) := observed e.i e.j
  let F₀ : (Twig.Label l → Configuration D.N) → ℝ := fun w =>
    G (old w) * ∏ k ∈ ({e.i,e.j} : Finset ℕ), markedFluctuation D k T₀ w
  let f : Assignment (Configuration D.N) M → ℝ := fun v => F₀ (readAssignment v)
  have hF : F₀ = fun σ => f (fun x => σ x) := by
    funext σ
    let v : Assignment (Configuration D.N) M := fun x => σ x
    have hr : ∀ x ∈ M, readAssignment v x = σ x := fun x hx => read_mem v hx
    change F₀ σ = F₀ (readAssignment v)
    have hGo : G (old σ) = G (old (readAssignment v)) := by
      apply hG
      intro o ha hb
      exact (hr _ (by simp [M, observed, ha, hb])).symm
    have hP : ∀ k ∈ ({e.i,e.j} : Finset ℕ),
        markedFluctuation D k T₀ σ = markedFluctuation D k T₀ (readAssignment v) := by
      intro k hk
      have h0 : mark k false ∈ M := by
        simp only [M, observed, Finset.mem_erase, active_mark]
        exact ⟨by simp [mark], by simp [mark], hk⟩
      have h1 : mark k true ∈ M := by
        simp only [M, observed, Finset.mem_erase, active_mark]
        exact ⟨by simp [mark], by simp [mark], hk⟩
      unfold markedFluctuation atPair
      rw [hr _ h0, hr _ h1]
    change G (old σ) * ∏ k ∈ ({e.i,e.j} : Finset ℕ), markedFluctuation D k T₀ σ =
      G (old (readAssignment v)) *
        ∏ k ∈ ({e.i,e.j} : Finset ℕ), markedFluctuation D k T₀ (readAssignment v)
    rw [hGo, Finset.prod_congr rfl hP]
  change CompactTree.namedEval _ _ _ _ F₀ = CompactTree.namedEval _ _ _ _ F₀
  rw [hF]
  have hcount : ∀ (T : Twig.Tree l), T.labels = (active (O := JointName l) {e.i, e.j}).val →
      ∀ x ∈ M, T.labels.count x = 1 := by
    intro T hT x hx
    rw [hT]
    exact Multiset.count_eq_one_of_mem (active _).nodup
      (Finset.mem_val.mpr (mem_observed_active hx))
  refine namedEval_congr_projected _ _ _ _ _ M f
    (fun x hx => by convert hcount _ hlab1 x hx) (fun x hx => by convert hcount _ hlab0 x hx) ?_
  intro a z
  have hnot (c : Bool) : ∀ σ, indicatorObs (fun _ _ => (1:ℝ)) M a
      (Sum.inl ((none : Option (Fin l)),c)) σ = 1 := by
    intro σ
    have : (Sum.inl (none,c) : Twig.Label l) ∉ M := by
      cases c <;> simp [M, observed]
    simp [indicatorObs, this]
  have hbase : ∀ a' z', conditionalTensor (SKSharp.Thermal.trialCompleted D ht) D.profile.val
      (indicatorObs (fun _ _ => (1:ℝ)) M a) a'
      (CompactTree.fork p (.cons L (.cons V .nil)) : Twig.Tree l) z' =
      conditionalTensor (SKSharp.Thermal.trialCompleted D ht) D.profile.val
      (indicatorObs (fun _ _ => (1:ℝ)) M a) a'
      (CompactTree.fork p (.cons (.leaf (e.left ::ₘ .inl (none,false) ::ₘ 0))
        (.cons (.leaf (e.right ::ₘ .inl (none,true) ::ₘ 0)) .nil)) : Twig.Tree l) z' := by
    intro a' z'
    have e1 := fun y => hL.tensor (SKSharp.Thermal.trialCompleted D ht) D.profile.val _
      (hnot false) y
    have e2 := fun y => hV.tensor (SKSharp.Thermal.trialCompleted D ht) D.profile.val _
      (hnot true) y
    simp only [conditionalTensor, conditionalForestTensor, e1, e2]
  exact ctx_tensor _ _ _ τ (cU e.slot e.side U) (List.finRange l) _ _ hbase 0 z

private theorem run2_congr {X : Type} (w : CompactWeights) (q : ClockLevel)
    (t : CompactTree X) (x y : X) (f g : CompactTree X → ℝ)
    (h : ∀ v : CompactTree X, v.labels = y ::ₘ x ::ₘ t.labels → f v = g v) :
    t.run w q [x,y] f = t.run w q [x,y] g := by
  change CompactTree.choose w x q t (fun u => CompactTree.choose w y q u (fun v => f v)) =
    CompactTree.choose w x q t (fun u => CompactTree.choose w y q u (fun v => g v))
  apply CompactTree.choose_congr_on_labels
  intro u hu
  apply CompactTree.choose_congr_on_labels
  intro v hv
  exact h v (by rw [hv, hu])

private theorem choose_twig_mul {X : Type} (w : CompactWeights) (x y : X) (p : ClockLevel)
    (f g : CompactTree X → ℝ) (c : ℝ)
    (h0 : f (.leaf (x ::ₘ y ::ₘ 0)) = g (.leaf (x ::ₘ y ::ₘ 0)) * c)
    (h1 : ∀ r ∈ Ioc p 1, f (CompactTree.branchAt r x (.leaf (y ::ₘ 0))) =
      g (CompactTree.branchAt r x (.leaf (y ::ₘ 0))) * c) :
    (CompactTree.twig y).choose w x p f = (CompactTree.twig y).choose w x p g * c := by
  change f (.leaf (x ::ₘ y ::ₘ 0)) -
      ∫ r in Ioc p 1, f (CompactTree.branchAt r x (.leaf (y ::ₘ 0))) ∂w.free =
    (g (.leaf (x ::ₘ y ::ₘ 0)) -
      ∫ r in Ioc p 1, g (CompactTree.branchAt r x (.leaf (y ::ₘ 0))) ∂w.free) * c
  rw [h0, setIntegral_congr_fun measurableSet_Ioc h1, integral_mul_const]
  ring

set_option maxHeartbeats 1000000 in
private theorem placed_eq_group {m l : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m)
    (τ : Fin l → Level) (G : JointTest l D.N) (hG : IgnoresMovingPair G (none,false) (none,true))
    (e : Twig.Arm l) (p : Level) :
    (CompactTree.twig e.old).run (CompactWeights.ofFree D.s (freeMeasure D)) (τ e.slot)
        [e.x, e.y] (fun U =>
      (CompactTree.twig (.inl (none,false))).choose (CompactWeights.ofFree D.s (freeMeasure D))
          e.left p fun L =>
        (CompactTree.twig (.inl (none,true))).choose (CompactWeights.ofFree D.s (freeMeasure D))
            e.right p fun V =>
          scalarFactor Q D.profile.val (pair (none,false) (none,true)) {e.i,e.j}
              (shortTwigTree τ e.slot e.side U p L V) *
            productMoment D ht G {e.i,e.j} (shortTwigTree τ e.slot e.side U p L V)) =
      shortTwigGroup D ht Q τ G e.slot e.i e.j e.side e.swap e.ex e.ey p p := by
  unfold shortTwigGroup
  apply run2_congr
  intro U hU
  have hU' : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0 := by
    rw [hU]
    simp only [CompactTree.twig, CompactTree.labels]
    rw [Multiset.cons_swap e.y e.x, Multiset.cons_swap e.y e.old,
      Multiset.cons_swap e.x e.old]
  have hc := fun L V (hL : TermShape e.left (.inl (none,false)) p L)
      (hV : TermShape e.right (.inl (none,true)) p V) =>
    product_const ht G hG τ e p U L V hU' hL hV
  apply choose_twig_mul
  · apply choose_twig_mul
    · rw [hc _ _ (Or.inl rfl) (Or.inl rfl)]
    · intro r hr
      rw [hc _ _ (Or.inl rfl) (Or.inr ⟨r, hr, rfl⟩)]
  · intro r' hr'
    apply choose_twig_mul
    · rw [hc _ _ (Or.inr ⟨r', hr', rfl⟩) (Or.inl rfl)]
    · intro r hr
      rw [hc _ _ (Or.inr ⟨r', hr', rfl⟩) (Or.inr ⟨r, hr, rfl⟩)]

public theorem ShortShiftComplete : SKSharp.ShortShiftCompleteStatement := by
  intro Z _ s a
  refine Eventually.of_forall fun k => Eventually.of_forall fun n => ?_
  intro x _ u _ f w _ hP d l b
  obtain ⟨hL, hE⟩ := hP
  refine (hE d l b).trans ?_
  obtain ⟨-, -, -, -, hT, -⟩ := hL
  filter_upwards [hT] with z hz
  have h := placed_eq_group x.D f.ht.1 f.Q (u.past w z) (u.centered f w z) hz.1 (d.arm l)
    (u.p w.length b z)
  unfold ShortRun.exteriorRun ShortRun.complete
  rw [d.pool]
  exact h

end SKSharp.Short.Proofs
