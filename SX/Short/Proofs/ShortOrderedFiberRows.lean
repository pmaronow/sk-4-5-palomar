module
public import SX.Short.Statements.OrderedZero
public import KCompactRunLinear
public import UQScalarAssignments
public import HeatCubicGroup
public import EnergySpineNamedPlacement
public import HeatNamedReadout
public import KCompactTwigIntegrate
public import KCompactChoiceSupport
public import HeatGridLabels

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology BigOperators

namespace SKSharp.Short.Proofs

open SKSharp.Heat SKSharp.Heat.CompactShape SKSharp.Heat.CompactTree
open SKSharp.Heat.Sites SKSharp.Heat.MarkedNames

private theorem conditionalTensor_leaf_insert_one {N : ℕ} {X : Type}
    (D : AnisotropicSpinModel N) (μ : Paper.ParisiMeasure)
    (F : X → Configuration N → ℝ) (a : ClockLevel) (x old : X)
    (hOld : ∀ σ, F old σ = 1) (z : AnisotropicObservationState N) :
    conditionalTensor D μ F a (.leaf (x ::ₘ old ::ₘ 0)) z =
      conditionalTensor D μ F a (.leaf (x ::ₘ 0)) z := by
  simp [conditionalTensor, SKSharp.Thermal.terminalRead, hOld]

private theorem conditionalTensor_branchAt_insert_one {N : ℕ} {X : Type}
    (D : AnisotropicSpinModel N) (μ : Paper.ParisiMeasure)
    (F : X → Configuration N → ℝ) (a r : ClockLevel) (x old : X)
    (ha : a ≤ r) (hOld : ∀ σ, F old σ = 1) (z : AnisotropicObservationState N) :
    conditionalTensor D μ F a (branchAt r x (.twig old)) z =
      conditionalTensor D μ F a (.leaf (x ::ₘ 0)) z := by
  change conditionalTensor D μ F a
      (.fork r (.cons (.twig old) (.cons (.twig x) .nil))) z = _
  calc
    _ = conditionalTensor D μ F a (.fork r (.cons (.twig x) .nil)) z := by
      simpa only [CompactForest.append] using
        conditionalTensor_prune D μ F a r .nil (.cons (.twig x) .nil) (.twig old)
          (by
            intro y hy σ
            have hyo : y = old := by simpa [CompactTree.twig, CompactTree.labels] using hy
            subst y
            exact hOld σ) z
    _ = conditionalTensor D μ F a (.leaf (x ::ₘ 0)) z :=
      conditionalTensor_unaryLeaf D μ F ha (x ::ₘ 0) z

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
  intro a ha
  apply congrArg (f a * ·)
  rw [conditionalTensor_root, conditionalTensor_root]
  apply integral_congr_ae
  exact .of_forall fun z => by
    have he := h a z
    rw [← htEq, ← huEq] at he
    exact he

private theorem conditionalTensor_shortTwig_congr {N : ℕ}
    (D : AnisotropicSpinModel N) (μ : Paper.ParisiMeasure)
    (F : Name (JointName 1) → Configuration N → ℝ) (q p : ClockLevel) (side : Bool)
    (U : CompactTree (Name (JointName 1))) (x oldL y oldR : Name (JointName 1))
    (L R : CompactTree (Name (JointName 1)))
    (hL : ∀ z, conditionalTensor D μ F p L z =
      conditionalTensor D μ F p (.leaf (x ::ₘ oldL ::ₘ 0)) z)
    (hR : ∀ z, conditionalTensor D μ F p R z =
      conditionalTensor D μ F p (.leaf (y ::ₘ oldR ::ₘ 0)) z) (z : AnisotropicObservationState N) :
    conditionalTensor D μ F 0 (shortTwigTree (fun _ : Fin 1 => q) 0 side U p L R) z =
      conditionalTensor D μ F 0 (shortTwigTree (fun _ : Fin 1 => q) 0 side U p
        (.leaf (x ::ₘ oldL ::ₘ 0)) (.leaf (y ::ₘ oldR ::ₘ 0))) z := by
  simp only [shortTwigTree, List.finRange_succ, List.finRange_zero,
    List.foldr_cons]
  cases side <;> simp [conditionalTensor, conditionalForestTensor, hL, hR]

private def shortObservedNames (i j : ℕ) : Finset (Name (JointName 1)) :=
  {mark i false, mark i true, mark j false, mark j true,
    Sum.inl (some (0 : Fin 1), false), Sum.inl (some (0 : Fin 1), true)}

private noncomputable def shortProjectedPairTest (D : Trial) (G : JointTest 1 D.N)
    (q : Level) (i j : ℕ) (v : Assignment (Configuration D.N) (shortObservedNames i j)) : ℝ :=
  G (fun x => readAssignment v (Sum.inl x)) *
    ∏ k ∈ ({i,j} : Finset ℕ),
      (overlap D.N (readAssignment v (mark k false)) (readAssignment v (mark k true)) -
        expectedSelfOverlap D q)

set_option maxHeartbeats 1000000 in
private theorem productMoment_projected_shortTwig {D : Trial}
    (ht : 0 < D.ρ) (G : JointTest 1 D.N) (hG : IgnoresMovingPair G (none,false) (none,true))
    (q : Level) (i j : ℕ) (hij : i ≠ j)
    (T U : CompactTree (Name (JointName 1)))
    (hT : ∀ x ∈ shortObservedNames i j, T.labels.count x = 1)
    (hU : ∀ x ∈ shortObservedNames i j, U.labels.count x = 1)
    (hTShareI : ¬ T.shareLeaf (mark i false) (mark i true))
    (hTLevelI : T.sharedLevel (mark i false) (mark i true) = q)
    (hTShareJ : ¬ T.shareLeaf (mark j false) (mark j true))
    (hTLevelJ : T.sharedLevel (mark j false) (mark j true) = q)
    (hUShareI : ¬ U.shareLeaf (mark i false) (mark i true))
    (hULevelI : U.sharedLevel (mark i false) (mark i true) = q)
    (hUShareJ : ¬ U.shareLeaf (mark j false) (mark j true))
    (hULevelJ : U.sharedLevel (mark j false) (mark j true) = q)
    (hCT : ∀ a : Assignment (Configuration D.N) (shortObservedNames i j),
      ∀ z : AnisotropicObservationState D.N,
        conditionalTensor (SKSharp.Thermal.trialCompleted D ht) D.profile.val
          (indicatorObs (fun _ _ => (1:ℝ)) (shortObservedNames i j) a) 0 T z =
        conditionalTensor (SKSharp.Thermal.trialCompleted D ht) D.profile.val
          (indicatorObs (fun _ _ => (1:ℝ)) (shortObservedNames i j) a) 0 U z) :
    productMoment D ht G {i,j} T = productMoment D ht G {i,j} U := by
  let M := shortObservedNames i j
  let f : Assignment (Configuration D.N) M → ℝ := shortProjectedPairTest D G q i j
  have hTest (V : CompactTree (Name (JointName 1)))
      (hsi : ¬ V.shareLeaf (mark i false) (mark i true))
      (hli : V.sharedLevel (mark i false) (mark i true) = q)
      (hsj : ¬ V.shareLeaf (mark j false) (mark j true))
      (hlj : V.sharedLevel (mark j false) (mark j true) = q) :
      (fun σ => G (old σ) * ∏ k ∈ ({i,j} : Finset ℕ), markedFluctuation D k V σ) =
        (fun σ => f (fun x => σ x)) := by
    funext σ
    let v : Assignment (Configuration D.N) M := fun x => σ x
    have hAt (x : Name (JointName 1)) (hx : x ∈ M) : readAssignment v x = σ x := by
      exact read_mem v hx
    have hNames : ∀ x : JointName 1, x ≠ (none,false) → x ≠ (none,true) →
        old σ x = readAssignment v (Sum.inl x) := by
      intro x hxa hxb
      rcases x with ⟨o, b⟩
      cases o with
      | none => cases b <;> simp_all
      | some k =>
        have : k = 0 := Subsingleton.elim _ _
        subst k
        change σ (Sum.inl (some (0 : Fin 1), b)) =
          readAssignment v (Sum.inl (some (0 : Fin 1), b))
        exact (read_mem v (by simp [M, shortObservedNames, mark])).symm
    have hG' : G (old σ) = G (fun x => readAssignment v (Sum.inl x)) :=
      hG _ _ hNames
    have hset : ({i,j} : Finset ℕ) = insert i ({j} : Finset ℕ) := by
      ext k
      simp
    have hPairV :
        (∏ k ∈ ({i,j} : Finset ℕ), markedFluctuation D k V σ) =
          (overlap D.N (σ (mark i false)) (σ (mark i true)) - expectedSelfOverlap D q) *
            (overlap D.N (σ (mark j false)) (σ (mark j true)) - expectedSelfOverlap D q) := by
      rw [hset, Finset.prod_insert (by simpa using hij)]
      simp [Finset.prod_singleton, markedFluctuation, hsi, hli, hsj, hlj, atPair]
    have hi₀ : readAssignment v (mark i false) = σ (mark i false) := by
      apply hAt
      simp [M, shortObservedNames, mark]
    have hi₁ : readAssignment v (mark i true) = σ (mark i true) := by
      apply hAt
      simp [M, shortObservedNames, mark]
    have hj₀ : readAssignment v (mark j false) = σ (mark j false) := by
      apply hAt
      simp [M, shortObservedNames, mark]
    have hj₁ : readAssignment v (mark j true) = σ (mark j true) := by
      apply hAt
      simp [M, shortObservedNames, mark]
    have hPairRead :
        (∏ k ∈ ({i,j} : Finset ℕ),
          (overlap D.N (readAssignment v (mark k false)) (readAssignment v (mark k true)) -
            expectedSelfOverlap D q)) =
          (overlap D.N (σ (mark i false)) (σ (mark i true)) - expectedSelfOverlap D q) *
            (overlap D.N (σ (mark j false)) (σ (mark j true)) - expectedSelfOverlap D q) := by
      rw [hset, Finset.prod_insert (by simpa using hij)]
      simp [Finset.prod_singleton, hi₀, hi₁, hj₀, hj₁]
    dsimp [f, shortProjectedPairTest, v]
    rw [hG', hPairV, hPairRead]
  have hFT := hTest T hTShareI hTLevelI hTShareJ hTLevelJ
  have hFU := hTest U hUShareI hULevelI hUShareJ hULevelJ
  unfold productMoment
  rw [hFT, hFU]
  exact namedEval_congr_projected (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s T U M f
    (fun x hx => by convert hT x hx) (fun x hx => by convert hU x hx) hCT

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

private theorem shortTwigTree_one (q p : Level) (side : Bool)
    (U L V : CompactTree (Name (JointName 1))) :
    shortTwigTree (fun _ : Fin 1 => q) 0 side U p L V =
      .fork q (.cons (if side = false then U else CompactTree.twig (.inl (some 0,false)))
        (.cons (if side = true then U else CompactTree.twig (.inl (some 0,true)))
          (.cons (.fork p (.cons L (.cons V .nil))) .nil))) := by
  cases side <;> simp [shortTwigTree, List.finRange_succ]

private theorem fork_sep {X : Type} (x y : X) (q : ClockLevel) (t1 t2 t3 : CompactTree X)
    (h1 : ¬(x ∈ t1.labels ∧ y ∈ t1.labels)) (h2 : ¬(x ∈ t2.labels ∧ y ∈ t2.labels))
    (h3 : ¬(x ∈ t3.labels ∧ y ∈ t3.labels)) :
    ¬(CompactTree.fork q (.cons t1 (.cons t2 (.cons t3 .nil)))).shareLeaf x y ∧
      (CompactTree.fork q (.cons t1 (.cons t2 (.cons t3 .nil)))).sharedLevel x y = q := by
  constructor
  · intro h
    simp only [CompactTree.shareLeaf, CompactTree.shareLeafForest] at h
    rcases h with h | h | h | h
    · exact h1 (GridTree.shareLeaf_names x y _ h)
    · exact h2 (GridTree.shareLeaf_names x y _ h)
    · exact h3 (GridTree.shareLeaf_names x y _ h)
    · exact h
  · simp only [CompactTree.sharedLevel, CompactTree.sharedLevelForest, h1, h2, h3, ite_false]

private abbrev lName (i j : ℕ) (swap ex ey : Bool) : Name (JointName 1) :=
  if swap then mark j (!ey) else mark i (!ex)

private abbrev rName (i j : ℕ) (swap ex ey : Bool) : Name (JointName 1) :=
  if swap then mark i (!ex) else mark j (!ey)

set_option maxHeartbeats 1000000 in
private theorem tree_facts (i j : ℕ) (hij : i ≠ j) (side swap ex ey : Bool) (q p : Level)
    (U L V : CompactTree (Name (JointName 1)))
    (hU : U.labels = .inl (some 0,side) ::ₘ mark i ex ::ₘ mark j ey ::ₘ 0)
    (hL : L.labels = lName i j swap ex ey ::ₘ .inl (none,false) ::ₘ 0)
    (hV : V.labels = rName i j swap ex ey ::ₘ .inl (none,true) ::ₘ 0) :
    let T := shortTwigTree (fun _ : Fin 1 => q) 0 side U p L V
    T.labels.Nodup ∧ (∀ x ∈ shortObservedNames i j, x ∈ T.labels) ∧
      (¬T.shareLeaf (mark i false) (mark i true) ∧
        T.sharedLevel (mark i false) (mark i true) = q) ∧
      (¬T.shareLeaf (mark j false) (mark j true) ∧
        T.sharedLevel (mark j false) (mark j true) = q) := by
  intro T
  have hji : j ≠ i := fun h => hij h.symm
  have hT : T = _ := shortTwigTree_one q p side U L V
  rw [hT]
  refine ⟨?_, ?_, fork_sep _ _ _ _ _ _ ?_ ?_ ?_, fork_sep _ _ _ _ _ _ ?_ ?_ ?_⟩ <;>
    cases side <;> cases swap <;> cases ex <;> cases ey <;>
    simp [hU, hL, hV, lName, rName, CompactTree.twig, CompactTree.labels,
      CompactTree.forestLabels, shortObservedNames, mark, hij, hji]

private def TermShape (x y : Name (JointName 1)) (p : Level)
    (L : CompactTree (Name (JointName 1))) : Prop :=
  L = .leaf (x ::ₘ y ::ₘ 0) ∨ ∃ r ∈ Ioc p 1, L = CompactTree.branchAt r x (.leaf (y ::ₘ 0))

private theorem TermShape.labels {x y : Name (JointName 1)} {p : Level}
    {L : CompactTree (Name (JointName 1))} (h : TermShape x y p L) :
    L.labels = x ::ₘ y ::ₘ 0 := by
  rcases h with rfl | ⟨r, _, rfl⟩
  · rfl
  · simp only [CompactTree.branchAt, CompactTree.twig, CompactTree.labels,
      CompactTree.forestLabels, add_zero, Multiset.cons_add, zero_add]
    exact Multiset.cons_swap y x 0

private theorem TermShape.tensor {N : ℕ} {x y : Name (JointName 1)} {p : Level}
    {L : CompactTree (Name (JointName 1))} (h : TermShape x y p L)
    (D : AnisotropicSpinModel N) (μ : Paper.ParisiMeasure)
    (F : Name (JointName 1) → Configuration N → ℝ) (hy : ∀ σ, F y σ = 1)
    (z : AnisotropicObservationState N) :
    conditionalTensor D μ F p L z = conditionalTensor D μ F p (.leaf (x ::ₘ y ::ₘ 0)) z := by
  rcases h with rfl | ⟨r, hr, rfl⟩
  · rfl
  · rw [conditionalTensor_leaf_insert_one D μ F p x y hy z]
    exact conditionalTensor_branchAt_insert_one D μ F p r x y hr.1.le hy z

set_option maxHeartbeats 1000000 in
private theorem product_const {D : Trial} (ht : 0 < D.ρ) (G : JointTest 1 D.N)
    (hG : IgnoresMovingPair G (none,false) (none,true))
    (i j : ℕ) (hij : i ≠ j) (side swap ex ey : Bool) (q p : Level)
    (U L V : CompactTree (Name (JointName 1)))
    (hU : U.labels = .inl (some 0,side) ::ₘ mark i ex ::ₘ mark j ey ::ₘ 0)
    (hL : TermShape (lName i j swap ex ey) (.inl (none,false)) p L)
    (hV : TermShape (rName i j swap ex ey) (.inl (none,true)) p V) :
    productMoment D ht G {i,j} (shortTwigTree (fun _ : Fin 1 => q) 0 side U p L V) =
      productMoment D ht G {i,j} (shortTwigTree (fun _ : Fin 1 => q) 0 side U p
        (.leaf (lName i j swap ex ey ::ₘ .inl (none,false) ::ₘ 0))
        (.leaf (rName i j swap ex ey ::ₘ .inl (none,true) ::ₘ 0))) := by
  obtain ⟨hn1, hm1, ⟨hs1, hl1⟩, ⟨hs2, hl2⟩⟩ :=
    tree_facts i j hij side swap ex ey q p U L V hU hL.labels hV.labels
  obtain ⟨hn0, hm0, ⟨hs3, hl3⟩, ⟨hs4, hl4⟩⟩ :=
    tree_facts i j hij side swap ex ey q p U
      (.leaf (lName i j swap ex ey ::ₘ .inl (none,false) ::ₘ 0))
      (.leaf (rName i j swap ex ey ::ₘ .inl (none,true) ::ₘ 0)) hU rfl rfl
  apply productMoment_projected_shortTwig ht G hG q i j hij _ _
    (fun x hx => Multiset.count_eq_one_of_mem hn1 (hm1 x hx))
    (fun x hx => Multiset.count_eq_one_of_mem hn0 (hm0 x hx))
    hs1 hl1 hs2 hl2 hs3 hl3 hs4 hl4
  intro a z
  have hnot (o : Option (Fin 1)) (c : Bool) (ho : o = none) :
      ∀ σ, indicatorObs (fun _ _ => (1:ℝ)) (shortObservedNames i j) a
        (Sum.inl (o,c)) σ = 1 := by
    subst ho
    intro σ
    have : (Sum.inl (none,c) : Name (JointName 1)) ∉ shortObservedNames i j := by
      cases c <;> simp [shortObservedNames, mark]
    simp [indicatorObs, this]
  exact conditionalTensor_shortTwig_congr _ _ _ q p side U _ _ _ _ L V
    (fun z => hL.tensor _ _ _ (hnot none false rfl) z)
    (fun z => hV.tensor _ _ _ (hnot none true rfl) z) z

set_option maxHeartbeats 1000000 in
private theorem placed_eq_group {m : ℕ} (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m)
    (G : JointTest 1 D.N) (hG : IgnoresMovingPair G (none,false) (none,true))
    (i j : ℕ) (hij : i ≠ j) (side swap ex ey : Bool) (q p : Level) :
    (CompactTree.twig (.inl (some 0,side) : Name (JointName 1))).run
        (CompactWeights.ofFree D.s (freeMeasure D)) q [mark i ex, mark j ey] (fun U =>
      (CompactTree.twig (.inl (none,false))).choose (CompactWeights.ofFree D.s (freeMeasure D))
          (lName i j swap ex ey) p fun L =>
        (CompactTree.twig (.inl (none,true))).choose (CompactWeights.ofFree D.s (freeMeasure D))
            (rName i j swap ex ey) p fun V =>
          scalarFactor Q D.profile.val (pair (none,false) (none,true)) {i,j}
              (shortTwigTree (fun _ => q) 0 side U p L V) *
            productMoment D ht G {i,j} (shortTwigTree (fun _ => q) 0 side U p L V)) =
      shortTwigGroup D ht Q (fun _ => q) G 0 i j side swap ex ey p p := by
  unfold shortTwigGroup
  apply run2_congr
  intro U hU
  have hU' : U.labels = .inl (some 0,side) ::ₘ mark i ex ::ₘ mark j ey ::ₘ 0 := by
    rw [hU]
    simp only [CompactTree.twig, CompactTree.labels]
    rw [Multiset.cons_swap (mark j ey) (mark i ex), Multiset.cons_swap (mark j ey) (Sum.inl _),
      Multiset.cons_swap (mark i ex) (Sum.inl _)]
  have hc := fun L V (hL : TermShape (lName i j swap ex ey) (.inl (none,false)) p L)
      (hV : TermShape (rName i j swap ex ey) (.inl (none,true)) p V) =>
    product_const ht G hG i j hij side swap ex ey q p U L V hU' hL hV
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

public theorem ShortOrderedFiberRows : SKSharp.ShortOrderedFiberRowsStatement := by
  intro s n d k hk e hPlaced l b
  refine (hPlaced l b).trans (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨side, swap, ex, ey⟩ := l
  have hG : IgnoresMovingPair (d.G z) (none,false) (none,true) := by
    intro w w' h
    simp only [ShortOrderedData.G, shortTieClip]
    rw [h (some 0,false) (by simp) (by simp), h (some 0,true) (by simp) (by simp)]
  have key := placed_eq_group d.D d.f.ht.1 d.Q (d.G z) hG e.i e.j e.neq side swap ex ey
    z.2 (shortOrderedEnd b z)
  unfold ShortOrderedData.placed ShortOrderedData.twig
  rw [e.pool]
  exact key

end SKSharp.Short.Proofs
