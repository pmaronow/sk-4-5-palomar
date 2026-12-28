module
public import SKUpper.Route.Marked.ThirdNativeThreeChild
public import SKUpper.Route.Marked.ThirdNativeColorCut

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

def threeColorRoster {A : Type*} (p : Fin 3 → A) (color : Fin 3 → Fin 2)
    (high : Fin 2 → List A) (c : Fin 2) : List A :=
  (([0,1,2] : List (Fin 3)).filter fun i => decide (color i = c)).map p ++ high c

theorem three_odd_class {A : Type*} [DecidableEq A] (f : Fin 3 → A) :
    ∃ j, (-1 : ℝ)^(([0,1,2] : List (Fin 3)).countP fun i => decide (f i = f j)) = -1 := by
  by_cases h : f 0 = f 1
  · refine ⟨2,?_⟩
    by_cases g : f 1 = f 2 <;> norm_num [h,g]
  · by_cases g : f 0 = f 2
    · refine ⟨1,?_⟩
      simp [← g,h]
    · refine ⟨0,?_⟩
      simp [Ne.symm g,Ne.symm h]

def TwoColorCutOn (D : Trial) : Prop :=
  ∀ {k : ℕ} (H : HistoryTree k) (cut : ForkCut H.original.tree)
    (P : Fin 2 → List (Fin k × Fin k)) (c : Fin 2), (P c).length ≤ 4 →
    (∀ p ∈ labeledCutPairs H.original (P c), (cut.side p.1).isSome = (cut.side p.2).isSome) →
    (-1 : ℝ)^((labeledCutPairs H.original (P c)).countP fun p =>
      decide (cut.side p.1 ≠ cut.side p.2)) = -1 →
    |originalTestValue D (sourceFace 0 0) H.original (fun σ =>
      pairBitProduct (P 0) (fun i => σ i (probeSite D 0)) *
      pairBitProduct (P 1) (fun i => σ i (probeSite D 1)))| ≤
      cutCost D 8 * (varianceMap D (H.original.level cut.index) : ℝ)

theorem threeColors_or_threeChildren_of_cut {D : Trial} (payCut : TwoColorCutOn D)
    {k : ℕ} (H : HistoryTree k) (occ : Fin 3 → Fin k × Fin k) (color : Fin 3 → Fin 2)
    (high : Fin 2 → List (Fin k × Fin k)) (z : Level)
    (distinct : ∀ i, (occ i).1 ≠ (occ i).2)
    (low : ∀ i, pairMeet H.original (occ i) = z)
    (higher : ∀ c, ∀ p ∈ high c, z < pairMeet H.original p)
    (hSize : ∀ c, (threeColorRoster occ color high c).length ≤ 4) :
    let P := threeColorRoster occ color high
    |originalTestValue D (sourceFace 0 0) H.original (fun σ =>
      pairBitProduct (P 0) (fun i => σ i (probeSite D 0)) *
      pairBitProduct (P 1) (fun i => σ i (probeSite D 1)))| ≤ cutCost D 8 * (varianceMap D z : ℝ) ∨
      ThreeChildrenAt H.original.level H.original.tree z := by
  classical
  intro P
  by_cases many : ThreeChildrenAt H.original.level H.original.tree z
  · exact Or.inr many
  left
  let G := H.original
  let x := fun p : Fin k × Fin k => G.labels p.1
  let y := fun p : Fin k × Fin k => G.labels p.2
  let key (i : Fin 3) := (color i, pairForkPath G.tree (x (occ i)) (y (occ i)))
  obtain ⟨j,odd⟩ := three_odd_class key
  obtain ⟨cut,hcut⟩ := exists_crossing_cut G.tree (x (occ j)) (y (occ j)) (G.labels.injective.ne (distinct j))
  have hj : G.level cut.index = z :=
    (congrArg G.level (cut.common_of_crosses _ _ hcut).symm).trans (low j)
  have hpath := (cut.crosses_iff_path _ _).mp hcut
  let crossing := fun p : Fin k × Fin k => decide (cut.side (x p) ≠ cut.side (y p))
  have loc (p : Fin k × Fin k) (hp : z ≤ pairMeet G p) : (cut.side (x p)).isSome = (cut.side (y p)).isSome := by
    apply (cut.located_or_three G.level G.schedule.1 _ _ hcut (x p) (y p) (hj ▸ hp)).resolve_right
    simpa only [hj] using many
  have hcross (i : Fin 3) : (cut.side (x (occ i)) ≠ cut.side (y (occ i))) ↔
      pairForkPath G.tree (x (occ i)) (y (occ i)) = pairForkPath G.tree (x (occ j)) (y (occ j)) := by
    rw [hpath]
    exact (cut.ne_iff_crosses_of_located _ _ (loc _ (low i).ge)).trans (cut.crosses_iff_path _ _)
  have hhigh : (high (color j)).countP crossing = 0 := by
    refine List.countP_eq_zero.mpr (fun p hp => ?_)
    dsimp only [crossing]
    rw [decide_eq_true_eq,cut.ne_iff_crosses_of_located _ _ (loc _ (higher _ _ hp).le)]
    exact cut.not_crosses_of_above G.level _ _ (hj ▸ higher _ _ hp)
  have hcon (i : Fin 3) :
      (crossing (occ i) && decide (color i = color j)) = decide (key i = key j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,key,Prod.mk.injEq,crossing,hcross,and_comm]
  have rosters (p : Fin k × Fin k) (hp : p ∈ P (color j)) : z ≤ pairMeet G p := by
    rcases List.mem_append.mp hp with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (low i).ge
    · exact (higher _ _ h).le
  rw [← hj]
  apply payCut H cut P (color j) (hSize _)
  · intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact loc _ (rosters r hr)
  · change (-1:ℝ)^((labeledCutPairs G (P (color j))).countP _) = -1
    have heq : (labeledCutPairs G (P (color j))).countP (fun p => decide (cut.side p.1 ≠ cut.side p.2)) =
        (P (color j)).countP crossing := List.countP_map
    rw [heq]
    change (-1:ℝ)^((((([0,1,2] : List (Fin 3)).filter fun i => decide (color i = color j)).map occ) ++
      high (color j)).countP crossing) = -1
    rw [List.countP_append,hhigh,Nat.add_zero,List.countP_map,List.countP_filter]
    simpa only [Function.comp_apply,hcon] using odd

theorem threeColors_or_threeChildren {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {k : ℕ} (H : HistoryTree k) (occ : Fin 3 → Fin k × Fin k) (color : Fin 3 → Fin 2)
    (high : Fin 2 → List (Fin k × Fin k)) (z : Level)
    (distinct : ∀ i, (occ i).1 ≠ (occ i).2)
    (low : ∀ i, pairMeet H.original (occ i) = z)
    (higher : ∀ c, ∀ p ∈ high c, z < pairMeet H.original p)
    (hSize : ∀ c, (threeColorRoster occ color high c).length ≤ 4) :
    let P := threeColorRoster occ color high
    |originalTestValue D (sourceFace 0 0) H.original (fun σ =>
      pairBitProduct (P 0) (fun i => σ i (probeSite D 0)) *
      pairBitProduct (P 1) (fun i => σ i (probeSite D 1)))| ≤ cutCost D 8 * (varianceMap D z : ℝ) ∨
      ThreeChildrenAt H.original.level H.original.tree z :=
  threeColors_or_threeChildren_of_cut (zeroColors_pairs_abs_le_cut dom clock mass)
    H occ color high z distinct low higher hSize

end SKUpper.Route.MarkedHeat.ThirdNative
