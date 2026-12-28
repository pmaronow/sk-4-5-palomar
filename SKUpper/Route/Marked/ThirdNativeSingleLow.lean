module
public import SKUpper.Route.Marked.ThirdNativeThreeColors

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy QuantitativePaper
namespace SKUpper.Route.MarkedHeat.ThirdNative

def addColorPair {A : Type*} (p : A) (c : Fin 2) (high : Fin 2 → List A) (j : Fin 2) : List A :=
  if j = c then p :: high j else high j

theorem oneColor_or_threeChildren_of_cut {D : Trial} (payCut : TwoColorCutOn D)
    {k : ℕ} (H : HistoryTree k) (p : Fin k × Fin k) (hp : p.1 ≠ p.2) (c : Fin 2)
    (high : Fin 2 → List (Fin k × Fin k)) (higher : ∀ j, ∀ r ∈ high j, pairMeet H.original p < pairMeet H.original r)
    (hSize : (high c).length ≤ 3) :
    let G := H.original
    let z := pairMeet G p
    let P := addColorPair p c high
    |originalTestValue D (sourceFace 0 0) G (fun σ =>
      pairBitProduct (P 0) (fun i => σ i (probeSite D 0)) *
      pairBitProduct (P 1) (fun i => σ i (probeSite D 1)))| ≤ cutCost D 8 * (varianceMap D z : ℝ) ∨
      ThreeChildrenAt G.level G.tree z := by
  classical
  intro G z P
  by_cases hm : ThreeChildrenAt G.level G.tree z
  · exact Or.inr hm
  left
  obtain ⟨cut,hh⟩ := exists_crossing_cut G.tree _ _ (G.labels.injective.ne hp)
  have hz : G.level cut.index = z := congrArg G.level (cut.common_of_crosses _ _ hh).symm
  have hne : ¬ ThreeChildrenAt G.level G.tree (G.level cut.index) := hz.symm ▸ hm
  have hloc (r : Fin k × Fin k) (hr : r ∈ high c) :
      (cut.side (G.labels r.1)).isSome = (cut.side (G.labels r.2)).isSome :=
    (cut.located_or_three G.level G.schedule.1 _ _ hh _ _ (hz ▸ (higher _ _ hr).le)).resolve_right hne
  have eq (r : Fin k × Fin k) (hr : r ∈ high c) : cut.side (G.labels r.1) = cut.side (G.labels r.2) := by
    by_contra hn
    exact cut.not_crosses_of_above G.level _ _ (hz ▸ higher _ _ hr)
      ((cut.ne_iff_crosses_of_located _ _ (hloc _ hr)).mp hn)
  have hpP : P c = p::high c := by simp [P,addColorPair]
  rw [← hz]
  apply payCut H cut P c
  · rw [hpP,List.length_cons]
    omega
  · intro xy hxy
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxy
    rw [hpP,List.mem_cons] at hr
    rcases hr with rfl|hr
    · exact hh.1.trans hh.2.1.symm
    · exact hloc _ hr
  · have hHigh : (labeledCutPairs G (high c)).countP (fun xy => decide (cut.side xy.1 ≠ cut.side xy.2)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro xy hxy
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hxy
      simp [eq r hr]
    change (-1:ℝ) ^ ((labeledCutPairs G (P c)).countP _) = -1
    rw [hpP]
    change (-1:ℝ) ^ (((G.labels p.1,G.labels p.2) :: labeledCutPairs G (high c)).countP _) = -1
    rw [List.countP_cons,hHigh]
    simp [hh.2.2]

theorem oneColor_or_threeChildren {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    {k : ℕ} (H : HistoryTree k) (p : Fin k × Fin k) (hp : p.1 ≠ p.2) (c : Fin 2)
    (high : Fin 2 → List (Fin k × Fin k)) (higher : ∀ j, ∀ r ∈ high j, pairMeet H.original p < pairMeet H.original r)
    (hSize : (high c).length ≤ 3) :
    let G := H.original
    let z := pairMeet G p
    let P := addColorPair p c high
    |originalTestValue D (sourceFace 0 0) G (fun σ =>
      pairBitProduct (P 0) (fun i => σ i (probeSite D 0)) *
      pairBitProduct (P 1) (fun i => σ i (probeSite D 1)))| ≤ cutCost D 8 * (varianceMap D z : ℝ) ∨
      ThreeChildrenAt G.level G.tree z :=
  oneColor_or_threeChildren_of_cut (zeroColors_pairs_abs_le_cut dom clock mass)
    H p hp c high higher hSize

end SKUpper.Route.MarkedHeat.ThirdNative
