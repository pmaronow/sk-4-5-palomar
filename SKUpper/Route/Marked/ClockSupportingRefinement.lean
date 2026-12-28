module
public import SKUpper.Route.Marked.ClockHeatSupport
public import SKUpper.MarkedAdapters.RetainedHeatCurves
public import FourPapersCommon.FiniteObservationRefinementLeafGeometry
import all SKUpper.MarkedAdapters.RetainedFiveGaussianV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SKUpper.Route.MarkedHeat

open private sourceMesh_tree_eq from SKUpper.MarkedAdapters.RetainedFiveGaussianV4

structure ClockRefinementGrid {fixed : Set Level} (M : RetainedMesh fixed) (j : ℕ) where
  depth : ℕ
  level : ℕ → Level
  antitone : Antitone level
  top : level 0 = 1
  bottom : level depth = 0
  gaps : ∀ r < depth, Disjoint (range (M.round j)) (Ioo (level (r+1)) (level r))

theorem clockRefinementGrid_exists {fixed : Set Level} (M : RetainedMesh fixed) {k : ℕ}
    (G : OriginalTree k) (j : ℕ) : Nonempty (ClockRefinementGrid M j) := by
  obtain ⟨q,d,_,hq,h₀,hd,_,_,_,_,hGap⟩ := retainedProfile_supportingMeshV3 M G j
  exact ⟨⟨d,q,hq,h₀,hd,hGap⟩⟩

namespace ClockRefinementGrid

variable {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ} (C : ClockRefinementGrid M j)

def refinedLevel (q : ℕ → Level) (n : ℕ) : Level :=
  let p := n/(C.depth+2)
  let r := n%(C.depth+2)
  if r=0 then q p else max (q (p+1)) (min (q p) (C.level (r-1)))

def padding : ℕ → ℕ := fun _ => C.depth+1

theorem refinementDepth (n : ℕ) : observationRefinementDepth C.padding n = (C.depth+2)*n := by
  induction n with
  | zero => simp [observationRefinementDepth]
  | succ n ih =>
    rw [observationRefinementDepth,ih,Nat.mul_succ]
    simp [padding,Nat.add_assoc]

private theorem block {q : ℕ → Level} (p r : ℕ) (hr : r < C.depth+2) :
    C.refinedLevel q (r+(C.depth+2)*p) =
      if r=0 then q p else max (q (p+1)) (min (q p) (C.level (r-1))) := by
  simp [refinedLevel,Nat.add_mul_div_left _ _ (show 0 < C.depth+2 by omega),
    Nat.div_eq_of_lt hr,Nat.mod_eq_of_lt hr]

theorem oldLevel {q : ℕ → Level} (p : ℕ) : C.refinedLevel q ((C.depth+2)*p) = q p := by
  simpa only [zero_add,ite_true] using C.block (q:=q) p 0 (by omega)

theorem firstRefinedLevel {q : ℕ → Level} (hq : Antitone q) (h₀ : q 0 = 1) :
    C.refinedLevel q 1 = 1 := by
  have h := C.block (q:=q) 0 1 (by omega)
  simpa [C.top,h₀,max_eq_right ((hq (Nat.zero_le 1)).trans_eq h₀)] using h

private theorem blockBounds {q : ℕ → Level} (hq : Antitone q) (n : ℕ) :
    q (n/(C.depth+2)+1) ≤ C.refinedLevel q n ∧ C.refinedLevel q n ≤ q (n/(C.depth+2)) := by
  unfold refinedLevel
  dsimp only
  split
  · exact ⟨hq (Nat.le_succ _),le_rfl⟩
  · exact ⟨le_max_left _ _,max_le (hq (Nat.le_succ _)) (min_le_left _ _)⟩

theorem refinedLevel_antitone {q : ℕ → Level} (hq : Antitone q) : Antitone (C.refinedLevel q) := by
  intro n m hnm
  have hdiv : n/(C.depth+2) ≤ m/(C.depth+2) := Nat.div_le_div_right hnm
  rcases hdiv.eq_or_lt with he | hh
  · have hmod : n%(C.depth+2) ≤ m%(C.depth+2) := by
      have hn := Nat.mod_add_div n (C.depth+2)
      have hm := Nat.mod_add_div m (C.depth+2)
      rw [he] at hn
      omega
    unfold refinedLevel
    dsimp only
    rw [he]
    by_cases hn : n%(C.depth+2)=0
    · simp only [hn,ite_true]
      split
      · exact le_rfl
      · exact max_le (hq (Nat.le_succ _)) (min_le_left _ _)
    have hm : m%(C.depth+2) ≠ 0 := by omega
    simp only [hn,hm,ite_false]
    exact max_le_max_left _ (min_le_min_left _ (C.antitone (Nat.sub_le_sub_right hmod 1)))
  · exact (C.blockBounds hq m).2.trans ((hq (Nat.succ_le_of_lt hh)).trans (C.blockBounds hq n).1)

theorem refinedLevel_gaps {q : ℕ → Level} (hq : Antitone q) (n : ℕ) :
    Disjoint (range (M.round j)) (Ioo (C.refinedLevel q (n+1)) (C.refinedLevel q n)) := by
  let p := n/(C.depth+2)
  let r := n%(C.depth+2)
  have hr : r < C.depth+2 := Nat.mod_lt _ (by omega)
  have hn : r+(C.depth+2)*p = n := Nat.mod_add_div _ _
  have hs : (r+1)+(C.depth+2)*p = n+1 := by omega
  by_cases hb : r+1 < C.depth+2
  · rw [← hs, ← hn, C.block (q:=q) p r hr, C.block (q:=q) p (r+1) hb]
    by_cases hz : r = 0
    · subst r
      have ht : max (q (p+1)) (min (q p) (C.level 0)) = q p := by
        rw [C.top,min_eq_left (show q p ≤ (1:Level) from (q p).property.2),max_eq_right (hq (Nat.le_succ _))]
      simp [hz,ht]
    simp only [hz,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    apply Set.disjoint_left.mpr
    intro z hz ha
    have hlo : q (p+1) < z := (le_max_left _ _).trans_lt ha.1
    have hhi : z < q p := ha.2.trans_le (max_le (hq (Nat.le_succ _)) (min_le_left _ _))
    have low : C.level r < z := by
      rcases min_lt_iff.mp ((le_max_right _ _).trans_lt ha.1) with e | e
      · exact (hhi.not_ge e.le).elim
      · exact e
    have high : z < C.level (r-1) := by
      rcases lt_max_iff.mp ha.2 with e | e
      · exact (hlo.not_ge e.le).elim
      · exact e.trans_le (min_le_right _ _)
    have hr' : r-1 < C.depth := by omega
    have er : r-1+1 = r := by omega
    exact (Set.disjoint_left.mp (C.gaps _ hr')) hz ⟨by rw [er]; exact low,high⟩
  have hlast : r = C.depth+1 := by omega
  have he : n+1 = (C.depth+2)*(p+1) := by
    rw [Nat.mul_succ]
    omega
  rw [he,C.oldLevel,← hn,C.block (q:=q) p r hr,hlast]
  have hd : max (q (p+1)) (min (q p) (C.level C.depth)) = q (p+1) := by
    rw [C.bottom,min_eq_right (show (0:Level) ≤ q p from (q p).property.1),
      max_eq_left (show (0:Level) ≤ q (p+1) from (q (p+1)).property.1)]
  simp [hd]

private theorem padLeaf_surjective {d : ℕ} (T : FiniteTerminalGenealogy d) (n : ℕ) :
    Function.Surjective (observationPadLeafEmbed T n) := by
  induction n with
  | zero => exact Function.surjective_id
  | succ n ih => exact ih

theorem refineLeaf_surjective (p : ℕ → ℕ) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    Function.Surjective (observationRefinementLeafEmbed p T) := by
  induction T with
  | leaf => exact Function.surjective_id
  | advance T ih => exact (padLeaf_surjective _ _).comp ih
  | fork T U ihT ihU =>
    rintro (x|y)
    · obtain ⟨w,rfl⟩ := ihT x
      exact ⟨.inl w,rfl⟩
    · obtain ⟨w,rfl⟩ := ihU y
      exact ⟨.inr w,rfl⟩

def refine {k : ℕ} (G : OriginalTree k) : OriginalTree k where
  depth := observationRefinementDepth C.padding G.depth
  tree := observationRefineTree C.padding G.tree
  level := C.refinedLevel G.level
  schedule := ⟨C.refinedLevel_antitone G.schedule.1,
    (by simpa only [Nat.mul_zero] using (C.oldLevel (q:=G.level) 0).trans G.schedule.2.1),
    (by rw [C.refinementDepth,C.oldLevel,G.schedule.2.2])⟩
  labels := G.labels.trans (Equiv.ofBijective (observationRefinementLeafEmbed C.padding G.tree)
    ⟨observationRefinementLeafEmbed_injective _ _,refineLeaf_surjective _ _⟩)

theorem refine_sameMeets {k : ℕ} (G : OriginalTree k) (i l : Fin k) :
    meetLevel (C.refine G).level ((C.refine G).labels i) ((C.refine G).labels l) =
      meetLevel G.level (G.labels i) (G.labels l) := by
  change C.refinedLevel G.level (observationCommonLevel (observationRefineTree C.padding G.tree)
    (observationRefinementLeafEmbed C.padding G.tree (G.labels i))
    (observationRefinementLeafEmbed C.padding G.tree (G.labels l))) = _
  rw [observationRefinementLeafEmbed_commonLevel,C.refinementDepth,C.oldLevel]
  rfl

end ClockRefinementGrid

def sourceClockRefinement {k : ℕ} (G : OriginalTree k) (j : ℕ) : ClockRefinementGrid (sourceMesh G) j :=
  Classical.choice (clockRefinementGrid_exists (sourceMesh G) G j)

theorem sourceClockRefinement_support {k : ℕ} (G : OriginalTree k) (j : ℕ) :
    let C := sourceClockRefinement G j
    let W := C.refine G
    W.level 1 = 1 ∧
      (∀ i l, meetLevel W.level (W.labels i) (W.labels l) =
        meetLevel ((sourceMesh G).tree G j).level (((sourceMesh G).tree G j).labels i)
          (((sourceMesh G).tree G j).labels l)) ∧
      ∀ n < W.depth, Disjoint (range ((sourceMesh G).round j)) (Ioo (W.level (n+1)) (W.level n)) := by
  intro C W
  refine ⟨C.firstRefinedLevel G.schedule.1 G.schedule.2.1,fun i l => ?_,fun n _ => C.refinedLevel_gaps G.schedule.1 n⟩
  rw [sourceMesh_tree_eq]
  exact C.refine_sameMeets G i l

end SKUpper.Route.MarkedHeat
