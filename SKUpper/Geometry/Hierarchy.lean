module
public import SKUpper.Geometry.ReserveWindows
public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical BigOperators

namespace SKUpper

def midpointLevel (c : OwnedInterval) : Level :=
  ⟨((c.lo : ℝ) + (c.hi : ℝ)) / 2, by
    constructor
    · linarith [c.lo.property.1, c.hi.property.1]
    · linarith [c.lo.property.2, c.hi.property.2]⟩

theorem lo_le_midpointLevel (c : OwnedInterval) : c.lo ≤ midpointLevel c := by
  change (c.lo : ℝ) ≤ ((c.lo : ℝ) + (c.hi : ℝ)) / 2
  have h : (c.lo : ℝ) ≤ (c.hi : ℝ) := c.ordered
  linarith

theorem midpointLevel_le_hi (c : OwnedInterval) : midpointLevel c ≤ c.hi := by
  change ((c.lo : ℝ) + (c.hi : ℝ)) / 2 ≤ (c.hi : ℝ)
  have h : (c.lo : ℝ) ≤ (c.hi : ℝ) := c.ordered
  linarith

def leftGuardPoint (c : OwnedInterval) (w : ℝ) (hw : 0 < w)
    (hlen : 2 * w < ownedLength c) : Level :=
  ⟨(c.lo : ℝ) + w, by
    unfold ownedLength at hlen
    constructor
    · linarith [c.lo.property.1]
    · linarith [c.hi.property.2]⟩

def rightGuardPoint (c : OwnedInterval) (w : ℝ) (hw : 0 < w)
    (hlen : 2 * w < ownedLength c) : Level :=
  ⟨(c.hi : ℝ) - w, by
    unfold ownedLength at hlen
    constructor
    · linarith [c.lo.property.1]
    · linarith [c.hi.property.2]⟩

theorem guardPoints_inside (c : OwnedInterval) (w : ℝ) (hw : 0 < w)
    (hlen : 2 * w < ownedLength c) :
    c.lo < leftGuardPoint c w hw hlen ∧
    leftGuardPoint c w hw hlen < rightGuardPoint c w hw hlen ∧
    rightGuardPoint c w hw hlen < c.hi := by
  change (c.lo : ℝ) < (c.lo : ℝ) + w ∧
    (c.lo : ℝ) + w < (c.hi : ℝ) - w ∧ (c.hi : ℝ) - w < (c.hi : ℝ)
  unfold ownedLength at hlen
  exact ⟨by linarith, by linarith, by linarith⟩

def hardGuard (c : OwnedInterval) (w : ℝ) (hw : 0 < w) :
    Option OwnedInterval × List OwnedInterval :=
  if hshort : ownedLength c ≤ 2 * w then
    (none, [⟨c.lo, midpointLevel c, lo_le_midpointLevel c, c.ownsLo, false⟩,
      ⟨midpointLevel c, c.hi, midpointLevel_le_hi c, true, c.ownsHi⟩])
  else
    let hl := guardPoints_inside c w hw (lt_of_not_ge hshort)
    let a := leftGuardPoint c w hw (lt_of_not_ge hshort)
    let b := rightGuardPoint c w hw (lt_of_not_ge hshort)
    (some ⟨a, b, hl.2.1.le, true, true⟩,
      [⟨c.lo, a, hl.1.le, c.ownsLo, false⟩, ⟨b, c.hi, hl.2.2.le, false, c.ownsHi⟩])

def guardHardCore (c : Core) (w : ℝ) (hw : 0 < w) (useGuard : Bool) : Core :=
  let result := if useGuard then hardGuard c.untrimmed w hw else (none, [])
  { c with guarded := result.1, guardEnds := result.2 }

theorem guardHardCore_correct (c : Core) (w : ℝ) (hw : 0 < w) (useGuard : Bool) :
    HardCoreGuard (guardHardCore c w hw useGuard) w useGuard := by
  cases useGuard
  · simp [HardCoreGuard, guardHardCore]
  · simp only [HardCoreGuard, guardHardCore, ↓reduceIte]
    refine ⟨hw, ?_⟩
    by_cases hshort : ownedLength c.untrimmed ≤ 2 * w
    · rw [ite_eq_left hshort]
      simp only [hardGuard, dite_eq_left hshort]
      refine ⟨by trivial, _, _, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
      rfl
    · rw [ite_eq_right hshort]
      simp only [hardGuard, dite_eq_right hshort]
      let hl := guardPoints_inside c.untrimmed w hw (lt_of_not_ge hshort)
      refine ⟨_, rfl, rfl, rfl, _, _, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hl.1.le, hl.2.2.le, by simp [hl.1.ne'], by simp [hl.2.2.ne]⟩

theorem guardHardCore_strict (c : Core) (w : ℝ) (hw : 0 < w) (useGuard : Bool)
    {g : OwnedInterval} (hg : (guardHardCore c w hw useGuard).guarded = some g) :
    c.untrimmed.lo < g.lo ∧ g.lo < g.hi ∧ g.hi < c.untrimmed.hi := by
  cases useGuard
  · simp [guardHardCore] at hg
  · by_cases hshort : ownedLength c.untrimmed ≤ 2 * w
    · simp [guardHardCore, hardGuard, hshort] at hg
    · simp only [guardHardCore, ↓reduceIte, hardGuard, dite_eq_right hshort,
        Option.some.injEq] at hg
      subst g
      exact guardPoints_inside c.untrimmed w hw (lt_of_not_ge hshort)

structure HardGridCells (g : OwnedInterval) (U : ℝ) where
  cells : List OwnedInterval
  ordered : OrderedParts (cells.map ownedLevels)
  cover : listedParts (cells.map ownedLevels) = ownedLevels g
  exactCells : ∀ c, c ∈ cells ↔ IsHardChild g c U

structure HardDescentInput where
  base : Measure Level
  bottomWidth : ℝ
  bottom_pos : 0 < bottomWidth
  guard : ℝ → ℝ
  guard_pos : ∀ U, 0 < U → 0 < guard U
  reserve : ℝ → ℝ
  grid : ∀ (g : OwnedInterval) (U : ℝ), g.lo < g.hi → 0 < U → HardGridCells g U
  window : ∀ (c : OwnedInterval) (U : ℝ), 0 < U →
    2 * reserve U < (base.restrict (ownedLevels c)).real univ →
    WindowCoreData (base.restrict (ownedLevels c)) c (reserve U)

def HardDescentInput.width (I : HardDescentInput) (depth : ℕ) : ℝ :=
  I.bottomWidth * (2 : ℝ) ^ depth

theorem HardDescentInput.width_pos (I : HardDescentInput) (depth : ℕ) : 0 < I.width depth :=
  mul_pos I.bottom_pos (pow_pos (by norm_num) depth)

@[simp] theorem HardDescentInput.width_zero (I : HardDescentInput) : I.width 0 = I.bottomWidth := by
  simp [HardDescentInput.width]

theorem HardDescentInput.width_succ (I : HardDescentInput) (depth : ℕ) :
    I.width (depth + 1) = 2 * I.width depth := by
  simp [HardDescentInput.width, pow_succ, mul_left_comm, mul_comm]

structure HardDescendant (I : HardDescentInput) (depth : ℕ) where
  core : Core
  width_eq : core.width = I.width depth
  guard_on : HardCoreGuard core (I.guard (I.width depth)) (decide (0 < depth))
  guard_strict : ∀ {g}, core.guarded = some g →
    core.untrimmed.lo < g.lo ∧ g.lo < g.hi ∧ g.hi < core.untrimmed.hi

def makeHardDescendant (I : HardDescentInput) (depth : ℕ) (c : Core)
    (hwidth : c.width = I.width depth) : HardDescendant I depth :=
  let hw := I.guard_pos (I.width depth) (I.width_pos depth)
  ⟨guardHardCore c (I.guard (I.width depth)) hw (decide (0 < depth)), hwidth,
    guardHardCore_correct c _ hw _, fun hg => guardHardCore_strict c _ hw _ hg⟩

def hardMeshChild (I : HardDescentInput) (depth : ℕ) (address : List ℕ)
    (cell : OwnedInterval) : Option (HardDescendant I depth) :=
  let U := I.width depth
  let η := I.base.restrict (ownedLevels cell)
  if heavy : 2 * I.reserve U < η.real univ then
    let W := I.window cell U (I.width_pos depth) heavy
    some (makeHardDescendant I depth
      ⟨U, cell, W.kept, none, some W.flanks, address, W.deferredEnds, []⟩ rfl)
  else none

structure HardDescent where
  formed : List (List Core)
  meshes : List HardMesh
  final : List (List Core × Core)

def descendHard (I : HardDescentInput) :
    (depth : ℕ) → List Core → HardDescendant I depth → HardDescent
  | 0, ancestors, node =>
    let path := ancestors ++ [node.core]
    ⟨[path], [], [(path, node.core)]⟩
  | depth + 1, ancestors, node =>
    let path := ancestors ++ [node.core]
    if hg : node.core.guarded.isSome then
      let g := node.core.guarded.get hg
      let grid := I.grid g (I.width depth)
        (node.guard_strict (Option.eq_some_of_isSome hg)).2.1 (I.width_pos depth)
      let children := fun j : Fin grid.cells.length =>
        hardMeshChild I depth (node.core.address ++ [j.val]) (grid.cells[j.val]'j.isLt)
      let mesh : HardMesh := ⟨path, grid.cells, fun j => (children j).map HardDescendant.core⟩
      let runs := (List.ofFn children).filterMap fun child =>
        child.map (descendHard I depth path)
      ⟨path :: runs.flatMap HardDescent.formed,
        mesh :: runs.flatMap HardDescent.meshes, runs.flatMap HardDescent.final⟩
    else ⟨[path], [], []⟩

def hardRoot (I : HardDescentInput) (depth : ℕ) (hull : OwnedInterval) :
    HardDescendant I depth :=
  makeHardDescendant I depth ⟨I.width depth, hull, hull, none, none, [], [], []⟩ rfl

def hardPositions (h : Hierarchy) : Finset Level :=
  ((hierarchySources h).flatMap fun c => [c.lo, c.hi]).toFinset

def buildHardHierarchy (I : HardDescentInput) (cuts : CutData) (firstParents : List ℕ)
    (depth : ℕ) (hull : OwnedInterval) : Hierarchy :=
  let root := hardRoot I depth hull
  let run := if I.base = 0 then (⟨[], [], []⟩ : HardDescent) else descendHard I depth [] root
  let h : Hierarchy :=
    ⟨cuts, firstParents, false, (if I.base = 0 then none else some root.core),
      run.formed, run.final.map Prod.fst, run.final.map Prod.snd, run.meshes, [], 0, ∅⟩
  { h with
    paidPieces := hierarchyPayments h
    charged := I.base.restrict (listedParts (h.bottom.map (finalCore h)))ᶜ
    positions := hardPositions h }

theorem hardMeshChild_none_iff (I : HardDescentInput) (depth : ℕ) (address : List ℕ)
    (cell : OwnedInterval) :
    hardMeshChild I depth address cell = none ↔
      (I.base.restrict (ownedLevels cell)).real univ ≤ 2 * I.reserve (I.width depth) := by
  dsimp only [hardMeshChild]
  split <;> rename_i h
  · simp only [reduceCtorEq, false_iff, not_le]
    exact h
  · simp only [true_iff]
    exact le_of_not_gt h

theorem hardMeshChild_some (I : HardDescentInput) (depth : ℕ) (address : List ℕ)
    (cell : OwnedInterval) (node : HardDescendant I depth)
    (h : hardMeshChild I depth address cell = some node) :
    node.core.address = address ∧ node.core.cell = cell ∧
    ∃ l r : ProbabilityMeasure Level, node.core.flanks = some (l, r) ∧
      WindowCoreOn (I.base.restrict (ownedLevels cell)) cell node.core.untrimmed
        (I.reserve (I.width depth)) l r node.core.reserveEnds := by
  dsimp only [hardMeshChild] at h
  split at h <;> rename_i hheavy
  · injection h with hn
    subst node
    refine ⟨rfl, rfl, _, _, rfl, ?_⟩
    exact (I.window cell (I.width depth) (I.width_pos depth) hheavy).on
  · simp at h

theorem descendHard_self (I : HardDescentInput) (depth : ℕ) (ancestors : List Core)
    (node : HardDescendant I depth) :
    ancestors ++ [node.core] ∈ (descendHard I depth ancestors node).formed := by
  cases depth with
  | zero => simp [descendHard]
  | succ d =>
    by_cases hg : node.core.guarded.isSome <;> simp [descendHard, hg]

theorem descendHard_final (I : HardDescentInput) (depth : ℕ) (ancestors : List Core)
    (node : HardDescendant I depth) (pair : List Core × Core)
    (hp : pair ∈ (descendHard I depth ancestors node).final) :
    pair.1 ∈ (descendHard I depth ancestors node).formed ∧
    pair.1.getLast? = some pair.2 ∧ pair.2.width = I.bottomWidth ∧
    pair.2.guarded = none ∧ pair.2.guardEnds = [] := by
  induction depth generalizing ancestors with
  | zero =>
    simp [descendHard] at hp
    subst pair
    have hg := node.guard_on
    simp only [Nat.not_lt_zero, decide_false, HardCoreGuard, Bool.false_eq_true, ↓reduceIte] at hg
    simp [descendHard, node.width_eq, hg]
  | succ d ih =>
    by_cases hg : node.core.guarded.isSome
    · simp only [descendHard, dite_eq_left hg, List.mem_flatMap] at hp
      obtain ⟨run, hrun, hp⟩ := hp
      have hchild := hrun
      simp only [List.mem_filterMap, List.mem_ofFn] at hchild
      obtain ⟨child, ⟨index, hindex⟩, hchild⟩ := hchild
      cases child with
      | none => simp at hchild
      | some child =>
        simp only [Option.map_some, Option.some.injEq] at hchild
        subst run
        obtain ⟨hpath, hlast, hwidth, hguard, hpaid⟩ := ih _ child hp
        refine ⟨?_, hlast, hwidth, hguard, hpaid⟩
        simp only [descendHard, dite_eq_left hg, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨_, hrun, hpath⟩
    · simp [descendHard, hg] at hp

theorem mem_hardPositions (h : Hierarchy) (q : Level) :
    q ∈ hardPositions h ↔ OwnedEnds (hierarchySources h) q := by
  simp [hardPositions, OwnedEnds]

theorem buildHardHierarchy_fields (I : HardDescentInput) (cuts : CutData)
    (firstParents : List ℕ) (depth : ℕ) (hull : OwnedInterval) :
    let h := buildHardHierarchy I cuts firstParents depth hull
    h.cuts = cuts ∧ h.firstParents = firstParents ∧ h.guardBottom = false ∧
    (I.base = 0 ↔ h.root = none) ∧
    (I.base = 0 → h.formed = [] ∧ h.meshes = [] ∧ h.chain = [] ∧ h.bottom = []) ∧
    h.chain.length = h.bottom.length ∧
    (∀ q, q ∈ h.positions ↔ OwnedEnds (hierarchySources h) q) ∧
    h.paidPieces = hierarchyPayments h ∧
    h.charged = I.base.restrict (listedParts (h.bottom.map (finalCore h)))ᶜ := by
  dsimp [buildHardHierarchy]
  refine ⟨rfl, rfl, rfl, ?_, ?_, by simp only [List.length_map], mem_hardPositions _, rfl, rfl⟩
  · by_cases h : I.base = 0 <;> simp [h]
  · intro h
    simp [h]

def hardLatticePoint (U : ℝ) (j : ℤ) : ℝ := (j : ℝ) * U

theorem hardLatticePoint_strictMono {U : ℝ} (hU : 0 < U) :
    StrictMono (hardLatticePoint U) := by
  intro a b h
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) hU

@[simp] theorem hardLatticePoint_succ (U : ℝ) (j : ℤ) :
    hardLatticePoint U (j + 1) = hardLatticePoint U j + U := by
  simp [hardLatticePoint, add_mul]

def hardLatticeIndices (g : OwnedInterval) (U : ℝ) : Finset ℤ :=
  Finset.Ico ⌊(g.lo : ℝ) / U⌋ ⌈(g.hi : ℝ) / U⌉

theorem mem_hardLatticeIndices {g : OwnedInterval} {U : ℝ} (hU : 0 < U) (j : ℤ) :
    j ∈ hardLatticeIndices g U ↔
      hardLatticePoint U j < (g.hi : ℝ) ∧
      (g.lo : ℝ) < hardLatticePoint U (j + 1) := by
  simp only [hardLatticeIndices, Finset.mem_Ico, Int.lt_ceil, Int.floor_le_iff,
    hardLatticePoint, Int.cast_add, Int.cast_one]
  exact ⟨fun h => ⟨(lt_div_iff₀ hU).mp h.2, (div_lt_iff₀ hU).mp h.1⟩,
    fun h => ⟨(div_lt_iff₀ hU).mpr h.2, (lt_div_iff₀ hU).mpr h.1⟩⟩

def hardLatticeCell (g : OwnedInterval) (U : ℝ) (hU : 0 < U) (hg : g.lo < g.hi)
    (j : ℤ) (hj : j ∈ hardLatticeIndices g U) : OwnedInterval :=
  have hj := (mem_hardLatticeIndices hU j).mp hj
  have hv : hardLatticePoint U j < hardLatticePoint U (j + 1) :=
    hardLatticePoint_strictMono hU (by omega)
  have hlt : max (g.lo : ℝ) (hardLatticePoint U j) <
      min (g.hi : ℝ) (hardLatticePoint U (j + 1)) :=
    lt_min (max_lt (show (g.lo : ℝ) < (g.hi : ℝ) from hg) hj.1) (max_lt hj.2 hv)
  let a : Level := ⟨max (g.lo : ℝ) (hardLatticePoint U j),
    le_trans g.lo.property.1 (le_max_left _ _),
    le_trans hlt.le (le_trans (min_le_left _ _) g.hi.property.2)⟩
  let b : Level := ⟨min (g.hi : ℝ) (hardLatticePoint U (j + 1)),
    le_trans a.property.1 hlt.le, le_trans (min_le_left _ _) g.hi.property.2⟩
  ⟨a, b, hlt.le, if a = g.lo then g.ownsLo else true, if b = g.hi then g.ownsHi else false⟩

@[simp] theorem hardLatticeCell_lo (g : OwnedInterval) (U : ℝ) (hU : 0 < U)
    (hg : g.lo < g.hi) (j : ℤ) (hj : j ∈ hardLatticeIndices g U) :
    ((hardLatticeCell g U hU hg j hj).lo : ℝ) = max (g.lo : ℝ) (hardLatticePoint U j) := rfl

@[simp] theorem hardLatticeCell_hi (g : OwnedInterval) (U : ℝ) (hU : 0 < U)
    (hg : g.lo < g.hi) (j : ℤ) (hj : j ∈ hardLatticeIndices g U) :
    ((hardLatticeCell g U hU hg j hj).hi : ℝ) = min (g.hi : ℝ) (hardLatticePoint U (j + 1)) := rfl

theorem isHardChild_hardLatticeCell (g : OwnedInterval) (U : ℝ) (hU : 0 < U)
    (hg : g.lo < g.hi) (j : ℤ) (hj : j ∈ hardLatticeIndices g U) :
    IsHardChild g (hardLatticeCell g U hU hg j hj) U := by
  let c := hardLatticeCell g U hU hg j hj
  have ha : (c.lo : ℝ) = max (g.lo : ℝ) (hardLatticePoint U j) := rfl
  have hb : (c.hi : ℝ) = min (g.hi : ℝ) (hardLatticePoint U (j + 1)) := rfl
  have hmono := hardLatticePoint_strictMono hU
  have hs := (mem_hardLatticeIndices hU j).mp hj
  refine ⟨hU, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact show (g.lo : ℝ) ≤ (c.lo : ℝ) by rw [ha]; exact le_max_left _ _
  · exact show (c.lo : ℝ) < (c.hi : ℝ) by
      rw [ha, hb]
      exact lt_min (max_lt hg hs.1) (max_lt hs.2 (hmono (by omega)))
  · exact show (c.hi : ℝ) ≤ (g.hi : ℝ) by rw [hb]; exact min_le_left _ _
  · rw [ha]
    rcases le_total (hardLatticePoint U j) (g.lo : ℝ) with h | h
    · exact Or.inl (max_eq_left h)
    · exact Or.inr ⟨j, max_eq_right h⟩
  · rw [hb]
    rcases le_total (g.hi : ℝ) (hardLatticePoint U (j + 1)) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr ⟨j + 1, min_eq_right h⟩
  · rintro x ⟨k, rfl⟩ hx
    rw [mem_Ioo, ha, hb] at hx
    have h1 : j < k := hmono.lt_iff_lt.mp ((le_max_right _ _).trans_lt hx.1)
    have h2 : k < j + 1 := hmono.lt_iff_lt.mp (hx.2.trans_le (min_le_right _ _))
    omega
  · unfold ownedLength
    have ha' := le_max_right (g.lo : ℝ) (hardLatticePoint U j)
    have hb' := min_le_right (g.hi : ℝ) (hardLatticePoint U (j + 1))
    rw [ha, hb, hardLatticePoint_succ] at *
    linarith

theorem isHardChild_exists_hardLatticeCell (g c : OwnedInterval) (U : ℝ)
    (hg : g.lo < g.hi) (h : IsHardChild g c U) :
    ∃ (j : ℤ) (hj : j ∈ hardLatticeIndices g U), c = hardLatticeCell g U h.1 hg j hj := by
  obtain ⟨hU, hga, hab, hbg, ha, hb, hn, _, hl, hr⟩ := h
  let j : ℤ := ⌊(c.lo : ℝ) / U⌋
  have hjlo : hardLatticePoint U j ≤ (c.lo : ℝ) :=
    (le_div_iff₀ hU).mp (Int.floor_le _)
  have hjhi : (c.lo : ℝ) < hardLatticePoint U (j + 1) := by
    apply (div_lt_iff₀ hU).mp
    simp [j]
  have hj : j ∈ hardLatticeIndices g U := (mem_hardLatticeIndices hU j).mpr
    ⟨hjlo.trans_lt ((show (c.lo : ℝ) < (c.hi : ℝ) from hab).trans_le hbg),
      (show (g.lo : ℝ) ≤ (c.lo : ℝ) from hga).trans_lt hjhi⟩
  have ha' : (c.lo : ℝ) = max (g.lo : ℝ) (hardLatticePoint U j) := by
    rcases ha with heq | ⟨k, hk⟩
    · exact heq.trans (max_eq_left (heq ▸ hjlo)).symm
    · have hmono := hardLatticePoint_strictMono hU
      rw [hk] at hjlo hjhi
      have h1 : j ≤ k := hmono.le_iff_le.mp hjlo
      have h2 : k < j + 1 := hmono.lt_iff_lt.mp hjhi
      have hkj : k = j := by omega
      subst k
      exact hk.trans (max_eq_right (hk ▸ (show (g.lo : ℝ) ≤ (c.lo : ℝ) from hga))).symm
  have hupper : (c.hi : ℝ) ≤ hardLatticePoint U (j + 1) := by
    by_contra! hlt
    exact hn _ ⟨j + 1, rfl⟩ ⟨hjhi, hlt⟩
  have hb' : (c.hi : ℝ) = min (g.hi : ℝ) (hardLatticePoint U (j + 1)) := by
    apply le_antisymm (le_min (show (c.hi : ℝ) ≤ (g.hi : ℝ) from hbg) hupper)
    rcases hb with heq | ⟨k, hk⟩
    · exact heq ▸ min_le_left _ _
    · have hmono := hardLatticePoint_strictMono hU
      have hlt : hardLatticePoint U j < hardLatticePoint U k := by
        refine hjlo.trans_lt ?_
        change (c.lo : ℝ) < (k : ℝ) * U
        rw [← hk]
        exact hab
      have hjk : j < k := hmono.lt_iff_lt.mp hlt
      have hle : j + 1 ≤ k := by omega
      rw [hk]
      exact (min_le_right _ _).trans (hmono.monotone hle)
  refine ⟨j, hj, ?_⟩
  let d := hardLatticeCell g U hU hg j hj
  have hlo : c.lo = d.lo := Subtype.ext ha'
  have hhi : c.hi = d.hi := Subtype.ext hb'
  have hl' : c.ownsLo = d.ownsLo := by
    rw [hl, hlo]
    rfl
  have hr' : c.ownsHi = d.ownsHi := by
    rw [hr, hhi]
    rfl
  have extData (c d : OwnedInterval) (ha : c.lo = d.lo) (hb : c.hi = d.hi)
      (hl : c.ownsLo = d.ownsLo) (hr : c.ownsHi = d.ownsHi) : c = d := by
    cases c
    cases d
    simp_all
  exact extData c d hlo hhi hl' hr'

theorem mem_ownedLevels_hardLatticeCell (g : OwnedInterval) (U : ℝ) (hU : 0 < U)
    (hg : g.lo < g.hi) (j : ℤ) (hj : j ∈ hardLatticeIndices g U) (q : Level) :
    q ∈ ownedLevels (hardLatticeCell g U hU hg j hj) ↔
      q ∈ ownedLevels g ∧ hardLatticePoint U j ≤ (q : ℝ) ∧
      ((q : ℝ) < hardLatticePoint U (j + 1) ∨
        q = g.hi ∧ (q : ℝ) ≤ hardLatticePoint U (j + 1)) := by
  let c := hardLatticeCell g U hU hg j hj
  have hlo : c.ownsLo = (if c.lo = g.lo then g.ownsLo else true) := rfl
  have hhi : c.ownsHi = (if c.hi = g.hi then g.ownsHi else false) := rfl
  have hclo : (c.lo : ℝ) = max (g.lo : ℝ) (hardLatticePoint U j) := rfl
  have hchi : (c.hi : ℝ) = min (g.hi : ℝ) (hardLatticePoint U (j + 1)) := rfl
  simp only [ownedLevels, mem_ofPred_eq, Subtype.ext_iff]
  change
    (((c.lo : ℝ) < (q : ℝ) ∨ (c.ownsLo = true ∧ (c.lo : ℝ) = (q : ℝ))) ∧
    ((q : ℝ) < (c.hi : ℝ) ∨ (c.ownsHi = true ∧ (q : ℝ) = (c.hi : ℝ)))) ↔
    (((g.lo : ℝ) < (q : ℝ) ∨ (g.ownsLo = true ∧ (g.lo : ℝ) = (q : ℝ))) ∧
    ((q : ℝ) < (g.hi : ℝ) ∨ (g.ownsHi = true ∧ (q : ℝ) = (g.hi : ℝ)))) ∧
    hardLatticePoint U j ≤ (q : ℝ) ∧ ((q : ℝ) < hardLatticePoint U (j + 1) ∨
      (q : ℝ) = (g.hi : ℝ) ∧ (q : ℝ) ≤ hardLatticePoint U (j + 1))
  have lEq : c.lo = g.lo ↔ (c.lo : ℝ) = (g.lo : ℝ) := Subtype.ext_iff
  have hEq : c.hi = g.hi ↔ (c.hi : ℝ) = (g.hi : ℝ) := Subtype.ext_iff
  have lmax : max (g.lo : ℝ) (hardLatticePoint U j) =
      if hardLatticePoint U j ≤ (g.lo : ℝ) then (g.lo : ℝ) else hardLatticePoint U j := by
    rw [max_comm, max_def]
  simp only [hlo, hhi, lEq, hEq, hclo, hchi, lmax, min_def]
  by_cases hleft : hardLatticePoint U j ≤ (g.lo : ℝ)
  <;> by_cases hright : (g.hi : ℝ) ≤ hardLatticePoint U (j + 1)
  <;> simp only [hleft, hright, ite_true, ite_false]
  <;> grind

def hardLatticeMesh (g : OwnedInterval) (U : ℝ) (hU : 0 < U) (hg : g.lo < g.hi) :
    List OwnedInterval :=
  let indices := (hardLatticeIndices g U).sort
  List.ofFn (fun i : Fin indices.length =>
    hardLatticeCell g U hU hg (indices[i.val]'i.isLt)
      ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt)))

theorem mem_hardLatticeMesh_iff (g c : OwnedInterval) (U : ℝ) (hU : 0 < U)
    (hg : g.lo < g.hi) : c ∈ hardLatticeMesh g U hU hg ↔ IsHardChild g c U := by
  constructor
  · rw [hardLatticeMesh, List.mem_ofFn]
    rintro ⟨i, rfl⟩
    apply isHardChild_hardLatticeCell
  · intro hc
    obtain ⟨j, hj, heq⟩ := isHardChild_exists_hardLatticeCell g c U hg hc
    rw [heq]
    have hsorted : j ∈ (hardLatticeIndices g U).sort := (Finset.mem_sort (· ≤ ·)).mpr hj
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hsorted
    rw [hardLatticeMesh, List.mem_ofFn]
    refine ⟨⟨i, hi⟩, ?_⟩
    let x : {k // k ∈ hardLatticeIndices g U} :=
      ⟨(hardLatticeIndices g U).sort[i], (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)⟩
    let y : {k // k ∈ hardLatticeIndices g U} := ⟨j, hj⟩
    have hxy : x = y := Subtype.ext hget
    exact congrArg (fun j' : {k // k ∈ hardLatticeIndices g U} =>
      hardLatticeCell g U hU hg j'.1 j'.2) hxy

theorem hardLatticeMesh_cover (g : OwnedInterval) (U : ℝ) (hU : 0 < U)
    (hg : g.lo < g.hi) :
    listedParts ((hardLatticeMesh g U hU hg).map ownedLevels) = ownedLevels g := by
  ext q
  simp only [listedParts, mem_iUnion, List.mem_map]
  constructor
  · rintro ⟨s, ⟨c, hc, rfl⟩, hq⟩
    have hexact := (mem_hardLatticeMesh_iff g c U hU hg).mp hc
    obtain ⟨j, hj, heq⟩ := isHardChild_exists_hardLatticeCell g c U hg hexact
    rw [heq] at hq
    exact ((mem_ownedLevels_hardLatticeCell g U hU hg j hj q).mp hq).1
  · intro hq
    have hqb : g.lo ≤ q ∧ q ≤ g.hi :=
      ⟨hq.1.elim le_of_lt (fun h => h.2.le), hq.2.elim le_of_lt (fun h => h.2.le)⟩
    let j : ℤ := if q = g.hi then ⌈(q : ℝ) / U⌉ - 1 else ⌊(q : ℝ) / U⌋
    have hjq : hardLatticePoint U j ≤ (q : ℝ) ∧
        ((q : ℝ) < hardLatticePoint U (j + 1) ∨
          q = g.hi ∧ (q : ℝ) ≤ hardLatticePoint U (j + 1)) := by
      by_cases h : q = g.hi
      · simp only [j, ite_eq_left h, sub_add_cancel]
        refine ⟨?_, Or.inr ⟨h, ?_⟩⟩
        · apply (le_div_iff₀ hU).mp
          exact ((Int.lt_ceil).mp (by omega)).le
        · apply (div_le_iff₀ hU).mp
          exact Int.le_ceil _
      · simp only [j, ite_eq_right h]
        refine ⟨(le_div_iff₀ hU).mp (Int.floor_le _), Or.inl ?_⟩
        apply (div_lt_iff₀ hU).mp
        simp
    have hj : j ∈ hardLatticeIndices g U := by
      apply (mem_hardLatticeIndices hU j).mpr
      by_cases h : q = g.hi
      · subst q
        have hstrict : hardLatticePoint U j < (g.hi : ℝ) := by
          apply (lt_div_iff₀ hU).mp
          apply Int.lt_ceil.mp
          simp [j]
        exact ⟨hstrict, (show (g.lo : ℝ) < (g.hi : ℝ) from hg).trans_le
          (hjq.2.elim le_of_lt And.right)⟩
      · have hlt : (q : ℝ) < (g.hi : ℝ) := show q < g.hi from lt_of_le_of_ne hqb.2 h
        apply And.intro (hjq.1.trans_lt hlt)
        exact (show (g.lo : ℝ) ≤ (q : ℝ) from hqb.1).trans_lt
          (hjq.2.resolve_right (fun e => h e.1))
    let c := hardLatticeCell g U hU hg j hj
    have hc : c ∈ hardLatticeMesh g U hU hg := (mem_hardLatticeMesh_iff g c U hU hg).mpr
      (isHardChild_hardLatticeCell g U hU hg j hj)
    exact ⟨ownedLevels c, ⟨c, hc, rfl⟩, (mem_ownedLevels_hardLatticeCell g U hU hg j hj q).mpr
      ⟨hq, hjq⟩⟩

theorem hardOwnedInterval_part (c : OwnedInterval) (hc : c.lo < c.hi) :
    ownedLevels c ≠ ∅ ∧ IsIntervalPart (ownedLevels c) := by
  constructor
  · apply Set.nonempty_iff_ne_empty.mp
    refine ⟨midpointLevel c, Or.inl ?_, Or.inl ?_⟩
    · change (c.lo : ℝ) < ((c.lo : ℝ) + (c.hi : ℝ)) / 2
      linarith [show (c.lo : ℝ) < (c.hi : ℝ) from hc]
    · change ((c.lo : ℝ) + (c.hi : ℝ)) / 2 < (c.hi : ℝ)
      linarith [show (c.lo : ℝ) < (c.hi : ℝ) from hc]
  · intro x hx y hy q hq
    rcases hq with ⟨hxq, hqy⟩
    rcases hx with ⟨hxl, _⟩
    rcases hy with ⟨_, hyh⟩
    refine ⟨?_, ?_⟩
    · rcases hxl with hxl | ⟨hf, he⟩
      · exact Or.inl (hxl.trans_le hxq)
      · rcases eq_or_lt_of_le hxq with heq | hlt
        · exact Or.inr ⟨hf, he.trans heq⟩
        · exact Or.inl (he ▸ hlt)
    · rcases hyh with hyh | ⟨hf, he⟩
      · exact Or.inl (hqy.trans_lt hyh)
      · rcases eq_or_lt_of_le hqy with heq | hlt
        · exact Or.inr ⟨hf, heq.trans he⟩
        · exact Or.inl (he ▸ hlt)

theorem hardLatticeMesh_ordered (g : OwnedInterval) (U : ℝ) (hU : 0 < U)
    (hg : g.lo < g.hi) : OrderedParts ((hardLatticeMesh g U hU hg).map ownedLevels) := by
  let S := hardLatticeIndices g U
  let L := S.sort
  let cell := fun i : Fin L.length => hardLatticeCell g U hU hg (L[i.val]'i.isLt)
    ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.isLt))
  let part := fun i => ownedLevels (cell i)
  have order (i j : Fin L.length) (hij : i < j) {x y : Level}
      (hx : x ∈ part i) (hy : y ∈ part j) : x < y := by
    have hle := (Finset.pairwise_sort S (· ≤ ·)).rel_getElem_of_lt i.isLt j.isLt hij
    have hne := (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≤ ·))).rel_getElem_of_lt
      i.isLt j.isLt hij
    have hlt : L[i.val] < L[j.val] := lt_of_le_of_ne hle hne
    have hnext : L[i.val] + 1 ≤ L[j.val] := by omega
    have hmono := (hardLatticePoint_strictMono hU).monotone hnext
    have pt_lt := (mem_hardLatticeIndices (g := g) hU L[j.val]).mp
      ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem j.isLt))
    have hx' := (mem_ownedLevels_hardLatticeCell g U hU hg _ _ x).mp hx
    have hy' := (mem_ownedLevels_hardLatticeCell g U hU hg _ _ y).mp hy
    have hxlt : (x : ℝ) < hardLatticePoint U (L[i.val] + 1) := by
      refine hx'.2.2.resolve_right ?_
      rintro ⟨rfl, h⟩
      exact (not_lt_of_ge (h.trans hmono)) pt_lt.1
    exact show (x : ℝ) < (y : ℝ) from hxlt.trans_le (hmono.trans hy'.2.1)
  have hparts : (hardLatticeMesh g U hU hg).map ownedLevels = List.ofFn part := by
    simp [hardLatticeMesh, List.map_ofFn, part, cell, L, S, Function.comp_def]
  rw [hparts]
  have horder (i j : Fin (List.ofFn part).length) (hij : i < j) {x y : Level}
      (hx : x ∈ (List.ofFn part)[i.val]'i.isLt) (hy : y ∈ (List.ofFn part)[j.val]'j.isLt) : x < y := by
    rw [List.getElem_ofFn] at hx hy
    exact order _ _ hij hx hy
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hardOwnedInterval_part _ (isHardChild_hardLatticeCell g U hU hg _ _).2.2.1
  · intro i j hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases lt_or_gt_of_ne hne with h | h
    · exact (lt_irrefl x) (horder i j h hx hy)
    · exact (lt_irrefl x) (horder j i h hy hx)
  · intro i j hij x hx y hy
    exact (horder i j hij hx hy).le

def hardGridCells (g : OwnedInterval) (U : ℝ) (hg : g.lo < g.hi) (hU : 0 < U) :
    HardGridCells g U :=
  ⟨hardLatticeMesh g U hU hg, hardLatticeMesh_ordered g U hU hg,
    hardLatticeMesh_cover g U hU hg, fun c => mem_hardLatticeMesh_iff g c U hU hg⟩

def hardTrialDescentInput
    (cutter : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ) (cuts : CutData)
    [IsFiniteMeasure (retainedIncreasing D μ cuts)]
    (atomless : ∀ q : Level, retainedIncreasing D μ cuts {q} = 0)
    (hH : 0 < bottomWidth D.N D.ρ) (hu : 0 < bandScale D.N D.ρ)
    (hv : 0 < bandValue D.s i) : HardDescentInput where
  base := retainedIncreasing D μ cuts
  bottomWidth := bottomWidth D.N D.ρ
  bottom_pos := hH
  guard U := guardWidth K.guardFraction U (bandScale D.N D.ρ) (bandValue D.s i)
  guard_pos _U hU := mul_pos (mul_pos K.positive.2.2.2.2.2.1 hU)
    (Real.sqrt_pos.2 (div_pos hu hv))
  reserve U := flankMass K.reserveFraction U (bandScale D.N D.ρ) (bandValue D.s i)
  grid := hardGridCells
  window cell U hU heavy :=
    endWindowCore cutter windows (retainedIncreasing D μ cuts) cell
      (flankMass K.reserveFraction U (bandScale D.N D.ρ) (bandValue D.s i)) atomless
      (div_pos (mul_pos (mul_pos K.positive.2.2.2.2.1 hU) hu) hv) heavy

def hardExtractionInput (D : Trial) (μ : Profile D.s) (h : Hierarchy)
    (carrierBorel : MeasurableSet (hardFinalCarrier D μ h))
    (overlay : Option Overlay) (gapDepth : ℕ) : ExtractionInput where
  measure := (retainedIncreasing D μ h.cuts).restrict
    (listedParts (h.bottom.map (finalCore h)))
  carrier := hardFinalCarrier D μ h
  carrierBorel := carrierBorel
  cores := h.bottom.map (finalInterval h)
  cuts := h.cuts
  overlay := overlay
  gapDepth := gapDepth

@[simp] theorem hardExtractionInput_overlay (D : Trial) (μ : Profile D.s) (h : Hierarchy)
    (carrierBorel : MeasurableSet (hardFinalCarrier D μ h))
    (saved : Option Overlay) (gapDepth : ℕ) :
    (hardExtractionInput D μ h carrierBorel saved gapDepth).overlay = saved := rfl

theorem buildHardHierarchy_restrict_conservation (I : HardDescentInput) (cuts : CutData)
    (firstParents : List ℕ) (depth : ℕ) (hull : OwnedInterval) :
    let h := buildHardHierarchy I cuts firstParents depth hull
    h.charged + I.base.restrict (listedParts (h.bottom.map (finalCore h))) = I.base := by
  let h := buildHardHierarchy I cuts firstParents depth hull
  let kept := listedParts (h.bottom.map (finalCore h))
  change h.charged + I.base.restrict kept = I.base
  have hc : h.charged = I.base.restrict keptᶜ := rfl
  rw [hc]
  apply Measure.restrict_compl_add_restrict
  have he : h.bottom.map (finalCore h) = (h.bottom.map (finalInterval h)).map ownedLevels := by
    rw [List.map_map]
    rfl
  change MeasurableSet (listedParts (h.bottom.map (finalCore h)))
  rw [he]
  exact listedOwnedLevels_borel _

theorem hardMeshOn_exists (g : OwnedInterval) (U : ℝ) (hg : g.lo < g.hi) (hU : 0 < U) :
    ∃ cells : List OwnedInterval, HardMeshOn g U ⟨[], cells, fun _ => none⟩ :=
  ⟨(hardGridCells g U hg hU).cells, (hardGridCells g U hg hU).ordered,
    (hardGridCells g U hg hU).cover, (hardGridCells g U hg hU).exactCells⟩

theorem midpointEnds_owned {c left right : OwnedInterval} (hc : c.lo < c.hi)
    (hs : MidpointEnds c [left, right]) :
    ownedLevels left = ownedLevels c ∩ Iio left.hi ∧
    ownedLevels right = ownedLevels c ∩ Ici left.hi := by
  obtain ⟨l, r, hlist, hlo, hmid, hhi, hvalue, hll, hlr, hrl, hrr⟩ := hs
  obtain ⟨rfl, rfl⟩ : left = l ∧ right = r := by simpa using hlist
  have hcl : c.lo < left.hi := by
    change (c.lo : ℝ) < (left.hi : ℝ)
    linarith [show (c.lo : ℝ) < (c.hi : ℝ) from hc]
  have hch : left.hi < c.hi := by
    change (left.hi : ℝ) < (c.hi : ℝ)
    linarith [show (c.lo : ℝ) < (c.hi : ℝ) from hc]
  constructor <;> ext q
  · simp only [ownedLevels, mem_ofPred_eq, hlo, hll, hlr, Bool.false_eq_true,
      false_and, or_false, mem_inter_iff, mem_Iio]
    grind
  · simp only [ownedLevels, mem_ofPred_eq, ← hmid, hhi, hrl, hrr, true_and,
      mem_inter_iff, mem_Ici]
    grind

theorem hardCoreGuard_owner_count (c : Core) (w : ℝ)
    (hc : c.untrimmed.lo < c.untrimmed.hi) (hguard : HardCoreGuard c w true) (q : Level) :
    (c.guardEnds ++ c.guarded.toList).countP (fun a => decide (q ∈ ownedLevels a)) =
      if q ∈ ownedLevels c.untrimmed then 1 else 0 := by
  have hh := hguard.2
  by_cases hshort : ownedLength c.untrimmed ≤ 2 * w
  · rw [ite_eq_left hshort] at hh
    obtain ⟨hNone, l, r, hstrips, hlo, hmid, hhi, hval, hll, hlr, hrl, hrr⟩ := hh
    have hs : MidpointEnds c.untrimmed [l, r] :=
      ⟨l, r, rfl, hlo, hmid, hhi, hval, hll, hlr, hrl, hrr⟩
    obtain ⟨hl, hr⟩ := midpointEnds_owned hc hs
    rw [hstrips, hNone]
    by_cases hq : q ∈ ownedLevels c.untrimmed <;> by_cases hm : q < l.hi
    <;> simp [hl, hr, hq, hm, ← not_lt]
  · rw [ite_eq_right hshort] at hh
    obtain ⟨g, hSome, _, _, l, r, hstrips, hin, hlo, hmid, hll, hlr, hmid', hhi, hrl, hrr⟩ := hh
    have hs : StrictEnds c.untrimmed g [l, r] :=
      ⟨l, r, rfl, hin, hlo, hmid, hll, hlr, hmid', hhi, hrl, hrr⟩
    obtain ⟨hl, hr, hg⟩ := strictEnds_partition hs
    rw [hstrips, hSome]
    by_cases hq : q ∈ ownedLevels c.untrimmed
    <;> by_cases h₁ : q < g.lo <;> by_cases h₂ : g.hi < q
    <;> simp [hl, hr, hg, hq, h₁, h₂, ← not_lt]
    · exact False.elim (not_lt_of_ge g.ordered (h₂.trans h₁))

theorem hardOccupied_extrema (base : Measure Level) (hbase : base ≠ 0) :
    let f := fun q : Level => (q : ℝ)
    essInf f base ∈ Icc (0 : ℝ) 1 ∧ essSup f base ∈ Icc (0 : ℝ) 1 ∧
    essInf f base ≤ essSup f base ∧ (∀ᵐ q ∂base,
      essInf f base ≤ f q ∧ f q ≤ essSup f base) := by
  let f := fun q : Level => (q : ℝ)
  let : (ae base).NeBot := ae_neBot.mpr hbase
  have hlow : ∀ᵐ q ∂base, 0 ≤ f q := Eventually.of_forall fun q => q.property.1
  have hupp : ∀ᵐ q ∂base, f q ≤ 1 := Eventually.of_forall fun q => q.property.2
  have hL : (ae base).IsBoundedUnder (· ≥ ·) f := ⟨0, hlow⟩
  have hU : (ae base).IsBoundedUnder (· ≤ ·) f := ⟨1, hupp⟩
  have hA : 0 ≤ essInf f base := le_essInf_of_ae_le 0 hlow hU.isCoboundedUnder_ge
  have hB : essSup f base ≤ 1 := essSup_le_of_ae_le 1 hupp hL.isCoboundedUnder_le
  have hcarried := (ae_essInf_le hL).and (ae_le_essSup hU)
  obtain ⟨q, hq⟩ := hcarried.exists
  have hAB := hq.1.trans hq.2
  exact ⟨⟨hA, hAB.trans hB⟩, ⟨hA.trans hAB, hB⟩, hAB, hcarried⟩

def hardOccupiedInterval (base : Measure Level) : OwnedInterval :=
  if hbase : base ≠ 0 then
    let h := hardOccupied_extrema base hbase
    ⟨⟨essInf (fun q : Level => (q : ℝ)) base, h.1⟩,
      ⟨essSup (fun q : Level => (q : ℝ)) base, h.2.1⟩, h.2.2.1, true, true⟩
  else
    let zero : Level := ⟨0, by norm_num⟩
    ⟨zero, zero, le_rfl, true, true⟩

theorem hardOccupiedInterval_owned (base : Measure Level) (hbase : base ≠ 0) :
    (hardOccupiedInterval base).ownsLo = true ∧ (hardOccupiedInterval base).ownsHi = true ∧
    occupiedHull base (fun q : Level => (q : ℝ)) =
      Icc ((hardOccupiedInterval base).lo : ℝ) ((hardOccupiedInterval base).hi : ℝ) := by
  simp [hardOccupiedInterval, occupiedHull, hbase]

theorem hardOccupiedInterval_carried (base : Measure Level) :
    base.restrict (ownedLevels (hardOccupiedInterval base)) = base := by
  by_cases hbase : base = 0
  · simp [hbase]
  · apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [(hardOccupied_extrema base hbase).2.2.2] with q hq
    simp only [hardOccupiedInterval, dite_eq_left hbase]
    exact ⟨(lt_or_eq_of_le hq.1).imp id (fun e => ⟨rfl, Subtype.ext e⟩),
      (lt_or_eq_of_le hq.2).imp id (fun e => ⟨rfl, Subtype.ext e⟩)⟩

theorem hardOccupiedInterval_strict (base : Measure Level) (hbase : base ≠ 0)
    (atomless : ∀ q : Level, base {q} = 0) :
    (hardOccupiedInterval base).lo < (hardOccupiedInterval base).hi := by
  let c := hardOccupiedInterval base
  by_contra! h
  have he : c.lo = c.hi := c.ordered.antisymm h
  have hl : c.ownsLo = true := (hardOccupiedInterval_owned base hbase).1
  have hr : c.ownsHi = true := (hardOccupiedInterval_owned base hbase).2.1
  have hs : ownedLevels c = {c.lo} := by
    ext q
    simp only [ownedLevels, mem_ofPred_eq, hl, hr, true_and, ← he, mem_singleton_iff]
    exact ⟨fun hq => le_antisymm (hq.2.elim le_of_lt Eq.le) (hq.1.elim le_of_lt Eq.le),
      fun hq => ⟨Or.inr hq.symm, Or.inr hq⟩⟩
  apply hbase
  rw [← hardOccupiedInterval_carried base, show ownedLevels (hardOccupiedInterval base) = {c.lo} from hs]
  exact Measure.restrict_eq_zero.mpr (atomless c.lo)

def buildHardTrialHierarchy
    (cutter : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ) (cuts : CutData)
    (firstParents : List ℕ) [IsFiniteMeasure (retainedIncreasing D μ cuts)]
    (atomless : ∀ q : Level, retainedIncreasing D μ cuts {q} = 0)
    (hH : 0 < bottomWidth D.N D.ρ) (hu : 0 < bandScale D.N D.ρ)
    (hv : 0 < bandValue D.s i) : Hierarchy :=
  let I := hardTrialDescentInput cutter windows D μ K i cuts atomless hH hu hv
  buildHardHierarchy I cuts firstParents (rootDepth I.bottomWidth K.rootFactor (bandValue D.s i))
    (hardOccupiedInterval I.base)

theorem strictEnds_owner_count {cell core : OwnedInterval} {ends : List OwnedInterval}
    (h : StrictEnds cell core ends) (q : Level) :
    (ends ++ [core]).countP (fun a => decide (q ∈ ownedLevels a)) =
      if q ∈ ownedLevels cell then 1 else 0 := by
  obtain ⟨l, r, rfl, hin, hlo, hmid, hll, hlr, hmid', hhi, hrl, hrr⟩ := h
  obtain ⟨hl, hr, hc⟩ := strictEnds_partition
    ⟨l, r, rfl, hin, hlo, hmid, hll, hlr, hmid', hhi, hrl, hrr⟩
  by_cases hq : q ∈ ownedLevels cell
  <;> by_cases h₁ : q < core.lo <;> by_cases h₂ : core.hi < q
  <;> simp [hl, hr, hc, hq, h₁, h₂, ← not_lt]
  · exact False.elim (not_lt_of_ge core.ordered (h₂.trans h₁))

theorem count_ownedLevels_of_pairwise (pieces : List OwnedInterval) (q : Level)
    (hd : pieces.Pairwise (fun a b => Disjoint (ownedLevels a) (ownedLevels b))) :
    pieces.countP (fun a => decide (q ∈ ownedLevels a)) =
      if ∃ c ∈ pieces, q ∈ ownedLevels c then 1 else 0 := by
  induction pieces with
  | nil => simp
  | cons a pieces ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hd
    by_cases hq : q ∈ ownedLevels a
    · have hn : ¬∃ c ∈ pieces, q ∈ ownedLevels c :=
        fun ⟨c, hm, hc⟩ => Set.disjoint_left.mp (ha c hm) hq hc
      simp [hq, hn, ih ht]
    · simp [hq, ih ht]

theorem HardGridCells.owner_count {g : OwnedInterval} {U : ℝ}
    (G : HardGridCells g U) (q : Level) :
    G.cells.countP (fun a => decide (q ∈ ownedLevels a)) =
      if q ∈ ownedLevels g then 1 else 0 := by
  have hdisj : G.cells.Pairwise (fun a b => Disjoint (ownedLevels a) (ownedLevels b)) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    let i' : Fin (G.cells.map ownedLevels).length := ⟨i, by simpa using hi⟩
    let j' : Fin (G.cells.map ownedLevels).length := ⟨j, by simpa using hj⟩
    have hne : i' ≠ j' := fun h => (Nat.ne_of_lt hij) (congrArg Fin.val h)
    simpa [i', j'] using G.ordered.2.1 i' j' hne
  rw [count_ownedLevels_of_pairwise G.cells q hdisj, ← G.cover]
  congr 1
  simp [listedParts]

def HardDescent.accountedIntervals (r : HardDescent) : List OwnedInterval :=
  r.meshes.flatMap hardMeshPayments ++
  r.formed.flatMap (fun l => (l.getLast?.map Core.guardEnds).getD []) ++
  r.final.map (fun entry => entry.2.untrimmed)

theorem sum_filterMap_optional {α β : Type} (items : List (Option α))
    (run : α → β) (count : β → ℕ) :
    ((items.filterMap fun child => child.map run).map count).sum =
      (items.map fun child => (child.map fun c => count (run c)).getD 0).sum := by
  induction items with
  | nil => rfl
  | cons head rest ih => cases head <;> simp [ih]

theorem descendHard_owner_count (I : HardDescentInput) (depth : ℕ) (ancestors : List Core)
    (node : HardDescendant I depth) (hc : node.core.untrimmed.lo < node.core.untrimmed.hi)
    (q : Level) :
    (descendHard I depth ancestors node).accountedIntervals.countP
        (fun a => decide (q ∈ ownedLevels a)) =
      if q ∈ ownedLevels node.core.untrimmed then 1 else 0 := by
  induction depth generalizing ancestors with
  | zero =>
    have hg := node.guard_on
    simp only [Nat.not_lt_zero, decide_false, HardCoreGuard, Bool.false_eq_true, ↓reduceIte] at hg
    simp [descendHard, HardDescent.accountedIntervals, hg]
  | succ d ih =>
    let owns := fun a : OwnedInterval => decide (q ∈ ownedLevels a)
    have guardOn : HardCoreGuard node.core (I.guard (I.width (d + 1))) true := by
      simpa using node.guard_on
    have hguard := hardCoreGuard_owner_count node.core _ hc guardOn q
    by_cases hg : node.core.guarded.isSome
    · let g := node.core.guarded.get hg
      have hgg : node.core.guarded = some g := Option.eq_some_of_isSome hg
      let grid := I.grid g (I.width d) (node.guard_strict hgg).2.1 (I.width_pos d)
      let children := fun j : Fin grid.cells.length =>
        hardMeshChild I d (node.core.address ++ [j.val]) (grid.cells[j.val]'j.isLt)
      let path := ancestors ++ [node.core]
      let mesh : HardMesh := ⟨path, grid.cells, fun j => (children j).map HardDescendant.core⟩
      let runs := (List.ofFn children).filterMap fun child => child.map (descendHard I d path)
      let payment := fun j : Fin grid.cells.length =>
        match (children j).map HardDescendant.core with
        | none => [grid.cells[j.val]'j.isLt]
        | some c => c.reserveEnds
      let rc := fun r : HardDescent => r.accountedIntervals.countP owns
      have childCount (j : Fin grid.cells.length) :
          (payment j).countP owns + ((children j).map fun a => rc (descendHard I d path a)).getD 0 =
            [grid.cells[j.val]'j.isLt].countP owns := by
        cases hchild : children j with
        | none => simp [payment, hchild]
        | some child =>
          have hspec := hardMeshChild_some I d _ _ child hchild
          obtain ⟨_, _, l, r, _, hw⟩ := hspec
          obtain ⟨_, _, hchildStrict, _, _, _, _, _, _, _, hends, _, _⟩ := hw
          have hreserve := strictEnds_owner_count hends q
          rw [List.countP_append, List.countP_singleton] at hreserve
          simp only [payment, hchild, Option.map_some, Option.getD_some, rc]
          rw [ih path child hchildStrict]
          simpa [owns] using hreserve
      have hmesh : (hardMeshPayments mesh).countP owns + (runs.map rc).sum =
          grid.cells.countP owns := by
        have hpay : (hardMeshPayments mesh).countP owns =
            (List.ofFn fun j => (payment j).countP owns).sum := by
          change ((List.ofFn payment).flatMap id).countP owns = _
          simp only [List.countP_flatMap, List.map_ofFn, Function.comp_def, id_eq]
        have hrun : (runs.map rc).sum =
            (List.ofFn fun j => ((children j).map fun a => rc (descendHard I d path a)).getD 0).sum := by
          rw [sum_filterMap_optional]
          simp [List.map_ofFn, Function.comp_def]
        have hcoun : grid.cells.countP owns =
            (List.ofFn fun j : Fin grid.cells.length => [grid.cells[j.val]'j.isLt].countP owns).sum := by
          have he := List.countP_flatMap (p := owns) (l := grid.cells) (f := fun x => [x])
          rw [show grid.cells.flatMap (fun x => [x]) = grid.cells by simp] at he
          rw [he]
          conv_lhs => rw [← List.ofFn_getElem (xs := grid.cells), List.map_ofFn]
          rfl
        simp only [hpay, hrun, hcoun, List.sum_ofFn, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => childCount j)
      have hrecursive : (runs.map rc).sum =
          ((runs.flatMap HardDescent.meshes).flatMap hardMeshPayments).countP owns +
          ((runs.flatMap HardDescent.formed).flatMap
            (fun l => (l.getLast?.map Core.guardEnds).getD [])).countP owns +
          ((runs.flatMap HardDescent.final).map (fun entry => entry.2.untrimmed)).countP owns := by
        simp [rc, HardDescent.accountedIntervals, List.countP_append, List.countP_flatMap,
          List.flatMap_assoc, List.map_flatMap, List.sum_map_add, Function.comp_def, Nat.add_assoc]
      have hgrid := grid.owner_count q
      rw [hgg, List.countP_append, Option.toList_some, List.countP_singleton] at hguard
      simp only [descendHard, dite_eq_left hg, HardDescent.accountedIntervals,
        List.flatMap_cons, List.countP_append, List.getLast?_append, List.getLast?_singleton]
      change (hardMeshPayments mesh).countP owns +
          ((runs.flatMap HardDescent.meshes).flatMap hardMeshPayments).countP owns +
          (node.core.guardEnds.countP owns +
            ((runs.flatMap HardDescent.formed).flatMap
              (fun l => (l.getLast?.map Core.guardEnds).getD [])).countP owns) +
          ((runs.flatMap HardDescent.final).map (fun entry => entry.2.untrimmed)).countP owns = _
      simp only [owns, decide_eq_true_eq] at hmesh hrecursive hguard hgrid ⊢
      omega
    · have hnone : node.core.guarded = none := Option.not_isSome_iff_eq_none.mp hg
      simpa [descendHard, hg, HardDescent.accountedIntervals, hnone] using hguard

theorem hardLatticeMesh_length (g : OwnedInterval) (U : ℝ) (hU : 0 < U)
    (hg : g.lo < g.hi) : (hardLatticeMesh g U hU hg).length < 2 + ownedLength g / U := by
  have hlh : (g.lo : ℝ) / U ≤ (g.hi : ℝ) / U :=
    div_le_div_of_nonneg_right g.ordered hU.le
  have hInt : ⌊(g.lo : ℝ) / U⌋ ≤ ⌈(g.hi : ℝ) / U⌉ :=
    (Int.floor_mono hlh).trans (Int.floor_le_ceil _)
  have hcount : (((hardLatticeMesh g U hU hg).length : ℕ) : ℝ) =
      (⌈(g.hi : ℝ) / U⌉ : ℤ) - ((⌊(g.lo : ℝ) / U⌋ : ℤ) : ℝ) := by
    simp only [hardLatticeMesh, List.length_ofFn, Finset.length_sort, hardLatticeIndices]
    exact_mod_cast Int.card_Ico_of_le _ _ hInt
  rw [hcount, ownedLength, sub_div]
  linarith [Int.sub_one_lt_floor ((g.lo : ℝ) / U), Int.ceil_lt_add_one ((g.hi : ℝ) / U)]

theorem buildHardHierarchy_bottom_indexed (I : HardDescentInput) (cuts : CutData)
    (firstParents : List ℕ) (depth : ℕ) (hull : OwnedInterval) (j : ℕ) (core : Core) :
    let h := buildHardHierarchy I cuts firstParents depth hull
    h.bottom[j]? = some core →
    ∃ path ∈ h.formed, h.chain[j]? = some path ∧ path.getLast? = some core ∧
      core.width = I.bottomWidth ∧ core.guarded = none ∧ finalInterval h core = core.untrimmed := by
  dsimp [buildHardHierarchy]
  by_cases hzero : I.base = 0
  · simp [hzero]
  · let run := descendHard I depth [] (hardRoot I depth hull)
    simp only [ite_eq_right hzero, List.getElem?_map]
    change (run.final[j]?).map Prod.snd = some core →
      ∃ path ∈ run.formed, (run.final[j]?).map Prod.fst = some path ∧
        path.getLast? = some core ∧ core.width = I.bottomWidth ∧ core.guarded = none ∧ _
    intro h
    cases hr : run.final[j]? with
    | none => simp [hr] at h
    | some pair =>
      simp only [hr, Option.map_some, Option.some.injEq] at h
      subst core
      have hmem := List.mem_iff_getElem?.2 ⟨j, hr⟩
      obtain ⟨hf, hl, hw, hg, _⟩ := descendHard_final I depth [] (hardRoot I depth hull) pair hmem
      exact ⟨pair.1, hf, rfl, hl, hw, hg, rfl⟩

theorem pairwise_ownedLevels_of_count (pieces : List OwnedInterval)
    (h : ∀ q : Level, pieces.countP (fun a => decide (q ∈ ownedLevels a)) ≤ 1) :
    pieces.Pairwise (fun a b => Disjoint (ownedLevels a) (ownedLevels b)) := by
  induction pieces with
  | nil => simp
  | cons a pieces ih =>
    rw [List.pairwise_cons]
    refine ⟨?_, ih ?_⟩
    · intro b hb
      apply Set.disjoint_left.mpr
      intro q hqa hqb
      have hp : 0 < pieces.countP (fun a => decide (q ∈ ownedLevels a)) :=
        List.countP_pos_iff.mpr ⟨b, hb, decide_eq_true hqb⟩
      have h' := h q
      simp only [List.countP_cons, decide_eq_true hqa, ite_true] at h'
      omega
    · intro q
      have h' := h q
      rw [List.countP_cons] at h'
      omega

theorem hardFinalCarrier_measurable (D : Trial) (μ : Profile D.s) (h : Hierarchy) :
    MeasurableSet (hardFinalCarrier D μ h) := by
  let w := fun q : Level => cdf D q - D.s
  have hm : Measurable (fun q : Level => cdf D q) :=
    (Paper.parisiCDF_monotone D.profile.val).measurable.comp measurable_subtype_coe
  have hw : Measurable w := hm.sub_const _
  have hq : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hrank : MeasurableSet (w ⁻¹' Ioo 0 (1 - D.s)) := hw measurableSet_Ioo
  have hinc : MeasurableSet {q : Level | increasingBlock (atProfile D μ)
      ⌊w q / endpointWidth D.N⌋₊} :=
    (hw.div_const _).nat_floor
      (Set.to_countable {j : ℕ | increasingBlock (atProfile D μ) j}).measurableSet
  have heq : MeasurableSet {q : Level | freeQuantile D (w q) = q} :=
    measurableSet_eq_fun (hq.comp hw) measurable_id
  refine (h.cuts.retainedBorel.inter (hrank.inter (hinc.inter heq))).inter ?_
  have he : h.bottom.map (finalCore h) = (h.bottom.map (finalInterval h)).map ownedLevels := by
    rw [List.map_map]
    rfl
  rw [he]
  exact listedOwnedLevels_borel _

theorem buildHardHierarchy_paidOn (I : HardDescentInput) (cuts : CutData)
    (firstParents : List ℕ) (depth : ℕ) (hull : OwnedInterval)
    (hullStrict : I.base ≠ 0 → hull.lo < hull.hi)
    (hullCarries : I.base.restrict (ownedLevels hull) = I.base) :
    let h := buildHardHierarchy I cuts firstParents depth hull
    PaidOn I.base (listedParts (h.bottom.map (finalCore h))) h.paidPieces h.charged := by
  let h := buildHardHierarchy I cuts firstParents depth hull
  let kept := h.bottom.map (finalInterval h)
  have hkept : listedParts (h.bottom.map (finalCore h)) = listedParts (kept.map ownedLevels) := by
    simp only [kept, List.map_map]
    rfl
  change PaidOn I.base (listedParts (h.bottom.map (finalCore h))) h.paidPieces h.charged
  rw [hkept]
  have hfields := buildHardHierarchy_fields I cuts firstParents depth hull
  have hcharged : h.charged = I.base.restrict (listedParts (kept.map ownedLevels))ᶜ :=
    hfields.2.2.2.2.2.2.2.2.trans (congrArg (fun s => I.base.restrict sᶜ) hkept)
  have hconservation := buildHardHierarchy_restrict_conservation I cuts firstParents depth hull
  change h.charged + I.base.restrict (listedParts (h.bottom.map (finalCore h))) = I.base at hconservation
  rw [hkept] at hconservation
  by_cases hn : I.base = 0
  · simp [PaidOn, h, kept, buildHardHierarchy, hn, hierarchyPayments]
  · let run := descendHard I depth [] (hardRoot I depth hull)
    have haccount : h.paidPieces ++ kept = run.accountedIntervals := by
      simp [h, kept, buildHardHierarchy, hn, HardDescent.accountedIntervals,
        hierarchyPayments, Function.comp_def, finalInterval]
      rfl
    have hc (q : Level) := descendHard_owner_count I depth [] (hardRoot I depth hull) (hullStrict hn) q
    have hd := pairwise_ownedLevels_of_count (h.paidPieces ++ kept) fun q => by
      rw [haccount, hc q]
      split <;> decide
    have hcover : listedParts ((h.paidPieces ++ kept).map ownedLevels) = ownedLevels hull := by
      ext q
      have he := hc q
      rw [← haccount, count_ownedLevels_of_pairwise _ q hd] at he
      change (if ∃ c ∈ h.paidPieces ++ kept, q ∈ ownedLevels c then 1 else 0) =
        (if q ∈ ownedLevels hull then 1 else 0) at he
      rw [mem_listedOwnedLevels]
      by_cases hmem : q ∈ ownedLevels hull <;> simpa [hmem] using he
    obtain ⟨hpaid, _, hsep⟩ := List.pairwise_append.mp hd
    have hsep' : Disjoint (listedParts (kept.map ownedLevels))
        (listedParts (h.paidPieces.map ownedLevels)) := by
      rw [Set.disjoint_left]
      intro q hq hr
      obtain ⟨a, ha, hqa⟩ := (mem_listedOwnedLevels kept q).mp hq
      obtain ⟨b, hb, hqb⟩ := (mem_listedOwnedLevels h.paidPieces q).mp hr
      exact Set.disjoint_left.mp (hsep b hb a ha) hqb hqa
    have hcomplement : listedParts (h.paidPieces.map ownedLevels) =
        (listedParts (kept.map ownedLevels))ᶜ ∩ ownedLevels hull := by
      have hparts : listedParts (h.paidPieces.map ownedLevels) ∪
          listedParts (kept.map ownedLevels) = ownedLevels hull := by
        rw [← hcover]
        ext q
        simp only [mem_union, mem_listedOwnedLevels, List.mem_append]
        grind
      rw [← hparts]
      ext q
      have hsepPoint : q ∈ listedParts (kept.map ownedLevels) →
          q ∉ listedParts (h.paidPieces.map ownedLevels) :=
        fun hq hr => Set.disjoint_left.mp hsep' hq hr
      simp only [mem_inter_iff, mem_compl_iff, mem_union]
      grind
    refine ⟨?_, ?_, hcharged, ?_, hconservation⟩
    · intro p hp
      refine ⟨reserve_ownedLevels_measurable p, hsep'.mono_right ?_⟩
      intro q hq
      simp only [listedParts, mem_iUnion, List.mem_map]
      exact ⟨ownedLevels p, ⟨p, hp, rfl⟩, hq⟩
    · intro i j hij
      have hne : i.val ≠ j.val := fun hh => hij (Fin.ext hh)
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact hpaid.rel_getElem_of_lt i.isLt j.isLt hl
      · exact (hpaid.rel_getElem_of_lt j.isLt i.isLt hl).symm
    · calc
        h.charged = I.base.restrict (listedParts (kept.map ownedLevels))ᶜ := hcharged
        _ = (I.base.restrict (ownedLevels hull)).restrict (listedParts (kept.map ownedLevels))ᶜ :=
          congrArg (fun m : Measure Level => m.restrict _) hullCarries.symm
        _ = I.base.restrict (listedParts (h.paidPieces.map ownedLevels)) := by
          rw [Measure.restrict_restrict (listedOwnedLevels_borel kept).compl, ← hcomplement]
        _ = (h.paidPieces.map fun p => I.base.restrict (ownedLevels p)).sum :=
          reserveParts_restrict_sum I.base h.paidPieces hpaid

theorem descendHard_stopped (I : HardDescentInput) (d : ℕ) (ancestors : List Core)
    (node : HardDescendant I (d + 1)) (hg : node.core.guarded = none) :
    descendHard I (d + 1) ancestors node = ⟨[ancestors ++ [node.core]], [], []⟩ := by
  simp [descendHard, hg]

theorem mem_hardChildRuns {α β : Type} {n : ℕ} (f : Fin n → Option α) (run : α → β) (r : β) :
    r ∈ (List.ofFn f).filterMap (fun a => a.map run) ↔
      ∃ j child, f j = some child ∧ run child = r := by
  simp only [List.mem_filterMap, List.mem_ofFn]
  constructor
  · rintro ⟨opt, ⟨j, hj⟩, hr⟩
    cases opt with
    | none => simp at hr
    | some child => exact ⟨j, child, hj, Option.some.inj hr⟩
  · rintro ⟨j, child, hj, rfl⟩
    exact ⟨some child, ⟨j, hj⟩, rfl⟩

theorem descendHard_formed_last (I : HardDescentInput) (depth : ℕ) (ancestors : List Core)
    (node : HardDescendant I depth) (path : List Core)
    (hm : path ∈ (descendHard I depth ancestors node).formed) :
    ∃ (tail : List Core) (d : ℕ) (endNode : HardDescendant I d),
      path = (ancestors ++ [node.core]) ++ tail ∧ d ≤ depth ∧
      path.getLast? = some endNode.core := by
  induction depth generalizing ancestors with
  | zero =>
    simp [descendHard] at hm
    subst path
    exact ⟨[], 0, node, by simp, le_rfl, by simp⟩
  | succ d ih =>
    by_cases hg : node.core.guarded.isSome
    · simp only [descendHard, dite_eq_left hg, List.mem_cons, List.mem_flatMap] at hm
      rcases hm with rfl | ⟨run, hrun, hp⟩
      · exact ⟨[], d + 1, node, by simp, le_rfl, by simp⟩
      · obtain ⟨j, child, _, rfl⟩ := (mem_hardChildRuns _ _ _).mp hrun
        obtain ⟨tail, e, endNode, hpath, he, hlast⟩ := ih _ child hp
        exact ⟨[child.core] ++ tail, e, endNode, by simpa [List.append_assoc] using hpath,
          he.trans (Nat.le_succ d), hlast⟩
    · simp [descendHard, hg] at hm
      subst path
      exact ⟨[], d + 1, node, by simp, le_rfl, by simp⟩

theorem descendHard_first_mesh (I : HardDescentInput) (d : ℕ) (ancestors : List Core)
    (node : HardDescendant I (d + 1)) (g : OwnedInterval) (hg : node.core.guarded = some g) :
    let run := descendHard I (d + 1) ancestors node
    ∃ mesh, run.meshes.head? = some mesh ∧ mesh.parent = ancestors ++ [node.core] ∧
      HardMeshOn g (I.width d) mesh ∧
      ∀ (j : Fin mesh.cells.length) c, mesh.children j = some c →
        c.address = node.core.address ++ [j.val] ∧ c.cell = mesh.cells[j.val]'j.isLt ∧
        parentOfCore node.core c ∧ (mesh.parent ++ [c]) ∈ run.formed := by
  have hs := Option.isSome_of_eq_some hg
  let g' := node.core.guarded.get hs
  have he : g' = g := Option.get_of_eq_some hs hg
  have hg' : node.core.guarded = some g' := Option.eq_some_of_isSome hs
  let grid := I.grid g' (I.width d) (node.guard_strict hg').2.1 (I.width_pos d)
  let path := ancestors ++ [node.core]
  let kids := fun j : Fin grid.cells.length =>
    hardMeshChild I d (node.core.address ++ [j.val]) (grid.cells[j.val]'j.isLt)
  let mesh : HardMesh := ⟨path, grid.cells, fun j => (kids j).map HardDescendant.core⟩
  refine ⟨mesh, ?_, rfl, ?_, ?_⟩
  · simp [descendHard, hs, mesh, path, kids, grid, g']
  · rw [← he]
    exact ⟨grid.ordered, grid.cover, grid.exactCells⟩
  · intro j c hc
    change (kids j).map HardDescendant.core = some c at hc
    cases hkid : kids j with
    | none => simp [hkid] at hc
    | some n =>
      simp only [hkid, Option.map_some, Option.some.injEq] at hc
      subst c
      obtain ⟨ha, hcell, _, _, _, _⟩ := hardMeshChild_some I d _ _ n hkid
      have hcIn : ownedLevels n.core.cell ⊆ ownedLevels g' := by
        intro q hq
        rw [← grid.cover]
        simp only [listedParts, mem_iUnion, List.mem_map]
        exact ⟨ownedLevels n.core.cell, ⟨n.core.cell, hcell ▸ List.getElem_mem j.isLt, rfl⟩, hq⟩
      have hgIn : ownedLevels g' ⊆ ownedLevels node.core.untrimmed := by
        intro q hq
        have hbounds := reserve_owned_bounds hq
        have hstrict := node.guard_strict hg'
        exact ⟨Or.inl (hstrict.1.trans_le hbounds.1), Or.inl (hbounds.2.trans_lt hstrict.2.2)⟩
      refine ⟨ha, hcell, ⟨?_, g', hg', hcIn, hgIn⟩, ?_⟩
      · rw [node.width_eq, n.width_eq, I.width_succ]
      · simp only [descendHard, dite_eq_left hs, List.mem_cons, List.mem_flatMap]
        exact Or.inr ⟨descendHard I d path n, (mem_hardChildRuns _ _ _).mpr ⟨j, n, hkid, rfl⟩,
          descendHard_self I d path n⟩

theorem buildHardTrialHierarchy_paidOn
    (cutter : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ) (cuts : CutData)
    (firstParents : List ℕ) [IsFiniteMeasure (retainedIncreasing D μ cuts)]
    (atomless : ∀ q : Level, retainedIncreasing D μ cuts {q} = 0)
    (hH : 0 < bottomWidth D.N D.ρ) (hu : 0 < bandScale D.N D.ρ)
    (hv : 0 < bandValue D.s i) :
    let h := buildHardTrialHierarchy cutter windows D μ K i cuts firstParents atomless hH hu hv
    PaidOn (retainedIncreasing D μ cuts) (listedParts (h.bottom.map (finalCore h)))
      h.paidPieces h.charged := by
  exact buildHardHierarchy_paidOn _ _ _ _ _
    (fun hb => hardOccupiedInterval_strict _ hb atomless) (hardOccupiedInterval_carried _)

theorem retainedIncreasing_finite (D : Trial) (μ : Profile D.s) (cuts : CutData) :
    IsFiniteMeasure (retainedIncreasing D μ cuts) := by
  let : IsFiniteMeasure (freeRanks D.s) := ⟨by
    simp [freeRanks, Real.volume_Ioo]⟩
  unfold retainedIncreasing
  infer_instance

theorem hardMeasure_atomless_of_density (base : Measure Level) (K : ℝ)
    (hd : base.map (fun q : Level => (q : ℝ)) ≤ ENNReal.ofReal K • volume) (q : Level) :
    base {q} = 0 := by
  have h := hd ({(q : ℝ)} : Set ℝ)
  rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton _)] at h
  have preimage : (fun z : Level => (z : ℝ)) ⁻¹' {(q : ℝ)} = {q} := by
    ext z
    simp [Subtype.ext_iff]
  rw [preimage] at h
  simpa using h

theorem hardOccupiedInterval_clock (base : Measure Level) (hbase : base ≠ 0)
    (m : Level → ℝ) (hm : Monotone m) (v : ℝ) (hband : ∀ᵐ z ∂base, v ≤ m z)
    (q : Level) (hq : (hardOccupiedInterval base).lo < q) : v ≤ m q := by
  by_contra! hv
  let : (ae base).NeBot := ae_neBot.mpr hbase
  let levelValue := fun z : Level => (z : ℝ)
  have hlow : ∀ᵐ z ∂base, (q : ℝ) ≤ levelValue z := by
    filter_upwards [hband] with z hz
    exact show q ≤ z from le_of_not_gt fun hzq => hv.not_ge (hz.trans (hm hzq.le))
  have hu : ∀ᵐ z ∂base, levelValue z ≤ 1 := Eventually.of_forall fun z => z.property.2
  have hb : (ae base).IsBoundedUnder (· ≤ ·) levelValue := ⟨1, hu⟩
  have hc := le_essInf_of_ae_le (q : ℝ) hlow hb.isCoboundedUnder_ge
  have hq' : ((hardOccupiedInterval base).lo : ℝ) < (q : ℝ) := hq
  rw [hardOccupiedInterval, dite_eq_left hbase] at hq'
  exact hq'.not_ge hc

def HardHierarchyTraversalV2Statement : Prop :=
  ∀ (cutter : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (D : Trial) (μ : Profile D.s) (K : Constants D.β) (i : ℕ) (cuts : CutData)
    (firstParents : List ℕ) [IsFiniteMeasure (retainedIncreasing D μ cuts)]
    (atomless : ∀ q : Level, retainedIncreasing D μ cuts {q} = 0)
    (hH : 0 < bottomWidth D.N D.ρ) (hu : 0 < bandScale D.N D.ρ) (hv : 0 < bandValue D.s i),
    (retainedIncreasing D μ cuts ≠ 0 →
      0 < rootDepth (bottomWidth D.N D.ρ) K.rootFactor (bandValue D.s i)) →
    HierarchyOn D μ (buildHardTrialHierarchy cutter windows D μ K i cuts firstParents atomless hH hu hv) cuts

def HardHierarchyCountsV2Statement : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (I : HardDescentInput) (cuts : CutData) (firstParents : List ℕ) (depth : ℕ)
      (hull : OwnedInterval),
      ownedLength hull ≤ I.width depth →
      let h := buildHardHierarchy I cuts firstParents depth hull
      (∀ U > 0, ((hardWidthCells h U).length : ℝ) ≤ C * (1 + I.width depth / U)) ∧
      (h.positions.card : ℝ) ≤ C * (1 + I.width depth / I.bottomWidth)

theorem descendHard_final_owned (I : HardDescentInput) (depth : ℕ) (ancestors : List Core)
    (node : HardDescendant I depth) (hs : node.core.untrimmed.lo < node.core.untrimmed.hi)
    (pair : List Core × Core) (hp : pair ∈ (descendHard I depth ancestors node).final) :
    ownedLevels pair.2.untrimmed ⊆ ownedLevels node.core.untrimmed := by
  intro q hq
  have hm : pair.2.untrimmed ∈ (descendHard I depth ancestors node).accountedIntervals := by
    unfold HardDescent.accountedIntervals
    exact List.mem_append_right _ (List.mem_map.mpr ⟨pair, hp, rfl⟩)
  have hpos : 0 < (descendHard I depth ancestors node).accountedIntervals.countP
      (fun a => decide (q ∈ ownedLevels a)) :=
    List.countP_pos_iff.mpr ⟨_, hm, decide_eq_true hq⟩
  rw [descendHard_owner_count I depth ancestors node hs] at hpos
  by_contra hn
  simp [hn] at hpos

theorem flatMap_optionRows {α β : Type} (items : List (Option α)) (row : α → List β) :
    (items.filterMap id).flatMap row =
      (items.map fun item => (item.map row).getD []).flatten := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    change (rest.filterMap (fun x => x)).flatMap row = _ at ih
    cases a <;> simp [ih]

theorem descendHard_final_order (I : HardDescentInput) (depth : ℕ) (ancestors : List Core)
    (node : HardDescendant I depth) (hs : node.core.untrimmed.lo < node.core.untrimmed.hi) :
    let final := (descendHard I depth ancestors node).final
    (∀ p ∈ final, p.2.untrimmed.lo < p.2.untrimmed.hi) ∧
    final.Pairwise (fun a b => ∀ x ∈ ownedLevels a.2.untrimmed,
      ∀ y ∈ ownedLevels b.2.untrimmed, x < y) := by
  induction depth generalizing ancestors with
  | zero => simp [descendHard, hs]
  | succ d ih =>
    by_cases hg : node.core.guarded.isSome
    · let g := node.core.guarded.get hg
      have hgg : node.core.guarded = some g := Option.eq_some_of_isSome hg
      let grid := I.grid g (I.width d) (node.guard_strict hgg).2.1 (I.width_pos d)
      let children := fun j : Fin grid.cells.length =>
        hardMeshChild I d (node.core.address ++ [j.val]) (grid.cells[j.val]'j.isLt)
      let path := ancestors ++ [node.core]
      let runs := (List.ofFn children).filterMap fun child => child.map (descendHard I d path)
      let rows := fun j : Fin grid.cells.length =>
        ((children j).map fun child => (descendHard I d path child).final).getD []
      have hrows : runs.flatMap HardDescent.final = (List.ofFn rows).flatten := by
        have hopt := flatMap_optionRows
          ((List.ofFn children).map fun child => child.map (descendHard I d path)) HardDescent.final
        simpa [runs, rows, List.filterMap_map, List.map_ofFn, Function.comp_def, Option.map_map]
          using hopt
      have childSpec (j : Fin grid.cells.length) (n : HardDescendant I d)
          (hn : children j = some n) :
          n.core.untrimmed.lo < n.core.untrimmed.hi ∧
          ownedLevels n.core.untrimmed ⊆ ownedLevels (grid.cells[j.val]'j.isLt) := by
        obtain ⟨_, _, l, r, _, hw⟩ := hardMeshChild_some I d _ _ n hn
        obtain ⟨_, _, hstrict, _, _, _, _, _, _, _, hends, _, _⟩ := hw
        obtain ⟨left, right, _, hin, _, _, _, _, _, _, _, _⟩ := hends
        rw [inheritedCore_levels hin]
        exact ⟨hstrict, inter_subset_left⟩
      have rowProp (j : Fin grid.cells.length) :
          (∀ p ∈ rows j, p.2.untrimmed.lo < p.2.untrimmed.hi) ∧
          (rows j).Pairwise (fun a b => ∀ x ∈ ownedLevels a.2.untrimmed,
            ∀ y ∈ ownedLevels b.2.untrimmed, x < y) ∧
          (∀ p ∈ rows j, ownedLevels p.2.untrimmed ⊆ ownedLevels (grid.cells[j.val]'j.isLt)) := by
        cases hj : children j with
        | none => simp [rows, hj]
        | some child =>
          simp only [rows, hj, Option.map_some, Option.getD_some]
          obtain ⟨hlt, hsub⟩ := childSpec j child hj
          exact ⟨(ih path child hlt).1, (ih path child hlt).2, fun p hp =>
            (descendHard_final_owned I d path child hlt p hp).trans hsub⟩
      simp only [descendHard, dite_eq_left hg]
      change (∀ p ∈ runs.flatMap HardDescent.final, _) ∧ (runs.flatMap HardDescent.final).Pairwise _
      rw [hrows, List.pairwise_flatten]
      refine ⟨?_, ?_, ?_⟩
      · intro p hp
        obtain ⟨row, hrow, hp⟩ := List.mem_flatten.mp hp
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
        exact (rowProp j).1 p hp
      · intro row hrow
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
        exact (rowProp j).2.1
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        simp only [List.getElem_ofFn]
        let ei : Fin grid.cells.length := ⟨i, by simpa using hi⟩
        let ej : Fin grid.cells.length := ⟨j, by simpa using hj⟩
        let i' : Fin (grid.cells.map ownedLevels).length :=
          ⟨i, by simpa only [List.length_map] using (show i < grid.cells.length from ei.isLt)⟩
        let j' : Fin (grid.cells.map ownedLevels).length :=
          ⟨j, by simpa only [List.length_map] using (show j < grid.cells.length from ej.isLt)⟩
        have hlt : i' < j' := hij
        intro a ha b hb x hx y hy
        have hx' : x ∈ (grid.cells.map ownedLevels)[i'.val]'i'.isLt := by
          simpa [i', ei] using (rowProp ei).2.2 a ha hx
        have hy' : y ∈ (grid.cells.map ownedLevels)[j'.val]'j'.isLt := by
          simpa [j', ej] using (rowProp ej).2.2 b hb hy
        apply lt_of_le_of_ne (grid.ordered.2.2 i' j' hlt x hx' y hy')
        intro he
        exact Set.disjoint_left.mp (grid.ordered.2.1 i' j' hlt.ne) hx' (he ▸ hy')
    · simp [descendHard, hg]

theorem descendHard_parent_chain (I : HardDescentInput) (depth : ℕ) (ancestors : List Core)
    (node : HardDescendant I depth)
    (initial : (ancestors ++ [node.core]).IsChain parentOfCore)
    (path : List Core) (hp : path ∈ (descendHard I depth ancestors node).formed) :
    path.IsChain parentOfCore := by
  induction depth generalizing ancestors with
  | zero =>
    simp [descendHard] at hp
    subst path
    exact initial
  | succ d ih =>
    by_cases hs : node.core.guarded.isSome
    · let g := node.core.guarded.get hs
      have hg : node.core.guarded = some g := Option.eq_some_of_isSome hs
      let grid := I.grid g (I.width d) (node.guard_strict hg).2.1 (I.width_pos d)
      let kids := fun j : Fin grid.cells.length =>
        hardMeshChild I d (node.core.address ++ [j.val]) (grid.cells[j.val]'j.isLt)
      let here := ancestors ++ [node.core]
      obtain ⟨mesh, hm, _, _, hchild⟩ := descendHard_first_mesh I d ancestors node g hg
      have he : mesh = (⟨here, grid.cells, fun j => (kids j).map HardDescendant.core⟩ : HardMesh) := by
        simp only [descendHard, dite_eq_left hs, List.head?_cons, Option.some.injEq] at hm
        exact hm.symm
      simp only [descendHard, dite_eq_left hs, List.mem_cons, List.mem_flatMap] at hp
      rcases hp with rfl | ⟨run, hrun, hp⟩
      · exact initial
      · obtain ⟨j, child, hk, rfl⟩ := (mem_hardChildRuns _ _ _).mp hrun
        subst mesh
        change kids j = some child at hk
        have hchildEq : (kids j).map HardDescendant.core = some child.core := by rw [hk]; rfl
        have hlink := (hchild j child.core hchildEq).2.2.1
        apply ih here child _ hp
        apply initial.append (List.IsChain.singleton child.core)
        intro a ha b hb
        have ha' : node.core = a := by simpa [here] using ha
        have hb' : child.core = b := by simpa using hb
        subst a
        subst b
        exact hlink
    · simp [descendHard, hs] at hp
      subst path
      exact initial

theorem buildHardHierarchy_ordered_bottom (I : HardDescentInput) (cuts : CutData)
    (firstParents : List ℕ) (depth : ℕ) (hull : OwnedInterval)
    (hullStrict : I.base ≠ 0 → hull.lo < hull.hi) :
    let h := buildHardHierarchy I cuts firstParents depth hull
    OrderedParts (h.bottom.map (finalCore h)) := by
  let h := buildHardHierarchy I cuts firstParents depth hull
  change OrderedParts (h.bottom.map (finalCore h))
  by_cases hb : I.base = 0
  · simp [h, buildHardHierarchy, hb, OrderedParts]
  · let run := descendHard I depth [] (hardRoot I depth hull)
    let parts := run.final.map (fun p => ownedLevels p.2.untrimmed)
    have he : h.bottom.map (finalCore h) = parts := by
      simp [h, buildHardHierarchy, hb, parts, run, finalCore, finalInterval, Function.comp_def]
    rw [he]
    obtain ⟨hstrict, horder⟩ := descendHard_final_order I depth [] (hardRoot I depth hull) (hullStrict hb)
    have hpair : parts.Pairwise (fun a b => ∀ x ∈ a, ∀ y ∈ b, x < y) := by
      apply List.pairwise_map.mpr
      exact horder
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
      exact hardOwnedInterval_part _ (hstrict row hrow)
    · intro i j hne
      apply Set.disjoint_left.mpr
      intro q hq hr
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (lt_irrefl q) (hpair.rel_getElem_of_lt i.isLt j.isLt hlt q hq q hr)
      · exact (lt_irrefl q) (hpair.rel_getElem_of_lt j.isLt i.isLt hlt q hr q hq)
    · intro i j hlt x hx y hy
      exact (hpair.rel_getElem_of_lt i.isLt j.isLt hlt x hx y hy).le

theorem buildHardHierarchy_parent_chain (I : HardDescentInput) (cuts : CutData)
    (firstParents : List ℕ) (depth : ℕ) (hull : OwnedInterval) :
    let h := buildHardHierarchy I cuts firstParents depth hull
    ∀ path ∈ h.formed, path.IsChain parentOfCore := by
  intro h path hp
  by_cases hz : I.base = 0
  · simp [h, buildHardHierarchy, hz] at hp
  · have hp' : path ∈ (descendHard I depth [] (hardRoot I depth hull)).formed := by
      simpa [h, buildHardHierarchy, hz] using hp
    exact descendHard_parent_chain I depth [] (hardRoot I depth hull) (List.IsChain.singleton _) path hp'

def HardHierarchyAddressesV2Statement : Prop :=
  ∀ (I : HardDescentInput) (cuts : CutData) (parents : List ℕ) (depth : ℕ) (hull : OwnedInterval),
    let h := buildHardHierarchy I cuts parents depth hull
    h.formed.Nodup ∧ h.meshes.Nodup ∧ h.chain.Nodup ∧
    ∀ path ∈ h.formed, ∀ root c, h.root = some root → path.getLast? = some c →
      path = [root] ∨ ∃ (m : HardMesh) (j : Fin m.cells.length),
        m ∈ h.meshes ∧ m.children j = some c ∧ path = m.parent ++ [c]

def HardHierarchyMeshesV2Statement : Prop :=
  ∀ (I : HardDescentInput) (cuts : CutData) (parents : List ℕ) (depth : ℕ) (hull : OwnedInterval),
    let h := buildHardHierarchy I cuts parents depth hull
    (∀ m ∈ h.meshes, m.parent ∈ h.formed ∧
      ∃ p g, m.parent.getLast? = some p ∧ p.guarded = some g ∧ I.bottomWidth < p.width ∧
        HardMeshOn g (p.width / 2) m ∧
        ∀ (j : Fin m.cells.length) c, m.children j = some c →
          c.address = p.address ++ [j.val] ∧ c.cell = m.cells[j.val]'j.isLt ∧
          parentOfCore p c ∧ (m.parent ++ [c]) ∈ h.formed) ∧
    ∀ path ∈ h.formed, ∀ p g, path.getLast? = some p → p.guarded = some g → I.bottomWidth < p.width →
      ∃! m : HardMesh, m ∈ h.meshes ∧ m.parent = path

def HardHierarchyBottomCompleteV2Statement : Prop :=
  ∀ (I : HardDescentInput) (cuts : CutData) (parents : List ℕ) (depth : ℕ) (hull : OwnedInterval),
    let h := buildHardHierarchy I cuts parents depth hull
    ∀ path ∈ h.formed, ∀ c, path.getLast? = some c → c.width = I.bottomWidth →
      ∃ j : ℕ, h.chain[j]? = some path ∧ h.bottom[j]? = some c

theorem hardHierarchyTraversalV2_of_deps (addresses : HardHierarchyAddressesV2Statement)
    (meshes : HardHierarchyMeshesV2Statement) (bottom : HardHierarchyBottomCompleteV2Statement) :
    HardHierarchyTraversalV2Statement := by
  intro cutter windows D μ K i cuts parents hfinite atomless hH hu hv _
  let I := hardTrialDescentInput cutter windows D μ K i cuts atomless hH hu hv
  let d := rootDepth I.bottomWidth K.rootFactor (bandValue D.s i)
  let hull := hardOccupiedInterval I.base
  let h := buildHardHierarchy I cuts parents d hull
  change HierarchyOn D μ h cuts
  have hullStrict (hb : I.base ≠ 0) : hull.lo < hull.hi :=
    hardOccupiedInterval_strict _ hb atomless
  have fields := buildHardHierarchy_fields I cuts parents d hull
  obtain ⟨hcuts, _, hmode, hzeroRoot, hempty, hlength, hpos, hpaid, _⟩ := fields
  obtain ⟨hformed, hnodMesh, hchain, hsource⟩ := addresses I cuts parents d hull
  have hc (path : List Core) (hp : path ∈ h.formed) :
      ∃ root c, h.root = some root ∧ path.head? = some root ∧ path.getLast? = some c ∧ coreEnds h c := by
    by_cases hzero : I.base = 0
    · have he := (hempty hzero).1
      simp [h, he] at hp
    · let node := hardRoot I d hull
      have hp' : path ∈ (descendHard I d [] node).formed := by
        simpa [h, node, buildHardHierarchy, hzero] using hp
      obtain ⟨tail, _, last, ht, _, hl⟩ := descendHard_formed_last I d [] node path hp'
      have hhead : path.head? = some node.core := by simp [ht]
      have hroot : h.root = some node.core := by simp [h, node, buildHardHierarchy, hzero]
      have hs : last.core.untrimmed ∈ hierarchySources h := by
        unfold hierarchySources
        exact List.mem_flatMap.mpr ⟨path, hp, by simp [hl]⟩
      have hg (g : OwnedInterval) (he : last.core.guarded = some g) : g ∈ hierarchySources h := by
        unfold hierarchySources
        exact List.mem_flatMap.mpr ⟨path, hp, by simp [hl, he]⟩
      exact ⟨node.core, last.core, hroot, hhead, hl,
        (hpos _).mpr ⟨_, hs, Or.inl rfl⟩, (hpos _).mpr ⟨_, hs, Or.inr rfl⟩,
        fun g he => ⟨(hpos _).mpr ⟨_, hg g he, Or.inl rfl⟩,
          (hpos _).mpr ⟨_, hg g he, Or.inr rfl⟩⟩⟩
  dsimp only [HierarchyOn]
  refine ⟨hcuts, hzeroRoot, hempty, hformed, hnodMesh, hchain, ?_, ?_,
    (meshes I cuts parents d hull).1, (meshes I cuts parents d hull).2, hlength,
    buildHardHierarchy_ordered_bottom I cuts parents d hull hullStrict, ?_, ?_, hpos, hpaid,
    buildHardTrialHierarchy_paidOn cutter windows D μ K i cuts parents atomless hH hu hv⟩
  · intro root hr
    by_cases hz : I.base = 0
    · simp [h, buildHardHierarchy, hz] at hr
    · have hr' : (hardRoot I d hull).core = root := by
        simpa [h, buildHardHierarchy, hz] using hr
      subst root
      refine ⟨rfl, ?_⟩
      simpa [h, buildHardHierarchy, hz] using descendHard_self I d [] (hardRoot I d hull)
  · intro path hp
    obtain ⟨root, c, hroot, hhead, hlast, hends⟩ := hc path hp
    refine ⟨root, c, hroot, hhead, hlast, hends, hsource path hp root c hroot hlast, ?_⟩
    intro t p a ht ha
    have chain := buildHardHierarchy_parent_chain I cuts parents d hull path hp
    obtain ⟨htL, ht⟩ := List.getElem?_eq_some_iff.mp ht
    obtain ⟨haL, ha⟩ := List.getElem?_eq_some_iff.mp ha
    rw [← ht, ← ha]
    exact List.isChain_iff_getElem.mp chain t haL
  · intro j c hj
    obtain ⟨path, hp, hchain, hlast, hw, hg, _⟩ :=
      buildHardHierarchy_bottom_indexed I cuts parents d hull j c hj
    refine ⟨path, hp, hchain, hlast, hw, ?_⟩
    have hm : h.guardBottom = false := hmode
    rw [hm]
    exact hg
  · intro path hp c hc hw _
    exact bottom I cuts parents d hull path hp c hc hw

theorem descendHard_final_complete (I : HardDescentInput) (depth : ℕ) (ancestors : List Core)
    (node : HardDescendant I depth) (path : List Core) (c : Core)
    (hp : path ∈ (descendHard I depth ancestors node).formed) (hl : path.getLast? = some c)
    (hw : c.width = I.bottomWidth) : (path, c) ∈ (descendHard I depth ancestors node).final := by
  induction depth generalizing ancestors with
  | zero =>
    simp [descendHard] at hp
    subst path
    have he : node.core = c := by simpa using hl
    subst c
    simp [descendHard]
  | succ d ih =>
    have hn : I.bottomWidth < node.core.width := by
      rw [node.width_eq, HardDescentInput.width]
      simpa using mul_lt_mul_of_pos_left
        (one_lt_pow₀ (show (1 : ℝ) < 2 by norm_num) (Nat.succ_ne_zero d)) I.bottom_pos
    have hc : path ≠ ancestors ++ [node.core] := by
      intro he
      have hcc : node.core = c := by simpa [he] using hl
      exact hn.ne (hw.symm.trans (congrArg Core.width hcc).symm)
    by_cases hs : node.core.guarded.isSome
    · simp only [descendHard, dite_eq_left hs, List.mem_cons, List.mem_flatMap] at hp
      obtain ⟨run, hr, hp'⟩ := hp.resolve_left hc
      obtain ⟨_, child, _, he⟩ := (mem_hardChildRuns _ _ _).mp hr
      simp only [descendHard, dite_eq_left hs, List.mem_flatMap]
      exact ⟨run, hr, he ▸ ih _ child (he.symm ▸ hp')⟩
    · simp [descendHard, hs] at hp
      exact False.elim (hc hp)

theorem hardHierarchyBottomCompleteV2 : HardHierarchyBottomCompleteV2Statement := by
  intro I cuts parents depth hull h path hp c hl hw
  by_cases hz : I.base = 0
  · simp [h, buildHardHierarchy, hz] at hp
  · let run := descendHard I depth [] (hardRoot I depth hull)
    have hp' : path ∈ run.formed := by simpa [h, buildHardHierarchy, hz, run] using hp
    have hf := descendHard_final_complete I depth [] (hardRoot I depth hull) path c hp' hl hw
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hf
    refine ⟨j, ?_, ?_⟩
    · simpa [h, buildHardHierarchy, hz, List.getElem?_map] using congrArg (Option.map Prod.fst) hj
    · simpa [h, buildHardHierarchy, hz, List.getElem?_map] using congrArg (Option.map Prod.snd) hj

end SKUpper
