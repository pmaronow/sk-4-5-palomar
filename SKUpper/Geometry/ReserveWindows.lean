module
public import SKUpper.Definitions.Partitions
public import SKPortable.Quantiles

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal Classical

namespace SKUpper

def inheritedReserveInterval (cell : OwnedInterval) (l r : Level)
    (_hl : cell.lo ≤ l) (_hr : r ≤ cell.hi) (hlr : l ≤ r) : OwnedInterval :=
  ⟨l, r, hlr, if l = cell.lo then cell.ownsLo else true,
    if r = cell.hi then cell.ownsHi else true⟩

theorem inheritedReserveInterval_on (cell : OwnedInterval) (l r : Level)
    (hl : cell.lo ≤ l) (hr : r ≤ cell.hi) (hlr : l ≤ r) :
    InheritedCore cell (inheritedReserveInterval cell l r hl hr hlr) :=
  ⟨hl, hr, rfl, rfl⟩

theorem reserve_owned_bounds {I : OwnedInterval} {q : Level}
    (hq : q ∈ ownedLevels I) : I.lo ≤ q ∧ q ≤ I.hi := by
  rcases hq with ⟨h₁, h₂⟩
  exact ⟨h₁.elim le_of_lt (fun h => h.2.le), h₂.elim le_of_lt (fun h => h.2.le)⟩

theorem inheritedCore_levels {cell core : OwnedInterval} (h : InheritedCore cell core) :
    ownedLevels core = ownedLevels cell ∩ Icc core.lo core.hi := by
  rcases h with ⟨hl, hr, hlo, hhi⟩
  ext q
  change
    ((core.lo < q ∨ core.ownsLo = true ∧ core.lo = q) ∧
      (q < core.hi ∨ core.ownsHi = true ∧ q = core.hi)) ↔
    ((cell.lo < q ∨ cell.ownsLo = true ∧ cell.lo = q) ∧
      (q < cell.hi ∨ cell.ownsHi = true ∧ q = cell.hi)) ∧
    (core.lo ≤ q ∧ q ≤ core.hi)
  rw [hlo, hhi]
  by_cases h₁ : core.lo = cell.lo <;> by_cases h₂ : core.hi = cell.hi <;>
    simp only [h₁, h₂, ite_true, ite_false, true_and] <;> grind

theorem strictEnds_partition {cell core left right : OwnedInterval}
    (h : StrictEnds cell core [left, right]) :
    ownedLevels left = ownedLevels cell ∩ Iio core.lo ∧
    ownedLevels right = ownedLevels cell ∩ Ioi core.hi ∧
    ownedLevels core = ownedLevels cell ∩ Icc core.lo core.hi := by
  obtain ⟨l, r, hends, hcore, hl₁, hl₂, hl₃, hl₄, hr₁, hr₂, hr₃, hr₄⟩ := h
  obtain ⟨rfl, rfl⟩ : left = l ∧ right = r := by simpa using hends
  refine ⟨?_, ?_, inheritedCore_levels hcore⟩
  · ext q
    simp only [ownedLevels, mem_ofPred_eq, hl₁, hl₂, hl₃, hl₄, Bool.false_eq_true,
      false_and, or_false, mem_inter_iff, mem_Iio]
    have hle : core.lo ≤ cell.hi := core.ordered.trans hcore.2.1
    grind
  · ext q
    simp only [ownedLevels, mem_ofPred_eq, hr₁, hr₂, hr₃, hr₄, Bool.false_eq_true,
      false_and, or_false, mem_inter_iff, mem_Ioi]
    have hle : cell.lo ≤ core.hi := hcore.1.trans core.ordered
    grind

theorem reserve_ownedLevels_measurable (I : OwnedInterval) : MeasurableSet (ownedLevels I) := by
  unfold ownedLevels
  have hl : MeasurableSet {q | I.ownsLo = true ∧ I.lo = q} := by
    by_cases h : I.ownsLo = true
    · simp [h, eq_comm]
    · simp [h]
  have hr : MeasurableSet {q | I.ownsHi = true ∧ q = I.hi} := by
    by_cases h : I.ownsHi = true
    · simp [h]
    · simp [h]
  exact (measurableSet_Ioi.union hl).inter (measurableSet_Iio.union hr)

structure WindowCoreData (η : Measure Level) (cell : OwnedInterval) (k : ℝ) where
  kept : OwnedInterval
  flanks : ProbabilityMeasure Level × ProbabilityMeasure Level
  deferredEnds : List OwnedInterval
  on : WindowCoreOn η cell kept k flanks.1 flanks.2 deferredEnds

def endWindowCore
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (base : Measure Level) [IsFiniteMeasure base] (cell : OwnedInterval) (k : ℝ)
    (atomless : ∀ q : Level, base {q} = 0) (hk : 0 < k)
    (heavy : 2*k < (base.restrict (ownedLevels cell)).real univ) :
    WindowCoreData (base.restrict (ownedLevels cell)) cell k := by
  let η := base.restrict (ownedLevels cell)
  let b := η.real univ
  have hb : 2*k < b := heavy
  have hfinite : η univ < ⊤ := measure_lt_top η univ
  have hAtom (q : Level) : η {q} = 0 :=
    le_antisymm ((Measure.restrict_le_self : η ≤ base) {q} |>.trans_eq (atomless q)) bot_le
  have tex := cut η k hfinite hAtom hk heavy
  let l : Level := Classical.choose tex
  let r : Level := Classical.choose (Classical.choose_spec tex)
  obtain ⟨hl, hr, hlSup, hrInf, hlr, hleft, hright, hmass⟩ :=
    Classical.choose_spec (Classical.choose_spec tex)
  have hL := windows η hfinite 0 k le_rfl hk.le (by linarith)
  have hR := windows η hfinite (b-k) b (by linarith) (by linarith) le_rfl
  let πl : ProbabilityMeasure Level := ⟨windowLaw η 0 k, (hL.2.2 hk) |>.1⟩
  let πr : ProbabilityMeasure Level := ⟨windowLaw η (b-k) b, (hR.2.2 (by linarith)) |>.1⟩
  have hsupp : η.support ⊆ Icc cell.lo cell.hi :=
    (Measure.support_restrict_subset.trans inter_subset_left).trans
      (closure_minimal (fun _ hx => reserve_owned_bounds hx) isClosed_Icc)
  have hLsupp : (πl : Measure Level).support ⊆ Icc cell.lo cell.hi :=
    (hL.2.2 hk).2.2.trans hsupp
  have hRsupp : (πr : Measure Level).support ⊆ Icc cell.lo cell.hi :=
    (hR.2.2 (by linarith)).2.2.trans hsupp
  have hlow : cell.lo ≤ l := (hLsupp hl.1).1
  have hhigh : r ≤ cell.hi := (hRsupp hr.1).2
  let c := inheritedReserveInterval cell l r hlow hhigh hlr.le
  let left : OwnedInterval := ⟨cell.lo, l, hlow, cell.ownsLo, false⟩
  let right : OwnedInterval := ⟨r, cell.hi, hhigh, false, cell.ownsHi⟩
  have hinc : InheritedCore cell c := inheritedReserveInterval_on cell l r hlow hhigh hlr.le
  have hends : StrictEnds cell c [left, right] :=
    ⟨left, right, rfl, hinc, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hleftSet, hrightSet, hcoreSet⟩ := strictEnds_partition hends
  have hres (s : Set Level) (hs : MeasurableSet s) : η.real (ownedLevels cell ∩ s) = η.real s := by
    rw [show η = base.restrict (ownedLevels cell) by rfl,
      measureReal_restrict_apply ((reserve_ownedLevels_measurable cell).inter hs),
      measureReal_restrict_apply hs]
    congr 1
    ext q
    simp [and_left_comm, and_comm]
  change η.restrict (Iio l) = SKPortable.rankSlice η 0 k at hleft
  change η.restrict (Ioi r) = SKPortable.rankSlice η (b-k) b at hright
  change (l : ℝ) = essSup (fun z : Level => (z : ℝ)) (SKPortable.windowLaw η 0 k) at hlSup
  change (r : ℝ) = essInf (fun z : Level => (z : ℝ)) (SKPortable.windowLaw η (b-k) b) at hrInf
  have hleftMass : η.real (ownedLevels left) = k := by
    rw [hleftSet, hres _ measurableSet_Iio, ← measureReal_restrict_apply_univ]
    change (η.restrict (Iio l)).real univ = k
    rw [hleft]
    change (SKPortable.rankSlice η 0 k).real univ = k
    rw [Measure.real, hL.1, sub_zero, ENNReal.toReal_ofReal hk.le]
  have hrightMass : η.real (ownedLevels right) = k := by
    rw [hrightSet, hres _ measurableSet_Ioi, ← measureReal_restrict_apply_univ]
    change (η.restrict (Ioi r)).real univ = k
    rw [hright]
    change (SKPortable.rankSlice η (b-k) b).real univ = k
    rw [Measure.real, hR.1, show b - (b - k) = k by ring, ENNReal.toReal_ofReal hk.le]
  refine ⟨c, (πl, πr), [left, right], hk, heavy, hlr, rfl, hlSup, hrInf, ?_, ?_,
    union_subset hLsupp hRsupp, ?_, hends, ?_, ?_⟩
  · exact ⟨Set.nonempty_iff_ne_empty.mp ⟨l, hl.1⟩, subset_closure hl.1, hl.2⟩
  · exact ⟨Set.nonempty_iff_ne_empty.mp ⟨r, hr.1⟩, subset_closure hr.1, hr.2⟩
  · rw [hcoreSet]
    exact congrArg (fun s : Set Level => ownedLevels cell ∩ s) (by
      ext q
      change (l ≤ q ∧ q ≤ r) ↔
        (essSup (fun z : Level => (z : ℝ)) (πl : Measure Level) ≤ (q : ℝ) ∧
          (q : ℝ) ≤ essInf (fun z : Level => (z : ℝ)) (πr : Measure Level))
      change _ ↔ essSup (fun z : Level => (z : ℝ)) (SKPortable.windowLaw η 0 k) ≤ (q : ℝ) ∧
        (q : ℝ) ≤ essInf (fun z : Level => (z : ℝ)) (SKPortable.windowLaw η (b-k) b)
      constructor
      · rintro ⟨hlq, hqr⟩
        exact ⟨hlSup.symm.le.trans hlq, (show (q : ℝ) ≤ (r : ℝ) from hqr).trans hrInf.le⟩
      · rintro ⟨hlq, hqr⟩
        exact ⟨hlSup.le.trans hlq, hqr.trans hrInf.symm.le⟩)
  · rw [hcoreSet, hres _ measurableSet_Icc]
    exact hmass.ge
  · change η.real (ownedLevels left) + (η.real (ownedLevels right) + 0) ≤ 2*k
    rw [hleftMass, hrightMass]
    linarith

theorem reserveParts_restrict_sum (μ : Measure Level) (parts : List OwnedInterval)
    (hp : parts.Pairwise (fun p q => Disjoint (ownedLevels p) (ownedLevels q))) :
    μ.restrict (listedParts (parts.map ownedLevels)) =
      (parts.map fun p => μ.restrict (ownedLevels p)).sum := by
  let s := fun j : Fin parts.length => ownedLevels (parts[j.val]'j.isLt)
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact List.pairwise_iff_getElem.mp hp i.val j.val i.isLt j.isLt h
    · exact (List.pairwise_iff_getElem.mp hp j.val i.val j.isLt i.isLt h).symm
  have hm (j : Fin parts.length) : MeasurableSet (s j) := reserve_ownedLevels_measurable _
  have hs : listedParts (parts.map ownedLevels) = ⋃ j, s j := by
    ext q
    simp only [listedParts, mem_iUnion]
    constructor
    · rintro ⟨_, hp, hq⟩
      obtain ⟨I,hI,rfl⟩ := List.mem_map.mp hp
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hI
      exact ⟨⟨j,hj⟩, hq⟩
    · rintro ⟨j,hq⟩
      exact ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩, hq⟩
  rw [hs, Measure.restrict_iUnion hd hm, Measure.sum_fintype, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp [s]

theorem mem_listedOwnedLevels (parts : List OwnedInterval) (q : Level) :
    q ∈ listedParts (parts.map ownedLevels) ↔ ∃ I ∈ parts, q ∈ ownedLevels I := by
  simp only [listedParts, mem_iUnion]
  constructor
  · rintro ⟨_, hp, hq⟩
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hp
    exact ⟨I,hI,hq⟩
  · rintro ⟨I,hI,hq⟩
    exact ⟨_, List.mem_map.mpr ⟨I,hI,rfl⟩, hq⟩

theorem listedOwnedLevels_borel (parts : List OwnedInterval) :
    MeasurableSet (listedParts (parts.map ownedLevels)) := by
  apply MeasurableSet.biUnion (List.finite_toSet _).countable
  intro p hp
  obtain ⟨I, _, rfl⟩ := List.mem_map.mp hp
  exact reserve_ownedLevels_measurable I

end SKUpper
