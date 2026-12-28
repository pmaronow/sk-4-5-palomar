module
public import SKUpper.Geometry.Reserves

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators

namespace SKUpper

def reserveCellAt (G : ReserveGrid) (j : Fin G.cells.length) : OwnedInterval :=
  G.cells[j.val]'j.isLt

def reserveDeferredAt (G : ReserveGrid) (j : Fin G.cells.length) : List OwnedInterval :=
  match G.heavy j with
  | none => [reserveCellAt G j]
  | some R => R.deferredEnds

def reserveKeptAt (G : ReserveGrid) (j : Fin G.cells.length) : Set Level :=
  ((G.heavy j).map (fun R => ownedLevels R.kept)).getD ∅

theorem reserveDeferredAt_partition (G : ReserveGrid) (j : Fin G.cells.length)
    (hEnds : ∀ R, G.heavy j = some R → StrictEnds (reserveCellAt G j) R.kept R.deferredEnds) :
    reserveKeptAt G j ⊆ ownedLevels (reserveCellAt G j) ∧
    (∀ p ∈ reserveDeferredAt G j, ownedLevels p ⊆ ownedLevels (reserveCellAt G j) ∧
      Disjoint (reserveKeptAt G j) (ownedLevels p)) ∧
    (reserveDeferredAt G j).Pairwise (fun p q => Disjoint (ownedLevels p) (ownedLevels q)) ∧
    listedParts ((reserveDeferredAt G j).map ownedLevels) =
      ownedLevels (reserveCellAt G j) \ reserveKeptAt G j := by
  cases h : G.heavy j with
  | none =>
    simp [listedParts, reserveKeptAt, reserveDeferredAt, h]
  | some R =>
    obtain ⟨l, r, hlist, hin, hl₁, hl₂, hl₃, hl₄, hr₁, hr₂, hr₃, hr₄⟩ := hEnds R h
    have hStrict : StrictEnds (reserveCellAt G j) R.kept [l,r] :=
      ⟨l,r,rfl,hin,hl₁,hl₂,hl₃,hl₄,hr₁,hr₂,hr₃,hr₄⟩
    obtain ⟨hL,hR,hK⟩ := strictEnds_partition hStrict
    simp only [reserveKeptAt, reserveDeferredAt, h, Option.map_some, Option.getD_some, hlist]
    refine ⟨(hK ▸ inter_subset_left), ?_, ?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · rw [hL, hK]
        refine ⟨inter_subset_left, disjoint_left.mpr ?_⟩
        exact fun _ hx hy => hy.2.not_ge hx.2.1
      · rw [hR, hK]
        refine ⟨inter_subset_left, disjoint_left.mpr ?_⟩
        exact fun _ hx hy => hy.2.not_ge hx.2.2
    · have hd : Disjoint (ownedLevels l) (ownedLevels r) := by
        rw [hL, hR]
        exact disjoint_left.mpr (fun _ hx hy => hx.2.not_ge (R.kept.ordered.trans hy.2.le))
      simpa using hd
    · ext q
      simp only [listedParts, List.map_cons, List.map_nil, mem_iUnion, List.mem_cons, List.not_mem_nil,
        or_false, Set.mem_sdiff, hL, hR, hK, mem_inter_iff, mem_Icc]
      grind

theorem reserveKept_union (G : ReserveGrid) :
    reserveGridKept G = ⋃ j, reserveKeptAt G j := by
  ext q
  simp only [reserveGridKept, listedParts, reserveCores, mem_iUnion]
  constructor
  · rintro ⟨p, ⟨hp, hq⟩⟩
    obtain ⟨I, hI, rfl⟩ := List.mem_map.mp hp
    obtain ⟨R, hR, hI⟩ := List.mem_filterMap.mp hI
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hR
    cases h : G.heavy j with
    | none => simp [h] at hI
    | some R =>
      have hIk : R.kept = I := by simpa [h] using hI
      exact ⟨j, by simpa [reserveKeptAt, h, hIk] using hq⟩
  · rintro ⟨j, hq⟩
    cases h : G.heavy j with
    | none => simp [reserveKeptAt, h] at hq
    | some R =>
      have hp : R.kept ∈ reserveCores G := by
        exact List.mem_filterMap.mpr ⟨some R, List.mem_ofFn.mpr ⟨j,h⟩, rfl⟩
      exact ⟨_, List.mem_map.mpr ⟨R.kept, hp, rfl⟩, by simpa [reserveKeptAt, h] using hq⟩

theorem reservePayments_mem (G : ReserveGrid) (p : OwnedInterval) :
    p ∈ reservePayments G ↔ ∃ j, p ∈ reserveDeferredAt G j := by
  change p ∈ (List.ofFn (reserveDeferredAt G)).flatMap id ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨l, hl, hp⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
    exact ⟨j, hp⟩
  · rintro ⟨j, hj⟩
    exact ⟨_, List.mem_ofFn.mpr ⟨j,rfl⟩, hj⟩

theorem reserveLedger_sets (G : ReserveGrid)
    (hParts : OrderedParts (G.cells.map ownedLevels))
    (hEnds : ∀ j R, G.heavy j = some R → StrictEnds (reserveCellAt G j) R.kept R.deferredEnds) :
    (∀ p ∈ reservePayments G, Disjoint (reserveGridKept G) (ownedLevels p)) ∧
    (reservePayments G).Pairwise (fun p q => Disjoint (ownedLevels p) (ownedLevels q)) ∧
    listedParts ((reservePayments G).map ownedLevels) =
      listedParts (G.cells.map ownedLevels) \ reserveGridKept G := by
  have hCell (i j : Fin G.cells.length) (hne : i ≠ j) :
      Disjoint (ownedLevels (reserveCellAt G i)) (ownedLevels (reserveCellAt G j)) := by
    let i' : Fin (G.cells.map ownedLevels).length := ⟨i.val, by simp⟩
    let j' : Fin (G.cells.map ownedLevels).length := ⟨j.val, by simp⟩
    have h := hParts.2.1 i' j' (fun he => hne (Fin.ext (congrArg (fun k => k.val) he)))
    simpa only [List.getElem_map, reserveCellAt, i', j'] using h
  have hLocal := fun j => reserveDeferredAt_partition G j (hEnds j)
  have hGlobal (j : Fin G.cells.length) (p : OwnedInterval) (hp : p ∈ reserveDeferredAt G j) :
      Disjoint (reserveGridKept G) (ownedLevels p) := by
    rw [reserveKept_union, disjoint_iUnion_left]
    intro i
    by_cases he : i = j
    · subst i
      exact ((hLocal j).2.1 p hp).2
    · exact (hCell i j he).mono (hLocal i).1 ((hLocal j).2.1 p hp).1
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, hj⟩ := (reservePayments_mem G p).mp hp
    exact hGlobal j p hj
  · change ((List.ofFn (reserveDeferredAt G)).flatMap id).Pairwise _
    rw [List.flatMap, List.map_id, List.pairwise_flatten, List.pairwise_ofFn]
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
      exact (hLocal j).2.2.1
    · intro i j hij p hp q hq
      exact (hCell i j hij.ne).mono ((hLocal i).2.1 p hp).1 ((hLocal j).2.1 q hq).1
  · ext q
    simp only [listedParts, mem_iUnion, Set.mem_sdiff]
    constructor
    · rintro ⟨t, ht, hq⟩
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      obtain ⟨j,hj⟩ := (reservePayments_mem G p).mp hp
      have hjCell : reserveCellAt G j ∈ G.cells := List.getElem_mem j.isLt
      exact ⟨⟨_, List.mem_map.mpr ⟨_, hjCell, rfl⟩, ((hLocal j).2.1 p hj).1 hq⟩,
        fun hk => Disjoint.notMem_of_mem_right (hGlobal j p hj) hq hk⟩
    · rintro ⟨⟨t, ht, hq⟩, hNot⟩
      obtain ⟨I,hI,rfl⟩ := List.mem_map.mp ht
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hI
      let k : Fin G.cells.length := ⟨j,hj⟩
      have hK : q ∉ reserveKeptAt G k := by
        intro h
        apply hNot
        rw [reserveKept_union]
        exact mem_iUnion.mpr ⟨k,h⟩
      have hm : q ∈ listedParts ((reserveDeferredAt G k).map ownedLevels) := by
        rw [(hLocal k).2.2.2]
        exact ⟨hq,hK⟩
      simp only [listedParts, mem_iUnion] at hm
      obtain ⟨s,hs,hqs⟩ := hm
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
      exact ⟨_, List.mem_map.mpr ⟨p,(reservePayments_mem G p).mpr ⟨k,hp⟩,rfl⟩,hqs⟩

theorem reserveLedger_paid (G : ReserveGrid) (μ : Measure Level)
    (hParts : OrderedParts (G.cells.map ownedLevels))
    (hCover : ∀ᵐ q ∂μ, q ∈ listedParts (G.cells.map ownedLevels))
    (hEnds : ∀ j R, G.heavy j = some R → StrictEnds (reserveCellAt G j) R.kept R.deferredEnds)
    (hPieces : G.deferredPieces = reservePayments G)
    (hDeferred : G.deferred = μ.restrict (reserveGridKept G)ᶜ) :
    PaidOn μ (reserveGridKept G) G.deferredPieces G.deferred := by
  obtain ⟨hDisjoint,hPairwise,hUnion⟩ := reserveLedger_sets G hParts hEnds
  have hEq : μ.restrict (listedParts (G.deferredPieces.map ownedLevels)) = G.deferred := by
    rw [hPieces, hUnion, hDeferred]
    apply Measure.restrict_congr_set
    filter_upwards [hCover] with q hq
    change (q ∈ listedParts (G.cells.map ownedLevels) ∧ q ∉ reserveGridKept G) =
      (q ∉ reserveGridKept G)
    simp [hq]
  refine ⟨?_, ?_, hDeferred, ?_, ?_⟩
  · rw [hPieces]
    exact fun p hp => ⟨reserve_ownedLevels_measurable p, hDisjoint p hp⟩
  · have h := hPieces.symm ▸ hPairwise
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.pairwise_iff_getElem.mp h i.val j.val i.isLt j.isLt hlt
    · exact (List.pairwise_iff_getElem.mp h j.val i.val j.isLt i.isLt hgt).symm
  · rw [← hEq]
    exact reserveParts_restrict_sum μ _ (hPieces.symm ▸ hPairwise)
  · rw [hDeferred]
    exact Measure.restrict_compl_add_restrict (reserveGridKept_borel G)

theorem middleReserveGrid_paid
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (slices : SKPortable.IntervalRestrictionSliceStatement)
    (D : Trial) (K : Constants D.β) (i : ℕ) (C : CutData)
    (hφ : Measurable (varianceMap D)) (hφmono : Monotone (varianceMap D))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0)
    (hU : 0 < min (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hk : 0 < reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hCut : CutInput D (middleNear D i K.far) C) :
    let G := middleReserveGrid cut windows ranks D K i hφ hφmono atomless hU hk
    PaidOn C.ambient (reserveGridKept G) G.deferredPieces G.deferred := by
  let G := middleReserveGrid cut windows ranks D K i hφ hφmono atomless hU hk
  have hMesh := middleReserveGrid_mesh cut windows ranks D K i C hφ hφmono atomless hU hk hCut
  have hCover : ∀ᵐ q ∂C.ambient, q ∈ listedParts (G.cells.map ownedLevels) := by
    rw [hMesh.2.2.2.1, hCut.2.2.2.1]
    exact physicalOccupiedHull_ae C.ambient
  refine reserveLedger_paid G C.ambient hMesh.2.2.1 hCover ?_ rfl ?_
  · intro j R hj
    let k := reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ)
    let γ := (middleReserveBase D i K.far).restrict (ownedLevels (reserveCellAt G j))
    have H := middleReserveGridOnCells_heavy cut windows ranks slices D i K.far k G.cells
      (middleNear_reserve_borel D i K.far hφ) (middleNear_reserve_ordConnected D i K.far hφmono)
      atomless hk j
    change (if 2*k < γ.real univ then
      ∃ R₀, G.heavy j = some R₀ ∧ MiddleWindowOn D (middleNear D i K.far) γ
        (bandValue D.s i) k (reserveCellAt G j) R₀ ∧
        ownedLevels R₀.kept = reserveKept (middleReserveBase D i K.far) (reserveCellAt G j) k
      else G.heavy j = none) at H
    split_ifs at H with hh
    · obtain ⟨R₀, hr, hw, _⟩ := H
      have he : R₀ = R := Option.some.inj (hr.symm.trans hj)
      subst R₀
      exact hw.1.2.2.2.2.2.2.2.2.2.2.1
    · rw [H] at hj
      contradiction
  · have hbase : C.ambient = middleReserveBase D i K.far := hCut.2.1
    rw [hbase]
    rfl

theorem middleReserve_cone_arithmetic (v H : ℝ) :
    16*(32*H)+4*min v H ≤ 516*H := by
  linarith [min_le_right v H]

theorem constructedMiddleReserveInput_zeroPrices (D : Trial) (C : CutData) (G : ReserveGrid)
    (O : Option Overlay) (gapDepth : ℕ) (precision : ℝ)
    (h : (constructedMiddleReserveInput C G O gapDepth).measure = 0) :
    let X := extractIndexed D (constructedMiddleReserveInput C G O gapDepth) precision
    recoveryTerm D X = 0 ∧ ∀ b : ℝ, orderedOverflow D (orderedTest X) b = 0 := by
  have hzero := (constructedMiddleReserveInput_emptyTest D C G O gapDepth precision h).2.2.2.1
  dsimp only
  simp [recoveryTerm, commonDifference, orderedOverflow, hzero]

theorem reserveVariancePaidOn_of_integrable
    (D : Trial) (base charged : Measure Level) (kept : Set Level)
    (parts : List OwnedInterval) (hPaid : PaidOn base kept parts charged)
    (hI : Integrable (varianceIntegrand D) base) :
    VariancePaidOn D base charged parts (integratedVariance D charged) := by
  have hRestrict (p : OwnedInterval) : Integrable (varianceIntegrand D) (base.restrict (ownedLevels p)) :=
    hI.mono_measure Measure.restrict_le_self
  refine ⟨hI, fun p _ => hRestrict p, ?_, le_rfl⟩
  rw [hPaid.2.2.2.1]
  clear hPaid
  induction parts with
  | nil => simp [integratedVariance]
  | cons p ps ih =>
    have hb₁ (ws : List OwnedInterval) :
        Integrable (varianceIntegrand D) (ws.map (fun p => base.restrict (ownedLevels p))).sum := by
      induction ws with
      | nil => simp
      | cons b t ht =>
        exact (hRestrict b).add_measure ht
    change integratedVariance D
      (base.restrict (ownedLevels p) + (ps.map (fun p => base.restrict (ownedLevels p))).sum) =
      integratedVariance D (base.restrict (ownedLevels p)) +
        (ps.map (fun p => integratedVariance D (base.restrict (ownedLevels p)))).sum
    unfold integratedVariance at *
    exact (integral_add_measure (hRestrict p) (hb₁ ps)).trans (congrArg (_ + ·) ih)

theorem middleReserveGrid_certificate
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (slices : SKPortable.IntervalRestrictionSliceStatement)
    (D : Trial) (K : Constants D.β) (i : ℕ) (C : CutData)
    (hφ : Measurable (varianceMap D)) (hφmono : Monotone (varianceMap D))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0)
    (hU : 0 < min (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hk : 0 < reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hCut : CutInput D (middleNear D i K.far) C) (hDom : C.domain = cdfBand D i)
    (hI : Integrable (varianceIntegrand D) C.ambient) (O : Option Overlay) (gapDepth : ℕ) :
    let G := middleReserveGrid cut windows ranks D K i hφ hφmono atomless hU hk
    let E := constructedMiddleReserveInput C G O gapDepth
    MiddleReserveCertificate D K i C G E (integratedVariance D G.deferred) := by
  let k := reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ)
  let G := middleReserveGrid cut windows ranks D K i hφ hφmono atomless hU hk
  let E := constructedMiddleReserveInput C G O gapDepth
  have hmesh := middleReserveGrid_mesh cut windows ranks D K i C hφ hφmono atomless hU hk hCut
  have hpaid := middleReserveGrid_paid cut windows ranks slices D K i C hφ hφmono atomless hU hk hCut
  refine ⟨hCut, hDom, rfl, hk, hmesh, rfl, rfl, rfl, ?_, fun q _ => atomless q, rfl, hpaid, ?_⟩
  · intro j
    let c := reserveCellAt G j
    let μ := middleReserveBase D i K.far
    have hbase : C.ambient = μ := hCut.2.1
    change (if 2*k < (C.ambient.restrict (ownedLevels c)).real univ then
      ∃ R, G.heavy j = some R ∧ MiddleWindowOn D (middleNear D i K.far)
        (C.ambient.restrict (ownedLevels c)) (bandValue D.s i) k c R ∧
        ownedLevels R.kept = reserveKept C.ambient c k
      else G.heavy j = none)
    rw [hbase]
    exact middleReserveGridOnCells_heavy cut windows ranks slices D i K.far k G.cells
      (middleNear_reserve_borel D i K.far hφ) (middleNear_reserve_ordConnected D i K.far hφmono)
      atomless hk j
  · exact reserveVariancePaidOn_of_integrable D C.ambient G.deferred (reserveGridKept G) _ hpaid hI

theorem reservePayments_sum (G : ReserveGrid) (f : OwnedInterval → ℝ) :
    ((reservePayments G).map f).sum = ∑ j : Fin G.cells.length, ((reserveDeferredAt G j).map f).sum := by
  change (((List.ofFn (reserveDeferredAt G)).flatMap id).map f).sum = _
  rw [List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
  rfl

theorem reserveDeferredAt_length (G : ReserveGrid) (j : Fin G.cells.length)
    (hEnds : ∀ R, G.heavy j = some R → StrictEnds (reserveCellAt G j) R.kept R.deferredEnds) :
    ((reserveDeferredAt G j).map ownedLength).sum ≤ ownedLength (reserveCellAt G j) := by
  cases h : G.heavy j with
  | none => simp [reserveDeferredAt, h]
  | some R =>
    obtain ⟨l, r, he, _, hl, hl', _, _, hr, hr', _, _⟩ := hEnds R h
    simp only [reserveDeferredAt, h, he, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, ownedLength, hl, hl', hr, hr']
    have h : (R.kept.lo : ℝ) ≤ (R.kept.hi : ℝ) := R.kept.ordered
    linarith

theorem reserveMeshCell_length (C : CutData) (U : ℝ) (G : ReserveGrid)
    (hMesh : MiddleMesh C U G) (j : Fin G.cells.length) :
    ownedLength (reserveCellAt G j) ≤ U := by
  have hμ : C.ambient ≠ 0 := fun h => by
    have hz := hMesh.2.1.mp h
    have hj := j.isLt
    simp [hz] at hj
  obtain ⟨a,b,_,_,_,h⟩ := hMesh.2.2.2.2 hμ
  obtain ⟨hlo,hhi,_,_,_⟩ := h j
  change (G.cells[j.val]'j.isLt : OwnedInterval).hi.val - (G.cells[j.val]'j.isLt : OwnedInterval).lo.val ≤ U
  rw [hhi, hlo]
  apply sub_le_iff_le_add.mpr
  apply (min_le_right _ _).trans
  push_cast
  ring_nf
  rfl

theorem reserveLedger_length (G : ReserveGrid) (C : CutData) (U : ℝ)
    (hMesh : MiddleMesh C U G)
    (hEnds : ∀ j R, G.heavy j = some R → StrictEnds (reserveCellAt G j) R.kept R.deferredEnds)
    (hPieces : G.deferredPieces = reservePayments G) :
    (G.deferredPieces.map ownedLength).sum ≤ (G.cells.length : ℝ)*U := by
  rw [hPieces, reservePayments_sum]
  calc
    _ ≤ ∑ _ : Fin G.cells.length, U := Finset.sum_le_sum fun j _ =>
      (reserveDeferredAt_length G j (hEnds j)).trans (reserveMeshCell_length C U G hMesh j)
    _ = _ := by simp

theorem reserveDeferredAt_mass (G : ReserveGrid) (μ : Measure Level)
    (k : ℝ) (j : Fin G.cells.length)
    (hLight : G.heavy j = none → (μ.restrict (ownedLevels (reserveCellAt G j))).real univ ≤ 2*k)
    (hHeavy : ∀ R, G.heavy j = some R →
      WindowCoreOn (μ.restrict (ownedLevels (reserveCellAt G j)))
        (reserveCellAt G j) R.kept k R.flanks.1 R.flanks.2 R.deferredEnds) :
    ((reserveDeferredAt G j).map (fun p => μ.real (ownedLevels p))).sum ≤ 2*k := by
  cases h : G.heavy j with
  | none =>
    simpa [reserveDeferredAt, h, measureReal_restrict_apply_univ] using hLight h
  | some R =>
    have hw := hHeavy R h
    have hEnds := hw.2.2.2.2.2.2.2.2.2.2.1
    have hsum := hw.2.2.2.2.2.2.2.2.2.2.2.2
    have hsubset := (reserveDeferredAt_partition G j (fun R₀ h₀ => by
      have hEq : R₀ = R := Option.some.inj (h₀.symm.trans h)
      simpa [hEq] using hEnds)).2.1
    have hmap :
        R.deferredEnds.map (fun p => (μ.restrict (ownedLevels (reserveCellAt G j))).real (ownedLevels p)) =
        R.deferredEnds.map (fun p => μ.real (ownedLevels p)) := by
      apply List.map_congr_left
      intro p hp
      have hs := (hsubset p (by simpa [reserveDeferredAt, h] using hp)).1
      rw [measureReal_restrict_apply (reserve_ownedLevels_measurable p), inter_eq_left.mpr hs]
    rw [hmap] at hsum
    simpa [reserveDeferredAt, h] using hsum

theorem reserveParts_mass_sum (μ : Measure Level) [IsFiniteMeasure μ] (parts : List OwnedInterval) :
    ((parts.map fun p => μ.restrict (ownedLevels p)).sum).real univ =
      (parts.map fun p => μ.real (ownedLevels p)).sum := by
  have hfin (rows : List OwnedInterval) :
      IsFiniteMeasure ((rows.map fun p => μ.restrict (ownedLevels p)).sum) := by
    induction rows with
    | nil =>
      change IsFiniteMeasure (0 : Measure Level)
      infer_instance
    | cons p ps ih =>
      have := ih
      exact inferInstanceAs (IsFiniteMeasure
        (μ.restrict (ownedLevels p) + (ps.map fun p => μ.restrict (ownedLevels p)).sum))
  induction parts with
  | nil => simp
  | cons p ps ih =>
    have := hfin ps
    simp only [List.map_cons, List.sum_cons]
    rw [measureReal_add_apply, measureReal_restrict_apply_univ, ih]

theorem reserveLedger_mass (G : ReserveGrid) (μ : Measure Level) [IsFiniteMeasure μ] (k : ℝ)
    (hPaid : PaidOn μ (reserveGridKept G) G.deferredPieces G.deferred)
    (hPieces : G.deferredPieces = reservePayments G)
    (hLight : ∀ j, G.heavy j = none →
      (μ.restrict (ownedLevels (reserveCellAt G j))).real univ ≤ 2*k)
    (hHeavy : ∀ j R, G.heavy j = some R →
      WindowCoreOn (μ.restrict (ownedLevels (reserveCellAt G j)))
        (reserveCellAt G j) R.kept k R.flanks.1 R.flanks.2 R.deferredEnds) :
    G.deferred.real univ ≤ (G.cells.length : ℝ)*(2*k) := by
  rw [hPaid.2.2.2.1, reserveParts_mass_sum, hPieces, reservePayments_sum]
  calc
    _ ≤ ∑ _ : Fin G.cells.length, 2*k := Finset.sum_le_sum fun j _ =>
      reserveDeferredAt_mass G μ k j (hLight j) (hHeavy j)
    _ = _ := by simp

theorem middleReserveGrid_size
    (cut : SKPortable.EndWindowCutterStatement) (windows : SKPortable.RankWindowLawStatement)
    (ranks : SKPortable.IntervalRestrictionRanksStatement)
    (slices : SKPortable.IntervalRestrictionSliceStatement)
    (D : Trial) (K : Constants D.β) (i : ℕ) (C : CutData)
    (hφ : Measurable (varianceMap D)) (hφmono : Monotone (varianceMap D))
    (atomless : ∀ q : Level, (freeMeasure D) {q} = 0)
    (hU : 0 < min (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hk : 0 < reserveMass K.middleFraction (bandScale D.N D.ρ) (bandValue D.s i) (bottomWidth D.N D.ρ))
    (hCut : CutInput D (middleNear D i K.far) C) :
    let G := middleReserveGrid cut windows ranks D K i hφ hφmono atomless hU hk
    let v := bandValue D.s i
    let H := bottomWidth D.N D.ρ
    let n := reserveCount v H
    (G.cells.length : ℝ) ≤ (1+2*K.far)*n ∧
      G.deferred.real univ ≤ (1+2*K.far)*(2*K.middleFraction)*bandScale D.N D.ρ ∧
      (G.deferredPieces.map ownedLength).sum ≤ (1+2*K.far)*v := by
  let G := middleReserveGrid cut windows ranks D K i hφ hφmono atomless hU hk
  let v := bandValue D.s i
  let H := bottomWidth D.N D.ρ
  let n := reserveCount v H
  let U := min v H
  let k := reserveMass K.middleFraction (bandScale D.N D.ρ) v H
  have hn : 1 ≤ n := le_max_left _ _
  have hCount := middleReserveGrid_count cut windows ranks D K i hφ hφmono atomless hU hk
  have hMesh := middleReserveGrid_mesh cut windows ranks D K i C hφ hφmono atomless hU hk hCut
  have hPaid := middleReserveGrid_paid cut windows ranks slices D K i C hφ hφmono atomless hU hk hCut
  have hbase : C.ambient = middleReserveBase D i K.far := hCut.2.1
  have : IsFiniteMeasure C.ambient := by
    let := freeMeasure_finite_reserve D
    rw [hCut.2.1]
    infer_instance
  have hrow (j : Fin G.cells.length) :
      let cell := reserveCellAt G j
      let γ := C.ambient.restrict (ownedLevels cell)
      if 2*k < γ.real univ then
        ∃ R, G.heavy j = some R ∧ MiddleWindowOn D (middleNear D i K.far) γ v k cell R ∧
          ownedLevels R.kept = reserveKept C.ambient cell k
      else G.heavy j = none := by
    rw [hbase]
    exact middleReserveGridOnCells_heavy cut windows ranks slices D i K.far k G.cells
      (middleNear_reserve_borel D i K.far hφ) (middleNear_reserve_ordConnected D i K.far hφmono)
      atomless hk j
  have hHeavy (j : Fin G.cells.length) (R : ReserveCore) (h : G.heavy j = some R) :
      WindowCoreOn (C.ambient.restrict (ownedLevels (reserveCellAt G j)))
        (reserveCellAt G j) R.kept k R.flanks.1 R.flanks.2 R.deferredEnds := by
    have hR := hrow j
    dsimp only at hR
    split_ifs at hR with hh
    · obtain ⟨R', hs, hw, _⟩ := hR
      have he := Option.some.inj (hs.symm.trans h)
      simpa only [he] using hw.1
    · rw [hR] at h
      contradiction
  have hLight (j : Fin G.cells.length) (h : G.heavy j = none) :
      (C.ambient.restrict (ownedLevels (reserveCellAt G j))).real univ ≤ 2*k := by
    apply le_of_not_gt
    intro hh
    have hR := hrow j
    dsimp only at hR
    rw [ite_eq_left hh] at hR
    obtain ⟨R, hR, _⟩ := hR
    rw [h] at hR
    contradiction
  have hEnds (j : Fin G.cells.length) (R : ReserveCore) (h : G.heavy j = some R) :
      StrictEnds (reserveCellAt G j) R.kept R.deferredEnds :=
    (hHeavy j R h).2.2.2.2.2.2.2.2.2.2.1
  have hmass := reserveLedger_mass G C.ambient k hPaid rfl hLight hHeavy
  have hlength := reserveLedger_length G C U hMesh hEnds rfl
  have hn_mul : n*U = v := by
    have he : n = v/U := reserveCount_eq_div_min v H (lt_min_iff.mp hU).1 (lt_min_iff.mp hU).2
    rw [he, div_mul_cancel₀ _ hU.ne']
  have hn_mass : n*(2*k) = 2*K.middleFraction*bandScale D.N D.ρ := by
    change n*(2*(K.middleFraction*bandScale D.N D.ρ/n)) =
      2*K.middleFraction*bandScale D.N D.ρ
    field_simp [(by linarith : n ≠ 0)]
  refine ⟨hCount, hmass.trans ?_, hlength.trans ?_⟩
  · have h := mul_le_mul_of_nonneg_right hCount (show 0 ≤ 2*k by linarith)
    change (G.cells.length : ℝ)*(2*k) ≤ (1+2*K.far)*n*(2*k) at h
    rw [mul_assoc, hn_mass] at h
    nlinarith
  · have h := mul_le_mul_of_nonneg_right hCount hU.le
    change (G.cells.length : ℝ)*U ≤ (1+2*K.far)*n*U at h
    rwa [mul_assoc, hn_mul] at h

theorem reserveCores_count (G : ReserveGrid) :
    (reserveCores G).length ≤ G.cells.length := by
  simpa only [reserveCores, List.length_ofFn] using
    List.length_filterMap_le (f := fun row : Option ReserveCore => row.map ReserveCore.kept)
      (l := List.ofFn G.heavy)

theorem reservePayments_count (G : ReserveGrid)
    (hEnds : ∀ j R, G.heavy j = some R → StrictEnds (reserveCellAt G j) R.kept R.deferredEnds) :
    (reservePayments G).length ≤ 2*G.cells.length := by
  have hRow (j : Fin G.cells.length) : (reserveDeferredAt G j).length ≤ 2 := by
    cases h : G.heavy j with
    | none => simp [reserveDeferredAt, h]
    | some R =>
      obtain ⟨l,r,he,_⟩ := hEnds j R h
      simp [reserveDeferredAt, h, he]
  change ((List.ofFn (reserveDeferredAt G)).flatMap id).length ≤ _
  rw [List.flatMap, List.map_id, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin G.cells.length, 2 := Finset.sum_le_sum fun j _ => hRow j
    _ = _ := by simp [Nat.mul_comm]

theorem reserveCores_mem (G : ReserveGrid) (I : OwnedInterval) :
    I ∈ reserveCores G ↔ ∃ j R, G.heavy j = some R ∧ I = R.kept := by
  rw [← reserveCoreOrigins_kept, List.mem_map]
  constructor
  · rintro ⟨⟨j,R⟩, h, rfl⟩
    exact ⟨j,R,(mem_reserveCoreOrigins G j R).mp h,rfl⟩
  · rintro ⟨j,R,h,rfl⟩
    exact ⟨(j,R),(mem_reserveCoreOrigins G j R).mpr h,rfl⟩

theorem reserveCores_inside (G : ReserveGrid)
    (hEnds : ∀ j R, G.heavy j = some R → StrictEnds (reserveCellAt G j) R.kept R.deferredEnds) :
    reserveGridKept G ⊆ listedParts (G.cells.map ownedLevels) := by
  rw [reserveKept_union]
  apply iUnion_subset
  intro j q hq
  have hLocal := reserveDeferredAt_partition G j (hEnds j)
  exact mem_iUnion.mpr ⟨ownedLevels (reserveCellAt G j),
    mem_iUnion.mpr ⟨List.mem_map.mpr ⟨_, List.getElem_mem j.isLt, rfl⟩, hLocal.1 hq⟩⟩

theorem reserveCores_pairwise (G : ReserveGrid)
    (hParts : OrderedParts (G.cells.map ownedLevels))
    (hEnds : ∀ j R, G.heavy j = some R → StrictEnds (reserveCellAt G j) R.kept R.deferredEnds) :
    (reserveCores G).Pairwise (fun I J => Disjoint (ownedLevels I) (ownedLevels J)) := by
  rw [reserveCores, List.pairwise_filterMap, List.pairwise_ofFn]
  intro i j hij I hi J hj
  let i' : Fin (G.cells.map ownedLevels).length := ⟨i.val, by simp⟩
  let j' : Fin (G.cells.map ownedLevels).length := ⟨j.val, by simp⟩
  have h := hParts.2.1 i' j' (fun he => hij.ne (Fin.ext (congrArg (fun k => k.val) he)))
  have hd : Disjoint (ownedLevels (reserveCellAt G i)) (ownedLevels (reserveCellAt G j)) := by
    simpa only [List.getElem_map, reserveCellAt, i', j'] using h
  have sub (j : Fin G.cells.length) (I : OwnedInterval)
      (h : (G.heavy j).map ReserveCore.kept = some I) :
      ownedLevels I ⊆ ownedLevels (reserveCellAt G j) := by
    have hsub := (reserveDeferredAt_partition G j (hEnds j)).1
    cases he : G.heavy j with
    | none => simp [he] at h
    | some R =>
      have heq : R.kept = I := by simpa [he] using h
      simpa [reserveKeptAt, he, heq] using hsub
  exact hd.mono (sub i I hi) (sub j J hj)

end SKUpper
