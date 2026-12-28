module

public import SKUpper.Geometry.AxisMesh
public import SKUpper.Geometry.CutInputs

@[expose] public section
noncomputable section

open Set
open scoped Classical

namespace SKUpper.Geometry

private theorem ownedLevels_interval_bounds {I : OwnedInterval} {q : Level}
    (hq : q ∈ ownedLevels I) : q ∈ Icc I.lo I.hi :=
  ⟨hq.1.elim le_of_lt (fun h => h.2.le), hq.2.elim le_of_lt (fun h => h.2.le)⟩

theorem ownedLevels_isIntervalPart (I : OwnedInterval) : IsIntervalPart (ownedLevels I) := by
  intro x hx y hy z hz
  constructor
  · rcases hx.1 with h | ⟨hOwn, hEq⟩
    · exact Or.inl (h.trans_le hz.1)
    · have hlo : I.lo ≤ z := hEq.symm ▸ hz.1
      exact hlo.lt_or_eq.elim Or.inl (fun h => Or.inr ⟨hOwn,h⟩)
  · rcases hy.2 with h | ⟨hOwn, hEq⟩
    · exact Or.inl (hz.2.trans_lt h)
    · have hhi : z ≤ I.hi := hEq ▸ hz.2
      exact hhi.lt_or_eq.elim Or.inl (fun h => Or.inr ⟨hOwn,h⟩)

theorem ownedLevels_declaredEnds {I : OwnedInterval} {q : Level}
    (h : lowerEnd (ownedLevels I) q ∨ upperEnd (ownedLevels I) q) : q = I.lo ∨ q = I.hi := by
  have hclosure : closure (ownedLevels I) ⊆ Icc I.lo I.hi :=
    closure_minimal (fun _ hq => ownedLevels_interval_bounds hq) isClosed_Icc
  rcases h with h | h
  · left
    have hq := hclosure h.2.1
    apply le_antisymm _ hq.1
    by_contra! hlt
    obtain ⟨x, hl, hu⟩ := exists_between hlt
    have hx : x ∈ ownedLevels I := ⟨Or.inl hl, Or.inl (hu.trans_le hq.2)⟩
    exact hu.not_ge (h.2.2 x hx)
  · right
    have hq := hclosure h.2.1
    apply le_antisymm hq.2
    by_contra! hlt
    obtain ⟨x, hl, hu⟩ := exists_between hlt
    have hx : x ∈ ownedLevels I := ⟨Or.inl (hq.1.trans_lt hl), Or.inl hu⟩
    exact hl.not_ge (h.2.2 x hx)

private theorem occupiedPhysicalHull_geometry (C : CutData)
    (hHull : C.physicalHull = occupiedHull C.ambient (fun q => (q : ℝ))) :
    IsCompact (extractionPhysicalHull C) ∧ OrdConnected (extractionPhysicalHull C) := by
  change IsCompact ((fun q : Level => (q : ℝ)) ⁻¹' C.physicalHull) ∧
    OrdConnected ((fun q : Level => (q : ℝ)) ⁻¹' C.physicalHull)
  rw [hHull, occupiedHull]
  split_ifs
  · rw [preimage_empty]
    exact ⟨isCompact_empty, ⟨fun _ hx => hx.elim⟩⟩
  · exact ⟨(isClosed_Icc.preimage continuous_subtype_val).isCompact,
      ordConnected_Icc.preimage_mono (fun _ _ h => h)⟩

private theorem overlay_generators_on_canonical_cuts {D : Trial} {K : Constants D.β} {i : ℕ}
    {middle : Bool} {C : CutData} (hC : CutInputV2 D K i middle C)
    (physicalOrigin cdfOrigin : ℝ) (sources : List OwnedInterval)
    (hdom : IsIntervalPart (extractionOverlayDomain C sources)) :
    let O := buildExtractionOverlay D C physicalOrigin cdfOrigin sources hdom
    (∀ p ∈ O.generators, IsIntervalPart p) ∧ generatorPositions O.generators ⊆ O.counted := by
  let O := buildExtractionOverlay D C physicalOrigin cdfOrigin sources hdom
  let cells := O.physicalMesh ++ O.cdfMesh ++ O.coreSources
  have hg : O.generators = (C.nearGenerators ++ C.countedFarGenerators) ++ cells.map ownedLevels := rfl
  change (∀ p ∈ O.generators, IsIntervalPart p) ∧ generatorPositions O.generators ⊆ O.counted
  rw [hg]
  constructor
  · intro p hp
    rcases List.mem_append.1 hp with hcut | hmesh
    · exact hC.generators_interval p hcut
    · obtain ⟨I, _, rfl⟩ := List.mem_map.1 hmesh
      exact ownedLevels_isIntervalPart I
  · intro q hq
    obtain ⟨p, hp, hend⟩ := mem_generatorPositions.1 hq
    change q ∈ C.counted ∪ ownedIntervalPositions cells
    rcases List.mem_append.1 hp with hcut | hmesh
    · exact Finset.mem_union_left _ (hC.generatorPositions_counted (mem_generatorPositions.2 ⟨p,hcut,hend⟩))
    · obtain ⟨I, hI, rfl⟩ := List.mem_map.1 hmesh
      exact Finset.mem_union_right _ (mem_ownedIntervalPositions.2 ⟨I,hI,ownedLevels_declaredEnds hend⟩)

theorem buildExtractionOverlay_on_canonical {D : Trial} {K : Constants D.β} {i : ℕ}
    {middle : Bool} {C : CutData} (hC : CutInputV2 D K i middle C)
    (physicalOrigin cdfOrigin : ℝ) (sources : List OwnedInterval)
    (hdom : IsIntervalPart (extractionOverlayDomain C sources))
    (hsource : ∀ I ∈ sources, (ownedLevels I).Nonempty)
    (hcont : ContinuousOn (fun q : Level => cdf D q) (extractionPhysicalHull C)) :
    OverlayOnV2 D C sources physicalOrigin cdfOrigin
      (buildExtractionOverlay D C physicalOrigin cdfOrigin sources hdom) := by
  have hHull : C.physicalHull = occupiedHull C.ambient (fun q => (q : ℝ)) := hC.toCutInput.2.2.2.1
  obtain ⟨hc, hi⟩ := occupiedPhysicalHull_geometry C hHull
  have hmon : Monotone (fun q : Level => cdf D q) :=
    fun _ _ h => Paper.parisiCDF_monotone D.profile.val h
  have hwidth : 0 < endpointWidth D.N := by
    unfold endpointWidth
    exact Real.rpow_pos_of_pos (Nat.cast_pos.2 D.positiveSize) _
  obtain ⟨hintervals, hends⟩ := overlay_generators_on_canonical_cuts hC physicalOrigin cdfOrigin sources hdom
  exact buildExtractionOverlay_on_of_deps extractionAxisMesh D C physicalOrigin cdfOrigin sources
    hdom hc hi hcont (hmon.monotoneOn _) hwidth hsource hC.countedFar hintervals hends

theorem ownedIntervalPositions_card_le (cells : List OwnedInterval) :
    (ownedIntervalPositions cells).card ≤ 2 * cells.length := by
  have hlength : (cells.flatMap fun c => [c.lo,c.hi]).length = 2 * cells.length := by
    induction cells with
    | nil => simp
    | cons x cells ih =>
      simp [List.flatMap_cons, ih, Nat.mul_succ, Nat.add_assoc]
  exact (List.toFinset_card_le _).trans_eq hlength

theorem overlayFromMeshes_count_inflation (C : CutData) (physicalOrigin cdfOrigin : ℝ)
    (physical mass sources : List OwnedInterval)
    (hdom : IsIntervalPart (extractionOverlayDomain C sources)) :
    let O := overlayFromMeshes C physicalOrigin cdfOrigin physical mass sources hdom
    O.counted.card ≤ C.counted.card + 2 * (physical.length + mass.length + sources.length) ∧
    overlayCount O ≤ 2 + 3 * C.counted.card + 6 * (physical.length + mass.length + sources.length) := by
  let O := overlayFromMeshes C physicalOrigin cdfOrigin physical mass sources hdom
  let extra := ownedIntervalPositions (physical ++ mass ++ sources)
  have hAdd : extra.card ≤ 2 * (physical.length + mass.length + sources.length) := by
    simpa only [extra, List.length_append] using ownedIntervalPositions_card_le (physical ++ mass ++ sources)
  have hp : O.counted.card ≤ C.counted.card + 2 * (physical.length + mass.length + sources.length) :=
    (Finset.card_union_le (s := C.counted) (t := extra)).trans (Nat.add_le_add_left hAdd _)
  have hc : overlayCount O ≤ 2 + 3 * O.counted.card :=
    (overlayFromMeshes_count C physicalOrigin cdfOrigin physical mass sources hdom).2
  exact ⟨hp, hc.trans (by omega)⟩

theorem buildExtractionOverlay_count_inflation (D : Trial) (C : CutData)
    (physicalOrigin cdfOrigin : ℝ) (sources : List OwnedInterval)
    (hdom : IsIntervalPart (extractionOverlayDomain C sources)) :
    let O := buildExtractionOverlay D C physicalOrigin cdfOrigin sources hdom
    O.counted.card ≤ C.counted.card + 2 * (O.physicalMesh.length + O.cdfMesh.length + sources.length) ∧
    overlayCount O ≤ 2 + 3 * C.counted.card + 6 * (O.physicalMesh.length + O.cdfMesh.length + sources.length) :=
  overlayFromMeshes_count_inflation C physicalOrigin cdfOrigin _ _ sources hdom

end SKUpper.Geometry
