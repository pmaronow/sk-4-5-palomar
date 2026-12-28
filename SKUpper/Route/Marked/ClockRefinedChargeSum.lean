module
public import SKUpper.Route.Marked.ClockRefinedAddressMap
public import SKUpper.Route.Marked.ClockAddressChargeFlow

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy SKUpper.Marked
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace SKUpper.Route.MarkedHeat

private theorem paddedVertexAddress_root {v d : ℕ} (T : FiniteTerminalGenealogy d)
    (i : Fin (v+1)) (q : ℕ → Level) (old : FiniteCascadeRecordVertex T → TreeAddress v)
    (hOld : old (.root T) = (i,q d)) (n : ℕ) :
    paddedVertexAddress T i q old n (.root (observationTreePad T n)) = (i,q (d+n)) := by
  cases n with
  | zero => exact hOld
  | succ n => rfl

private theorem paddedEdgeChargeSum {v d : ℕ} (T : FiniteTerminalGenealogy d)
    (a : ℕ → ℝ) (i : Fin (v+1)) (q : ℕ → Level)
    (old : FiniteCascadeRecordVertex T → TreeAddress v) (hOld : old (.root T) = (i,q d))
    (F : TreeAddress v → ℝ) (n : ℕ) :
    clockVertexSum (clockEdgeCharges a (observationTreePad T n)) (fun w => F (paddedVertexAddress T i q old n w)) =
      clockVertexSum (clockEdgeCharges a T) (fun w => F (old w)) +
        ∑ p ∈ Finset.range n, (finiteCascadeStartingMass a (d+p)-a (d+p))*F (i,q (d+p)) := by
  induction n with
  | zero => simp [paddedVertexAddress,clockVertexSum,observationTreePad]
  | succ n ih =>
    have he := paddedVertexAddress_root T i q old hOld n
    simp only [observationTreePad,clockEdgeCharges,clockVertexSum,List.map_cons,List.sum_cons,
      List.map_map,Function.comp_def,paddedVertexAddress,advanceVertexReadout,he,Finset.sum_range_succ]
    change (finiteCascadeStartingMass a (d+n)-a (d+n))*F (i,q (d+n)) +
      clockVertexSum (clockEdgeCharges a (observationTreePad T n)) (fun w => F (paddedVertexAddress T i q old n w)) = _
    rw [ih]
    dsimp only [clockVertexSum]
    ring

private theorem paddedForkChargeSum {v d : ℕ} (T : FiniteTerminalGenealogy d)
    (a : ℕ → ℝ) (i : Fin (v+1)) (q : ℕ → Level)
    (old : FiniteCascadeRecordVertex T → TreeAddress v) (F : TreeAddress v → ℝ) (n : ℕ) :
    clockVertexSum (clockForkCharges a (observationTreePad T n)) (fun w => F (paddedVertexAddress T i q old n w)) =
      clockVertexSum (clockForkCharges a T) (fun w => F (old w)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa only [observationTreePad,clockForkCharges,clockVertexSum,List.map_map,Function.comp_def,
      paddedVertexAddress,advanceVertexReadout] using ih

namespace ClockRefinementGrid

variable {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ} (C : ClockRefinementGrid M j)

theorem refinedEdgeForkCharges_eq_original {m k d : ℕ} (E : Trial) (H : HistoryTree k)
    (R : CascadeRow m) (hr : AdmissibleRow R) (hμ : R.μ = E.profile.val) (hs : R.s = E.s)
    (hCells : ∀ n, (R.μ : Measure Level) (Ioo (C.refinedLevel H.original.level (n+1))
      (C.refinedLevel H.original.level n)) = 0)
    (F : TreeAddress H.vertices → ℝ) (hf : ∀ i, Integrable (fun t => F (i,t)) (freeMeasure E))
    (T : FiniteTerminalGenealogy d) (p : List FieldStep)
    (hp : ∀ x, fieldNodeDepth H.original.tree (p++x) = fieldNodeDepth T x) :
    let q := C.refinedLevel H.original.level
    let a := fun p => Paper.parisiCDF R.μ (q (p+1))
    let U := observationRefineTree C.padding T
    let f := fun v => F (C.vertexAddress H T p v)
    clockVertexSum (clockEdgeCharges a U) f + clockVertexSum (clockForkCharges a U) f =
      originalClockCharges E H F T p := by
  intro q a U f
  have hq := C.refinedLevel_antitone H.original.schedule.1
  have h₀ : q 0 = 1 := by simpa only [Nat.mul_zero] using
    (C.oldLevel (q:=H.original.level) 0).trans H.original.schedule.2.1
  have hMass (n : ℕ) : (R.μ : Measure Level) (Ioo (q (n+1)) (q n)) = 0 := hCells n
  induction T generalizing p with
  | leaf => simp [U,clockEdgeCharges,clockForkCharges,clockVertexSum,originalClockCharges]
  | @advance d T ih =>
    let n := observationRefinementDepth C.padding d
    let pad := C.padding d
    let u := p++[.advance]
    let V := observationRefineTree C.padding T
    let i := (H.contraction.point u).1
    let old := C.vertexAddress H T u
    have hU : ∀ x, fieldNodeDepth H.original.tree (u++x) = fieldNodeDepth T x := by
      intro x
      simp only [u,List.append_assoc,hp,fieldNodeDepth,List.cons_append,List.nil_append]
    have hold : old (.root V) = (i,q n) := by
      rw [show old (.root V) = H.contraction.point u from C.vertexAddress_root H T u]
      have hu : fieldNodeDepth H.original.tree u = some d := by simpa only [List.append_nil,fieldNodeDepth] using hU []
      have h := (H.contraction.location _ _ hu).2
      have he : q n = H.original.level d := by
        rw [show n = (C.depth+2)*d from C.refinementDepth d]
        exact C.oldLevel d
      exact Prod.ext rfl (h.trans he.symm)
    have hE := paddedEdgeChargeSum V a i q old hold F pad
    have hB := paddedForkChargeSum V a i q old F pad
    have hOld := ih u hU
    have hs₀ : q n = H.original.level d := by
      rw [show n = (C.depth+2)*d from C.refinementDepth d]
      exact C.oldLevel d
    have hs₁ : q (n+pad+1) = H.original.level (d+1) := by
      rw [show n+pad+1 = (C.depth+2)*(d+1) by
        rw [show n = (C.depth+2)*d from C.refinementDepth d,Nat.mul_succ]
        dsimp [pad,ClockRefinementGrid.padding]; omega]
      exact C.oldLevel (d+1)
    have hf' : Integrable (fun t => F (i,t)) (QuantitativeFollowup.parisiFreeMeasure R.μ R.s) := by
      rw [hμ,hs]; exact hf i
    have hI := clockFineIntervals_integral R hr q hq hMass n (pad+1) (fun t => F (i,t)) hf'
    rw [show n+(pad+1) = n+pad+1 by omega,hs₀,hs₁,hμ,hs] at hI
    simp only [U,f,observationRefineTree,clockEdgeCharges,clockForkCharges,clockVertexSum,List.map_cons,
      List.sum_cons,List.map_map,Function.comp_def,vertexAddress,advanceVertexReadout,originalClockCharges]
    change (finiteCascadeStartingMass a (n+pad)-a (n+pad))*F (i,q (n+pad)) +
      clockVertexSum (clockEdgeCharges a (observationTreePad V pad)) (fun w => F (paddedVertexAddress V i q old pad w)) +
      clockVertexSum (clockForkCharges a (observationTreePad V pad)) (fun w => F (paddedVertexAddress V i q old pad w)) = _
    rw [hE,hB]
    change clockVertexSum (clockEdgeCharges a V) (fun w => F (old w)) +
      clockVertexSum (clockForkCharges a V) (fun w => F (old w)) = _ at hOld
    change _ = (∫ r in Ioc (H.original.level (d+1)) (H.original.level d),
      F (i,r) ∂QuantitativeFollowup.parisiFreeMeasure E.profile.val E.s) + originalClockCharges E H F T u
    rw [hI,← hOld]
    dsimp only [a]
    simp_rw [clockStartingMass_eq_cdf R.μ q h₀]
    simp only [hμ,Finset.sum_range_succ]
    ring
  | @fork d T W ihT ihW =>
    have hL (r) : fieldNodeDepth H.original.tree ((p++[.left])++r) = fieldNodeDepth T r := by
      rw [List.append_assoc,hp]; rfl
    have hR (r) : fieldNodeDepth H.original.tree ((p++[.right])++r) = fieldNodeDepth W r := by
      rw [List.append_assoc,hp]; rfl
    have hT := ihT (p++[.left]) hL
    have hU := ihW (p++[.right]) hR
    dsimp only [clockVertexSum] at hT hU
    have he : Paper.parisiCDF R.μ (q (observationRefinementDepth C.padding d)) =
        cdf E (H.original.level d) := by
      dsimp only [q]
      rw [C.refinementDepth,C.oldLevel,hμ]
      rfl
    simp only [U,f,observationRefineTree,clockEdgeCharges,clockForkCharges,clockVertexSum,List.map_cons,
      List.sum_cons,List.map_append,List.sum_append,List.map_map,Function.comp_def,vertexAddress,forkVertexReadout,originalClockCharges]
    rw [clockStartingMass_eq_cdf R.μ q h₀,he]
    linarith only [hT,hU]

end ClockRefinementGrid
end SKUpper.Route.MarkedHeat
