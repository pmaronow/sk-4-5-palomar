module
public import SKUpper.Route.Marked.ClockRefinedChargeSum
public import SKUpper.MarkedAdapters.FiniteAddressRankTransportV5

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy SKUpper.Marked
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

namespace SKUpper.Route.MarkedHeat

private theorem paddedVertexAddress_agreesAtForkRoots {v d : ℕ} (T : FiniteTerminalGenealogy d)
    (i : Fin (v+1)) (q : ℕ → Level)
    (old : FiniteCascadeRecordVertex T → TreeAddress v) (F : TreeAddress v → ℝ)
    (n : ℕ) (hF : agreesAtForkRoots T (F ∘ old)) :
    agreesAtForkRoots (observationTreePad T n) (fun w => F (paddedVertexAddress T i q old n w)) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    simpa only [observationTreePad,agreesAtForkRoots,paddedVertexAddress,advanceVertexReadout] using ih

namespace ClockRefinementGrid

variable {fixed : Set Level} {M : RetainedMesh fixed} {j : ℕ} (C : ClockRefinementGrid M j)

theorem refinedAddress_agreesAtForkRoots {k d : ℕ} (H : HistoryTree k)
    (F : TreeAddress H.vertices → ℝ) (T : FiniteTerminalGenealogy d) (p : List FieldStep)
    (hp : ∀ x, fieldNodeDepth H.original.tree (p++x) = fieldNodeDepth T x) :
    agreesAtForkRoots (observationRefineTree C.padding T) (fun w => F (C.vertexAddress H T p w)) := by
  induction T generalizing p with
  | leaf => trivial
  | @advance d T ih =>
    have hp' (r) : fieldNodeDepth H.original.tree ((p++[.advance])++r) = fieldNodeDepth T r := by
      rw [List.append_assoc,hp]; rfl
    exact paddedVertexAddress_agreesAtForkRoots _ _ _ _ F _ (ih _ hp')
  | @fork d T U ihT ihU =>
    have hL (r) : fieldNodeDepth H.original.tree ((p++[.left])++r) = fieldNodeDepth T r := by
      rw [List.append_assoc,hp]; rfl
    have hR (r) : fieldNodeDepth H.original.tree ((p++[.right])++r) = fieldNodeDepth U r := by
      rw [List.append_assoc,hp]; rfl
    have h := hp []
    have h₁ := hp [.left]
    have h₂ := hp [.right]
    simp only [fieldNodeDepth,List.append_nil] at h h₁ h₂
    have hLeft := H.contraction.edge p .left _ _ h h₁
    have hRight := H.contraction.edge p .right _ _ h h₂
    simp only [ite_true] at hLeft hRight
    refine ⟨?_,?_,ihT _ hL,ihU _ hR⟩
    · change F (C.vertexAddress H T (p++[.left]) (.root (observationRefineTree C.padding T))) = F (H.contraction.point p)
      rw [C.vertexAddress_root,hLeft]
    · change F (C.vertexAddress H U (p++[.right]) (.root (observationRefineTree C.padding U))) = F (H.contraction.point p)
      rw [C.vertexAddress_root,hRight]

theorem refinedVertexCharges_eq_addressIntegral {m n k : ℕ} (E : Trial) (H : HistoryTree k)
    (R : CascadeRow m) (hr : AdmissibleRow R) (hμ : R.μ = E.profile.val) (hs : R.s = E.s)
    (hCells : ∀ p, (R.μ : Measure Level) (Ioo (C.refinedLevel H.original.level (p+1))
      (C.refinedLevel H.original.level p)) = 0)
    (R₀ : CascadeRow n) (z : RowRecord n k H)
    (F : TreeAddress H.vertices → ℝ) (hMeas : Measurable F)
    (hf : ∀ i, Integrable (fun t => F (i,t)) (freeMeasure E))
    (hpar : ∀ i, F (i,H.skeleton.level (H.skeleton.parent i)) =
      F (H.skeleton.parent i,H.skeleton.level (H.skeleton.parent i))) :
    let G := C.refine H.original
    let a := fun p => Paper.parisiCDF R.μ (G.level (p+1))
    clockVertexSum (finiteCascadeVertexCharges a R.s G.tree)
      (fun w => F (C.vertexAddress H H.original.tree [] w)) =
      ∫ a, F a ∂addressMeasure E H.skeleton := by
  intro G a
  let f := fun w => F (C.vertexAddress H H.original.tree [] w)
  have hDepth : ∀ p, fieldNodeDepth H.original.tree ([]++p) = fieldNodeDepth H.original.tree p := fun _ => rfl
  have hFork := C.refinedAddress_agreesAtForkRoots H F H.original.tree [] hDepth
  have hEF := C.refinedEdgeForkCharges_eq_original E H R hr hμ hs hCells F hf H.original.tree [] hDepth
  change clockVertexSum (clockEdgeCharges a G.tree) f + clockVertexSum (clockForkCharges a G.tree) f = _ at hEF
  change clockVertexSum (finiteCascadeVertexCharges a R.s G.tree) f = _
  rw [clockVertexCharges_eq_edges_forks a R.s G.tree f hFork,hEF]
  have hq : finiteCascadeStartingMass a G.depth = cdf E 0 := by
    dsimp only [a]
    rw [clockStartingMass_eq_cdf R.μ G.level G.schedule.2.1,G.schedule.2.2,hμ]
    rfl
  have hroot : f (.root G.tree) = F (0,0) := by
    change F (C.vertexAddress H H.original.tree [] (.root (observationRefineTree C.padding H.original.tree))) = _
    rw [C.vertexAddress_root,H.contraction.root]
  rw [hq,hs,hroot]
  exact originalClockCharges_eq_addressIntegral E H R₀ z F hMeas hf hpar

end ClockRefinementGrid

theorem sourceClockRefinement_charges_eq_addressIntegral {m k : ℕ} (D : Trial) (H : HistoryTree k)
    (R : CascadeRow m) (hμ : R.μ = D.profile.val) (hs : R.s = D.s) (j : ℕ)
    (hr : AdmissibleRow ((sourceMesh H.original).row R j)) (z : RowRecord m k H)
    (F : TreeAddress H.vertices → ℝ) (hMeas : Measurable F)
    (hf : ∀ i, Integrable (fun t => F (i,t))
      (freeMeasure (SKUpper.Marked.FiveScore.roundedTrialV5 D (sourceMesh H.original) j)))
    (hpar : ∀ i, F (i,H.skeleton.level (H.skeleton.parent i)) =
      F (H.skeleton.parent i,H.skeleton.level (H.skeleton.parent i))) :
    let M := sourceMesh H.original
    let E := SKUpper.Marked.FiveScore.roundedTrialV5 D M j
    let C := sourceClockRefinement H.original j
    let G := C.refine H.original
    let Rj := M.row R j
    let a := fun p => Paper.parisiCDF Rj.μ (G.level (p+1))
    clockVertexSum (finiteCascadeVertexCharges a Rj.s G.tree)
      (fun w => F (C.vertexAddress H H.original.tree [] w)) =
      ∫ a, F a ∂addressMeasure E H.skeleton := by
  intro M E C G Rj a
  have hμ' : Rj.μ = E.profile.val := congrArg (fun μ => μ.map (M.round j)) hμ
  have hs' : Rj.s = E.s := hs
  have hCells (p : ℕ) := roundedProfile_zero_openCellV3 M R j _ _
    (C.refinedLevel_gaps H.original.schedule.1 p)
  exact C.refinedVertexCharges_eq_addressIntegral E H Rj hr hμ' hs' hCells R z F hMeas hf hpar

end SKUpper.Route.MarkedHeat
