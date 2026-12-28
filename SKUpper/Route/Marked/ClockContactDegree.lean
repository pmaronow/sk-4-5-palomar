module
public import FourPapersCommon.FiniteCascadeChargeLevels
public import FourPapersCommon.FiniteCascadeTreePathCovariance
public import FourPapersCommon.FiniteCascadeContinuationVertexGeometry
public import SKUpper.Route.Marked.ClockHeatSupport
public import SKUpper.MarkedAdapters.FiniteClockEntryMesh

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy MeasureTheory Set SKUpper.Marked QuantitativePaper

namespace SKUpper.Route.MarkedHeat

@[reducible] def clockEdgeCharges (a : ℕ → ℝ) :
    {j : ℕ} → (T : FiniteTerminalGenealogy j) → List (ℝ × FiniteCascadeRecordVertex T)
  | _, .leaf => []
  | _, @FiniteTerminalGenealogy.advance j T =>
    (finiteCascadeStartingMass a j-a j,.child (.root T)) ::
      (clockEdgeCharges a T).map (fun c => (c.1,.child c.2))
  | _, .fork T U => (clockEdgeCharges a T).map (fun c => (c.1,.left c.2)) ++
    (clockEdgeCharges a U).map (fun c => (c.1,.right c.2))

@[reducible] def clockForkCharges (a : ℕ → ℝ) :
    {j : ℕ} → (T : FiniteTerminalGenealogy j) → List (ℝ × FiniteCascadeRecordVertex T)
  | _, .leaf => []
  | _, .advance T => (clockForkCharges a T).map (fun c => (c.1,.child c.2))
  | j, .fork T U => (finiteCascadeStartingMass a j,.root (.fork T U)) ::
    ((clockForkCharges a T).map (fun c => (c.1,.left c.2)) ++
      (clockForkCharges a U).map (fun c => (c.1,.right c.2)))

@[reducible] def agreesAtForkRoots :
    {j : ℕ} → (T : FiniteTerminalGenealogy j) → (FiniteCascadeRecordVertex T → ℝ) → Prop
  | _, .leaf, _ => True
  | _, .advance T, F => agreesAtForkRoots T (fun v => F (.child v))
  | _, .fork T U, F =>
    F (.left (.root T)) = F (.root (.fork T U)) ∧
    F (.right (.root U)) = F (.root (.fork T U)) ∧
    agreesAtForkRoots T (fun v => F (.left v)) ∧ agreesAtForkRoots U (fun v => F (.right v))

def clockVertexSum {j : ℕ} {T : FiniteTerminalGenealogy j}
    (cs : List (ℝ × FiniteCascadeRecordVertex T)) (F : FiniteCascadeRecordVertex T → ℝ) : ℝ :=
  (cs.map (fun c => c.1 * F c.2)).sum

theorem clockVertexCharges_eq_edges_forks (a : ℕ → ℝ) (s : ℝ)
    {j : ℕ} (T : FiniteTerminalGenealogy j) (F : FiniteCascadeRecordVertex T → ℝ)
    (hF : agreesAtForkRoots T F) :
    clockVertexSum (finiteCascadeVertexCharges a s T) F =
      clockVertexSum (clockEdgeCharges a T) F + clockVertexSum (clockForkCharges a T) F +
        (finiteCascadeStartingMass a j-s)*F (.root T) := by
  induction T generalizing s with
  | leaf =>
    simp [clockVertexSum,finiteCascadeVertexCharges,finiteCascadeTreeRootCoefficient,
      finiteCascadeVertexInteriorCharges,finiteCascadeStartingMass]
  | @advance j T ih =>
    have h := ih (finiteCascadeStartingMass a j) (fun v => F (.child v)) hF
    simp only [clockVertexSum,finiteCascadeVertexCharges,finiteCascadeVertexInteriorCharges,
      finiteCascadeTreeRootCoefficient,clockEdgeCharges,clockForkCharges,List.map_cons,List.sum_cons,
      List.map_map,Function.comp_def,finiteCascadeStartingMass,sub_self,zero_mul,add_zero,sub_mul] at h ⊢
    linarith only [h]
  | @fork j T U ihT ihU =>
    obtain ⟨hT,hU,hF₁,hF₂⟩ := hF
    have H₁ := ihT (finiteCascadeStartingMass a j) (fun v => F (.left v)) hF₁
    have H₂ := ihU (finiteCascadeStartingMass a j) (fun v => F (.right v)) hF₂
    simp only [clockVertexSum,finiteCascadeVertexCharges,finiteCascadeVertexInteriorCharges,
      finiteCascadeTreeRootCoefficient,clockEdgeCharges,clockForkCharges,List.map_cons,List.sum_cons,
      List.map_append,List.sum_append,List.map_map,Function.comp_def,sub_self,zero_mul,add_zero,
      hT,hU,add_mul,sub_mul] at H₁ H₂ ⊢
    linarith only [H₁,H₂]

theorem clockFieldReadout_agreesAtForkRoots {S : Type} [Fintype S] {d : ℕ} (T : FiniteTerminalGenealogy d)
    (F : ℕ → FiniteStateField S → ℝ) (H : FiniteStateField S) (z : Records (FiniteStateField S) S T) :
    agreesAtForkRoots T (fun v => F v.depth (v.field H z)) := by
  induction T generalizing H with
  | leaf => trivial
  | advance T ih => exact ih z.1 z.2
  | fork T U ihT ihU => exact ⟨rfl,rfl,ihT H z.1,ihU H z.2⟩

@[reducible] def clockRootArity : {d : ℕ} → FiniteTerminalGenealogy d → ℕ
  | _, .leaf => 1
  | _, .advance _ => 1
  | _, .fork T U => clockRootArity T+clockRootArity U

@[reducible] def clockRootForkCount : {d : ℕ} → FiniteTerminalGenealogy d → ℕ
  | _, .leaf => 0
  | _, .advance _ => 0
  | _, .fork T U => clockRootForkCount T+clockRootForkCount U+1

theorem clockRootForkCount_add_one {d : ℕ} (T : FiniteTerminalGenealogy d) :
    clockRootForkCount T+1 = clockRootArity T := by
  induction T with
  | leaf => rfl
  | advance _ _ => rfl
  | fork T U ihT ihU =>
    simp only [clockRootForkCount,clockRootArity]
    omega

theorem clockRootCoefficient_eq_arity (a : ℕ → ℝ) {d : ℕ} (T : FiniteTerminalGenealogy d) :
    finiteCascadeTreeRootCoefficient a T =
      (clockRootArity T : ℝ)*finiteCascadeStartingMass a d := by
  induction T with
  | leaf => simp [clockRootArity,finiteCascadeStartingMass,finiteCascadeTreeRootCoefficient]
  | advance _ _ => simp [clockRootArity,finiteCascadeStartingMass,finiteCascadeTreeRootCoefficient]
  | fork T U ihT ihU =>
    simp only [finiteCascadeTreeRootCoefficient,clockRootArity,Nat.cast_add,add_mul]
    rw [ihT,ihU]

theorem clockStartingMass_eq_cdf (μ : Paper.ParisiMeasure) (q : ℕ → Level) (h₀ : q 0 = 1)
    (j : ℕ) :
    finiteCascadeStartingMass (fun k => Paper.parisiCDF μ (q (k+1))) j =
      Paper.parisiCDF μ (q j) := by
  cases j with
  | zero =>
    change 1 = Paper.parisiCDF μ (q 0)
    rw [h₀]
    exact (Paper.parisiCDF_eq_one_of_one_le μ le_rfl).symm
  | succ j => rfl

theorem clockContactReadout_agreesAtForkRoots {S : Type} [Fintype S] {d : ℕ} (T : FiniteTerminalGenealogy d)
    (F : ℕ → FiniteStateField S → ℕ → ℝ) (H : FiniteStateField S) (z : Records (FiniteStateField S) S T) (w : FiniteCascadeRecordVertex T) :
    agreesAtForkRoots T (fun v => F v.depth (v.field H z) (finiteCascadeCommonPathDepth T v w)) := by
  induction T generalizing H with
  | leaf => trivial
  | @advance j T ih =>
    cases w with
    | root => exact clockFieldReadout_agreesAtForkRoots T (fun j y => F j y _) z.1 z.2
    | child w => exact ih z.1 z.2 w
  | @fork j T U ihT ihU =>
    refine ⟨?_,?_,?_,?_⟩
    · cases w with
      | root => rfl
      | left w => simp [finiteCascadeCommonPathDepth,finiteCascadeCommonPathDepth_root_left,
          FiniteCascadeRecordVertex.depth,FiniteCascadeRecordVertex.field]
      | right w => rfl
    · cases w with
      | root => rfl
      | left w => rfl
      | right w => simp [finiteCascadeCommonPathDepth,finiteCascadeCommonPathDepth_root_left,
          FiniteCascadeRecordVertex.depth,FiniteCascadeRecordVertex.field]
    · cases w with
      | root => exact clockFieldReadout_agreesAtForkRoots T (fun j y => F j y _) H z.1
      | left w => exact ihT H z.1 w
      | right _ => exact clockFieldReadout_agreesAtForkRoots T (fun j y => F j y _) H z.1
    · cases w with
      | root => exact clockFieldReadout_agreesAtForkRoots U (fun j y => F j y _) H z.2
      | left _ => exact clockFieldReadout_agreesAtForkRoots U (fun j y => F j y _) H z.2
      | right w => exact ihU H z.2 w

theorem clockContactAndFuture_eq_finiteProfile {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (q : ℕ → Level) (hq : Antitone q) (h₀ : q 0 = 1) (h₁ : q 1 = 1) (d : ℕ)
    (hMass : ∀ p < d, (R.μ : Measure Level) (Ioo (q (p+1)) (q p)) = 0)
    (F : Level → ℝ)
    (hF : IntegrableOn F (Ioi (q d)) (QuantitativeFollowup.parisiFreeMeasure R.μ R.s)) :
    let a := fun p => Paper.parisiCDF R.μ (q (p+1))
    (∑ p ∈ Finset.range d, (a p-a (p+1))*F (q (p+1))) + a d*F (q d) =
      Paper.parisiCDF R.μ (q d)*F (q d) +
        ∫ r in Ioi (q d), F r ∂QuantitativeFollowup.parisiFreeMeasure R.μ R.s := by
  intro a
  cases d with
  | zero =>
    have hset : Ioi (q 0) = (∅ : Set Level) := by
      rw [h₀]
      ext r
      change (1 : Level) < r ↔ False
      exact ⟨fun h => (not_lt_of_ge r.property.2) h,False.elim⟩
    simp only [hset,setIntegral_empty,add_zero]
    simp [a,h₀,h₁]
  | succ d =>
    have hM (p : ℕ) (hp : p < d) : (R.μ : Measure Level) (Ioo (q (p+2)) (q (p+1))) = 0 :=
      hMass (p+1) (Nat.succ_lt_succ hp)
    rw [finiteProfile_strictFutureIntegral R hr q hq d h₁ hM F hF,Finset.sum_range_succ]
    change (∑ p ∈ Finset.range d, (a p-a (p+1))*F (q (p+1))) +
      (a d-a (d+1))*F (q (d+1)) + a (d+1)*F (q (d+1)) =
      a d*F (q (d+1)) + ∑ p ∈ Finset.range d, (a p-a (p+1))*F (q (p+1))
    ring

end SKUpper.Route.MarkedHeat
