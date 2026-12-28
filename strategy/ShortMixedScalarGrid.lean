module
public import ShortMixedScalarDelete
public import ShortMixedGridReadout
public import KScalarSelectedTree
public import KCompactTrialClock

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

open CompactShape CompactRow SKRow.Schedule

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X : Type}

def constantClockScalarRow (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : CompactRow 1 where
  n_pos := by decide
  beta := 2*β/Real.sqrt 3
  beta_pos := by positivity
  time := 1/2
  time_range := by norm_num
  floor := s
  floor_range := hs
  clock := id
  clock_mono := monotone_id
  clock_continuous := continuous_id
  clock_zero := rfl
  clock_one := rfl

theorem constantClockScalarRate (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    (constantClockScalarRow β hβ s hs).scalarRate = β^2 := by
  unfold CompactRow.scalarRate CompactRow.fieldRate CompactRow.alpha
  simp only [constantClockScalarRow,Nat.cast_one]
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  ring

def scalarMaskedObservable (keep : X → Bool) : EndpointObservable 1 X :=
  fun T _ σ => tensor (selectedScalarFeature keep) T σ

private theorem selectedScalarFeature_norm (keep : X → Bool) (x : X) (σ : Configuration 1) :
    ‖selectedScalarFeature keep x σ‖=1 := by
  cases hk : keep x <;> cases hv : σ 0 <;> simp [selectedScalarFeature,hk,hv,Paper.spinSign]

mutual
  theorem scalarMaskedTensor_norm (keep : X → Bool) (T : CompactShape X) (σ : Outcome (Configuration 1) T) :
      ‖tensor (selectedScalarFeature keep) T σ‖=1 := by
    cases T with
    | leaf A =>
      induction A using Multiset.induction_on with
      | empty => simp [tensor]
      | cons x A ih =>
        simp only [tensor,Multiset.map_cons,Multiset.prod_cons,norm_mul,selectedScalarFeature_norm,one_mul] at *
        exact ih σ
    | fork P => exact scalarMaskedForestTensor_norm keep P σ
  termination_by structural T

  theorem scalarMaskedForestTensor_norm (keep : X → Bool) (P : CompactForestShape X)
      (σ : ForestOutcome (Configuration 1) P) : ‖forestTensor (selectedScalarFeature keep) P σ‖=1 := by
    cases P with
    | nil => exact norm_one
    | cons T P =>
      rw [forestTensor,norm_mul,scalarMaskedTensor_norm keep T σ.1,scalarMaskedForestTensor_norm keep P σ.2,one_mul]
  termination_by structural P
end

theorem scalarMaskedObservable_bound (keep : X → Bool) (T : CompactShape X) (c : clocks T)
    (σ : Outcome (Configuration 1) T) : ‖scalarMaskedObservable keep T c σ‖ ≤ 1 :=
  (scalarMaskedTensor_norm keep T σ).le

def finiteScalarMasked (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) (G : GridLaw)
    (keep : X → Bool) (M : Finset X) (U : Signed.Tree X (G.steps+2)) : ℝ :=
  let P := (constantClockScalarRow β hβ s hs).schedule G
  let d := P.scalarCascade (X := X) (fun _ _ => 1)
  (d.rootNormalizer (G.steps+2))⁻¹*d.jointMoment M
    (fun v => ∏ x : M, if keep x.val then Paper.spinSign (v x) else 1)
      (G.steps+3) (P.mass (G.steps+2)) (U ::ₘ 0) 0

theorem finiteScalarMasked_grid (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1)
    (G : GridLaw) (hG : G.floor=s) (keep : X → Bool) (M : Finset X) (U : GridTree X (G.steps+2))
    (hU : U.expLabels=M.val) :
    finiteScalarMasked β hβ s hs G keep M U.expand =
      scalarSelected β G.profile keep (U.compact G.clock) := by
  let Q := constantClockScalarRow β hβ s hs
  let P := Q.schedule G
  have hP : P.scalarRate=β^2 := constantClockScalarRate β hβ s hs
  have hp : 0 < P.scalarRate := hP.symm ▸ sq_pos_of_pos hβ
  have hModel : P.nativeScalar hp = scalarRestartSpinModel β hβ :=
    nativeScalar_model_eq β hβ _ (fun _ => hP) (fun _ => rfl)
  have hClock : P.scalarClock=id := rfl
  have hCount (x : X) (hx : x∈M) : (Signed.labels (G.steps+2) U.expand).count x=1 := by
    change U.expLabels.count x=1
    rw [hU]
    exact Multiset.count_eq_one_of_mem M.nodup hx
  unfold finiteScalarMasked
  dsimp only
  rw [P.scalar_joint_endpoint hp U M _ hCount,hModel,hClock,show P.scheme=G.scheme from rfl,G.scheme_profile,
    G.schemeClock_eq,show P.floor=s from hG]
  have hZ := (P.scalarCascade (X := X) (fun _ _ => 1)).rootNormalizer_pos (G.steps+2)
  rw [← mul_assoc,inv_mul_cancel₀ hZ.ne',one_mul]
  have hm : G.profile.map id = G.profile := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_id]
  simp only [hm,mapClocks_id]
  let T := U.shape
  let c := U.clockTuple G.clock
  have hT : CompactShape.realize T c=U.compact G.clock := U.realize_clockTuple G.clock
  have hc := GridTree.ordered_clockTuple G.clock_antitone U 0 (G.clock _).property.1
  have he := nativeScalarEndpoint_selectedProduct β hβ G.profile s id monotone_id rfl keep T c
  rw [endpointValue_ordered _ _ _ _ _ _ _ hc,mapClocks_id,clip_eq T 0 c hc,mapClocks_id,hT] at he
  rw [show scalarSelected β G.profile keep (U.compact G.clock) =
    scalarRootValue β G.profile (selectTreeMarks keep (U.compact G.clock)) from rfl,← he]
  apply integral_congr_ae
  exact .of_forall fun σ => by
    have hl : shapeLabels T = M.val := by
      rw [← labels_realize T c,hT,GridTree.labels_compact G.clock U]
      exact hU
    have hn : (shapeLabels T).Nodup := hl.symm ▸ M.nodup
    rw [tensor_eq_named_product _ _ _ hn,hl,Finset.val_toFinset,← Finset.prod_coe_sort]
    rfl

end
end SKSharp.Scalar
