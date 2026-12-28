module
public import SKUpper.MarkedAdapters.IncidentSpatialHeatV4
public import SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import all SKUpper.MarkedAdapters.IncidentSpatialHeatV4
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory FourPapersCommon QuantitativePaper
open scoped Topology BigOperators NNReal ENNReal Classical
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace SKUpper.Marked.AddressedLikelihood
open private Records SubtreeView actionPrimitive actionPrimitive_sub address_field_label ancestor_of_terminal_prefix
  ancestry_level ancestry_parent' ancestry_refl' ancestry_trans' cdf_pos crossing_bounds
  cut_prefix_for_label edgeLabel edgeLogWeight exists_label_below fieldAlong_after flow_advance
  flow_fork labelPath levels_outside_crossing measurable_rowPotential_apply measurable_sourceAddressField nativeTreeLogWeight
  owner_unique pathShare potential_bounded primitive_charge_sum remainingFlow rowHorizon
  rowPotential_one sourceAddressField_abs_bound sourceAddressField_zero terminalPayoff treeOscillation vertexCharge_nonnegative
  vertex_fields_agree view_advance view_left view_right from SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
open private continuationLogDensity from SKUpper.MarkedAdapters.IncidentSpatialHeatV4

def addressedLogWeightV4 (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ} (H : HistoryTree k)
    (z : RowRecord ((D.N-1)+2) k H) : ℝ :=
  (∑ i : Fin k, rowEnergy R z.1 (fieldAlong R H.original.level H.original.tree (H.original.labels i) 0 z.2 1)
    (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) z.2)) -
    ∫ a, rowPotential R z.1 a.2 (sourceAddressField R H a z) ∂addressMeasure D H.skeleton

private def vertexPotentialPath (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ} (H : HistoryTree k)
    (z : RowRecord ((D.N-1)+2) k H) (i : Fin (H.vertices+1)) (q : Level) : ℝ :=
  rowPotential R z.1 q (sourceAddressField R H (i,q) z)

private theorem vertexPotentialPath_integrable (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hc : ∀ i, Monotone (R.clock i)) (hμ : R.μ = D.profile.val)
    {k : ℕ} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H) (i : Fin (H.vertices+1)) :
    Integrable (vertexPotentialPath D R H z i) (freeMeasure D) := by
  have hm (i) := (hc i).measurable
  have hmo := hc
  have hf : Measurable (vertexPotentialPath D R H z i) :=
    measurable_rowPotential_apply hm measurable_const measurable_id
      ((measurable_sourceAddressField hm H).comp ((measurable_const.prodMk measurable_id).prodMk
        measurable_const))
  let _ : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
  obtain ⟨M,hM⟩ := potential_bounded R z.1 hmo hm (by rw [hμ]; exact cdf_pos D)
    (treeOscillation _ (rowHorizon R) H.original.tree z.2)
  exact (integrable_const M).mono' hf.aestronglyMeasurable (.of_forall fun q =>
    hM q _ (sourceAddressField_abs_bound hmo H (i,q) z))

private def edgePrimitive (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ} (H : HistoryTree k)
    (z : RowRecord ((D.N-1)+2) k H) (i : Fin (H.vertices+1)) (t : Level) : ℝ :=
  actionPrimitive D (vertexPotentialPath D R H z i)
    (max (H.skeleton.level (H.skeleton.parent i)) (min (H.skeleton.level i) t))

private theorem pathShare_crossing (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k} (H : HistoryTree k)
    (z : RowRecord ((D.N-1)+2) k H) {p : List FieldStep} {d : ℕ}
    (hp : fieldNodeDepth H.original.tree p = some (d+1))
    (hc : fieldNodeDepth H.original.tree (p++[.advance]) = some d)
    (hlt : H.original.level (d+1) < H.original.level d) :
    let i := (H.contraction.point (p++[.advance])).1
    let P := actionPrimitive D (vertexPotentialPath D R H z i)
    pathShare H p d (edgePrimitive D R H z) = P (H.original.level d) - P (H.original.level (d+1)) := by
  let i := (H.contraction.point (p++[.advance])).1
  have h₁ : H.skeleton.level (H.skeleton.parent i) ≤ H.original.level (d+1) ∧
      H.original.level d ≤ H.skeleton.level i := crossing_bounds H hp hc hlt
  have hpre := cut_prefix_for_label H hp hc hlt (edgeLabel H.skeleton i) (exists_label_below _ i).choose_spec
  change p++[.advance] <+: labelPath H (edgeLabel H.skeleton i) at hpre
  dsimp only
  unfold pathShare
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left hpre]
    simp only [edgePrimitive, min_eq_right h₁.2, min_eq_right (hlt.le.trans h₁.2),
      max_eq_right h₁.1, max_eq_right (h₁.1.trans hlt.le)]
    rfl
  · intro j _ hji
    split
    next h =>
      have hj := ancestor_of_terminal_prefix H _ _ h
      by_cases hu : H.skeleton.level j ≤ H.original.level (d+1)
      · simp only [edgePrimitive, min_eq_left hu, min_eq_left (hu.trans hlt.le), sub_self]
      by_cases hl : H.original.level d ≤ H.skeleton.level (H.skeleton.parent j)
      · have hp' := ancestry_level (ancestry_parent' H.skeleton j)
        simp only [edgePrimitive, min_eq_right (hl.trans hp'),
          min_eq_right (hlt.le.trans (hl.trans hp')), max_eq_left hl, max_eq_left (hlt.le.trans hl),
          sub_self]
      · have hhigh := (levels_outside_crossing H d j).resolve_left hu
        exact (hji (owner_unique (exists_label_below H.skeleton j).choose_spec hj
          (lt_of_not_ge hl) hhigh (h₁.1.trans_lt hlt) h₁.2)).elim
    next => rfl
  · simp

private theorem arc_eq_share (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    {k d} {H : HistoryTree k} {z : RowRecord ((D.N-1)+2) k H}
    (hf : ∀ i, Integrable (vertexPotentialPath D R H z i) (freeMeasure D))
    {S : FiniteTerminalGenealogy d} {x y p} (V : SubtreeView H R z (.advance S) x y p) :
    edgeLogWeight R z.1 (H.original.level (d+1)) (H.original.level d) x y.1 =
      pathShare H p d (edgePrimitive D R H z) := by
  let q := H.original.level
  let a := q (d+1)
  let b := q d
  have hab : a ≤ b := H.original.schedule.1 (Nat.le_succ d)
  rcases hab.eq_or_lt with he | hlt
  · simp [edgeLogWeight,pathShare,show H.original.level (d+1) = H.original.level d from he]
  have hp := V.depth []
  have hc := V.depth [.advance]
  simp only [List.append_nil,fieldNodeDepth] at hp hc
  rw [pathShare_crossing D R H z hp hc hlt, actionPrimitive_sub D
    (hf _) hlt]
  let i := (H.contraction.point (p++[.advance])).1
  let l := edgeLabel H.skeleton i
  have hpre := cut_prefix_for_label H hp hc hlt l (exists_label_below _ i).choose_spec
  obtain ⟨u,_,hu⟩ := V.labels l ((List.prefix_append _ _).trans hpre)
  have heval (r : Level) (har : a ≤ r) (hrb : r ≤ b) :
      vertexPotentialPath D R H z i r = rowPotential R z.1 r (edgeField R a x y.1 r) := by
    unfold vertexPotentialPath
    rw [address_field_label, show edgeLabel H.skeleton i = l from rfl,hu _ har]
    change H.original.level (d+1) ≤ r at har
    change r ≤ H.original.level d at hrb
    simp only [fieldAlong,ite_eq_left hrb,observedSegment,
      min_eq_right hrb,max_eq_right har,a,q]
  have he0 : edgeField R a x y.1 a = x := by funext t; simp [edgeField]
  change edgeLogWeight R z.1 a b x y.1 =
    _ * vertexPotentialPath D R H z i b - _ * vertexPotentialPath D R H z i a - _
  rw [edgeLogWeight,ite_eq_right hlt.ne,heval b hab le_rfl, heval a le_rfl hab,he0,hμ,hs]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  exact (heval t ht.1.le ht.2.le).symm

private theorem tree_weight_flow (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    {k j} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H)
    (hf : ∀ i, Integrable (vertexPotentialPath D R H z i) (freeMeasure D))
    (S : FiniteTerminalGenealogy j) (x) (y : Records ((D.N-1)+2) S) (p)
    (V : SubtreeView H R z S x y p) :
      let q := H.original.level
    nativeTreeLogWeight R q S (z.1,x) y =
      (∑ u : SpinAddress S, terminalPayoff R z.1 q S x y u) +
        remainingFlow H (edgePrimitive D R H z) p (q j) := by
  let q := H.original.level
  let B := edgePrimitive D R H z
  dsimp only
  induction S generalizing p x with
  | leaf =>
    simp only [nativeTreeLogWeight,remainingFlow,H.original.schedule.2.1,sub_self,ite_self,
      Finset.sum_const_zero,add_zero]
    change _ = ∑ u : Unit, _
    simp only [Fintype.sum_unique,terminalPayoff,fieldAlong,rowPotential_one]
    rfl
  | @advance d S ih =>
    simp only [nativeTreeLogWeight]
    rw [ih _ y.2 _ (view_advance V),arc_eq_share D R hμ hs hf V]
    rw [add_left_comm,flow_advance V]
    congr 1
    change (∑ u : SpinAddress S, _) = ∑ u : SpinAddress S, _
    apply Finset.sum_congr rfl
    intro u _
    unfold terminalPayoff
    rw [fieldAlong_after _ _ H.original.schedule.1 S u x y _ (H.original.level d).property.2]
    rfl
  | @fork d S U ihS ihU =>
    simp only [nativeTreeLogWeight]
    rw [ihS _ y.1 _ (view_left V),ihU _ y.2 _ (view_right V)]
    change _ = (∑ u : SpinAddress S ⊕ SpinAddress U, _) + _
    rw [Fintype.sum_sum_type,← flow_fork V,add_add_add_comm]
    rfl

private theorem address_integral (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hc : ∀ i, Monotone (R.clock i))
    {k} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H)
    (hf : ∀ i, Integrable (vertexPotentialPath D R H z i) (freeMeasure D)) :
    let T := H.skeleton
    let f := vertexPotentialPath D R H z
    (∫ a, f a.1 a.2 ∂addressMeasure D T) =
      ∑ i, (vertexCharge D T i * f i (T.level i) + ∫ r in Ioo (T.level (T.parent i))
        (T.level i), f i r ∂freeMeasure D) := by
  let f := vertexPotentialPath D R H z
  let F := fun (a : TreeAddress H.vertices) => f a.1 a.2
  let T := H.skeleton
  have hm : Measurable F := measurable_rowPotential_apply (fun i => (hc i).measurable)
    measurable_const measurable_snd ((measurable_sourceAddressField (fun i => (hc i).measurable) H).comp
      (measurable_id.prodMk measurable_const))
  let ν := fun i => (freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))
  have hmap (i) : Measurable (Prod.mk i : Level → TreeAddress H.vertices) :=
    measurable_const.prodMk measurable_id
  have hi (i) : Integrable F ((ν i).map (Prod.mk i)) :=
    (integrable_map_measure hm.aestronglyMeasurable (hmap i).aemeasurable).mpr
      (hf i).integrableOn
  have hd (i) : Integrable F (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i)) :=
    (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  dsimp only
  unfold addressMeasure
  rw [integral_finsetSum_measure (fun i _ => (hd i).add_measure (hi i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add_measure (hd i) (hi i), integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (vertexCharge_nonnegative D T i), smul_eq_mul,
    integral_map (hmap i).aemeasurable hm.aestronglyMeasurable]

private theorem charge_identity (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hc : ∀ i, Monotone (R.clock i))
    (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    {k} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H)
    (hf : ∀ i, Integrable (vertexPotentialPath D R H z i) (freeMeasure D)) :
    D.s * rowPotential R z.1 0 0 + nativeTreeLogWeight R H.original.level H.original.tree (z.1,0) z.2 =
      addressedLogWeightV4 D R H z := by
  let G := H.original
  let T := H.skeleton
  let f := vertexPotentialPath D R H z
  let P := fun i t => actionPrimitive D (f i) t
  let X := fun i => f i (T.level i)
  let E := fun l => rowEnergy R z.1 (fieldAlong R G.level G.tree (G.labels l) 0 z.2 1)
    (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (G.labels l) z.2)
  have hv : SubtreeView H R z G.tree 0 z.2 [] := by
    refine ⟨fun _ => rfl, fun l _ => ⟨G.labels l,rfl,fun _ _ => rfl⟩⟩
  have hh := tree_weight_flow D R hμ hs H z hf G.tree 0 z.2 [] hv
  dsimp only at hh
  have hpar (i) : f i (T.level (T.parent i)) = X (T.parent i) := by
    dsimp only [X,f,vertexPotentialPath]
    simp only [address_field_label]
    congr 1
    exact vertex_fields_agree H R z _ _ _
      (ancestry_trans' (ancestry_parent' _ i) (exists_label_below T i).choose_spec)
      (exists_label_below T (T.parent i)).choose_spec
  have ht (l : Fin k) : terminalPayoff R z.1 G.level G.tree 0 z.2 (G.labels l) =
      E l - X (T.terminal l) := by
    change E l - rowPotential R z.1 1 (fieldAlong R G.level G.tree (G.labels l) 0 z.2 1) = E l - _
    apply congrArg (E l - ·)
    change rowPotential R z.1 1 _ = rowPotential R z.1 (T.level (T.terminal l))
      (sourceAddressField R H (T.terminal l,T.level (T.terminal l)) z)
    rw [T.ends,address_field_label]
    congr 1
    have ht := vertex_fields_agree H R z (T.terminal l) l (edgeLabel H.skeleton (T.terminal l))
      (ancestry_refl' _ _) (exists_label_below T (T.terminal l)).choose_spec
    simpa only [G,show H.skeleton.level (T.terminal l) = 1 from T.ends l] using ht
  have hpay : (∑ u : SpinAddress G.tree, terminalPayoff R z.1 G.level G.tree 0 z.2 u) =
      (∑ l, E l) - ∑ l, X (T.terminal l) := by
    rw [← G.labels.sum_comp,Finset.sum_congr rfl (fun l _ => ht l), Finset.sum_sub_distrib]
  have hflow : remainingFlow H (edgePrimitive D R H z) [] (G.level G.depth) =
      ∑ i, (P i (T.level i) - P i (T.level (T.parent i))) := by
    unfold remainingFlow
    rw [G.schedule.2.2]
    apply Finset.sum_congr rfl
    intro i _
    have hp := ancestry_level (ancestry_parent' T i)
    have h0 : (0 : Level) ≤ T.level (T.parent i) := (T.level _).property.1
    have h1 : T.level i ≤ 1 := (T.level i).property.2
    simp only [List.nil_prefix,ite_true]
    change P i (max (T.level (T.parent i)) (min (T.level i) 1)) -
      P i (max (T.level (T.parent i)) (min (T.level i) 0)) = _
    rw [min_eq_left h1,min_eq_right (h0.trans hp),max_eq_left h0,max_eq_right hp]
  have h0 : X 0 = rowPotential R z.1 0 0 := by
    change rowPotential R z.1 (T.level 0) (sourceAddressField R H (0,T.level 0) z) = _
    rw [T.rootLevel,sourceAddressField_zero]
  have hcharge := primitive_charge_sum D T f hf hpar
  have hI := address_integral D R hc H z hf
  change nativeTreeLogWeight R G.level G.tree (z.1,0) z.2 =
    (∑ u, terminalPayoff R _ _ _ _ _ u) + remainingFlow H _ [] (G.level G.depth) at hh
  rw [hpay,hflow] at hh
  change D.s * rowPotential R z.1 0 0 +
    nativeTreeLogWeight R G.level G.tree (z.1,0) z.2 =
    ∑ l, E l - (∫ a, f a.1 a.2 ∂addressMeasure D T)
  rw [hI, ← h0,hh]
  linarith only [hcharge]

private theorem recursiveLogs_eq {m d : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy d) (g : Couplings m) (x : Fin m → ℝ) (z : RowRecords m T) :
    nativeTreeLogWeight R q T (g,x) z = continuationLogDensity R g q T x z := by
  induction T generalizing x with
  | leaf => rfl
  | advance U ih => exact congrArg₂ (· + ·) rfl (ih _ _)
  | fork U V ihU ihV => exact congrArg₂ (· + ·) (ihU _ _) (ihV _ _)

theorem addressedPotential_integrableV4 (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hc : ∀ i, Monotone (R.clock i)) (hμ : R.μ = D.profile.val)
    {k} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H) :
    Integrable (fun a => rowPotential R z.1 a.2 (sourceAddressField R H a z)) (addressMeasure D H.skeleton) := by
  let T := H.skeleton
  let F := fun a : TreeAddress H.vertices => rowPotential R z.1 a.2 (sourceAddressField R H a z)
  have hm : Measurable F := measurable_rowPotential_apply (fun i => (hc i).measurable) measurable_const
    measurable_snd ((measurable_sourceAddressField (fun i => (hc i).measurable) H).comp
      (measurable_id.prodMk measurable_const))
  have hf := vertexPotentialPath_integrable D R hc hμ H z
  let ν := fun i => (freeMeasure D).restrict (Ioo (T.level (T.parent i)) (T.level i))
  have hmap (i) : Measurable (Prod.mk i : Level → TreeAddress H.vertices) := measurable_const.prodMk measurable_id
  have hi (i) : Integrable F ((ν i).map (Prod.mk i)) :=
    (integrable_map_measure hm.aestronglyMeasurable (hmap i).aemeasurable).mpr (hf i).integrableOn
  have hd (i) : Integrable F (ENNReal.ofReal (vertexCharge D T i) • Measure.dirac (i,T.level i)) :=
    (integrable_dirac (by exact enorm_lt_top)).smul_measure ENNReal.ofReal_ne_top
  exact (integrable_finsetSum_measure.mpr (fun i _ => (hd i).add_measure (hi i)))

@[no_expose] def RecursiveAddressIdentityV4 (D : Trial) (R : CascadeRow ((D.N-1)+2))
    {k} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H) : Prop := by
  exact R.s * rowPotential R z.1 0 0 + continuationLogDensity R z.1 H.original.level H.original.tree 0 z.2 =
    addressedLogWeightV4 D R H z

theorem recursiveLog_eq_addressedV4 (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hc : ∀ i, Monotone (R.clock i)) (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    {k} (H : HistoryTree k) (z : RowRecord ((D.N-1)+2) k H) : RecursiveAddressIdentityV4 D R H z := by
  unfold RecursiveAddressIdentityV4
  rw [← recursiveLogs_eq,hs]
  exact charge_identity D R hc hμ hs H z (vertexPotentialPath_integrable D R hc hμ H z)

end SKUpper.Marked.AddressedLikelihood
