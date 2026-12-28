module
public import SKUpper.Route.Marked.ClockSupportingChargePushforward
public import SKUpper.MarkedAdapters.NativeCanonicalGraftFieldsV4
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon QuantitativePaper FiniteTerminalGenealogy SKUpper.Marked
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SKUpper.Route.MarkedHeat

open private address_field_label edgeLabel exists_label_below ancestry_parent' ancestry_trans'
  vertex_fields_agree from SKUpper.W.K_III_1_1_2ccaf4d729a5.Main

theorem sourceAddressField_parentCut {m k : ℕ} (R : CascadeRow m) (H : HistoryTree k)
    (z : RowRecord m k H) (i : Fin (H.vertices+1)) :
    sourceAddressField R H (i,H.skeleton.level (H.skeleton.parent i)) z =
      sourceAddressField R H (H.skeleton.parent i,H.skeleton.level (H.skeleton.parent i)) z := by
  simp only [address_field_label]
  exact vertex_fields_agree H R z _ _ _
    (ancestry_trans' (ancestry_parent' _ i) (exists_label_below H.skeleton i).choose_spec)
    (exists_label_below H.skeleton (H.skeleton.parent i)).choose_spec

def clockAddressNormalize {v k : ℕ} (T : MarkedSkeleton v k) (a : TreeAddress v) : TreeAddress v :=
  if a.2 = T.level (T.parent a.1) then (T.parent a.1,a.2) else a

theorem clockAddressNormalize_lower {v k : ℕ} (T : MarkedSkeleton v k) (i : Fin (v+1)) :
    clockAddressNormalize T (i,T.level (T.parent i)) = (T.parent i,T.level (T.parent i)) := by
  simp [clockAddressNormalize]

theorem clockAddressNormalize_of_legal {v k : ℕ} (T : MarkedSkeleton v k)
    (a : TreeAddress v) (ha : legalAddress T a) : clockAddressNormalize T a = a := by
  by_cases h : a.2 = T.level (T.parent a.1)
  · rcases ha with ha|ha
    · have hroot : a.1 = 0 := by
        by_contra hn
        exact (T.parentEarlier a.1 hn).2.ne (h.symm.trans ha)
      exact Prod.ext (by rw [clockAddressNormalize,ite_eq_left h,hroot,T.rootParent]) (by simp [clockAddressNormalize,h])
    · exact (ha.1.ne h.symm).elim
  · exact ite_eq_right h

theorem clockAddressNormalize_legal {v k : ℕ} (T : MarkedSkeleton v k) (a : TreeAddress v)
    (hlo : T.level (T.parent a.1) ≤ a.2) (hhi : a.2 ≤ T.level a.1) :
    legalAddress T (clockAddressNormalize T a) := by
  by_cases h : a.2 = T.level (T.parent a.1)
  · rw [clockAddressNormalize,ite_eq_left h]
    exact Or.inl h
  · rw [clockAddressNormalize,ite_eq_right h]
    exact hhi.eq_or_lt.elim Or.inl (fun h' => Or.inr ⟨lt_of_le_of_ne hlo (Ne.symm h),h'⟩)

theorem clockAddressNormalize_measurable {v k : ℕ} (T : MarkedSkeleton v k) :
    Measurable (clockAddressNormalize T) :=
  Measurable.ite (measurableSet_eq_fun measurable_snd
    ((measurable_of_finite (T.level ∘ T.parent)).comp measurable_fst))
    (((measurable_of_finite T.parent).comp measurable_fst).prodMk measurable_snd) measurable_id

theorem sourceAddressField_normalize {m k : ℕ} (R : CascadeRow m) (H : HistoryTree k)
    (z : RowRecord m k H) (a : TreeAddress H.vertices) :
    sourceAddressField R H (clockAddressNormalize H.skeleton a) z = sourceAddressField R H a z := by
  rcases a with ⟨i,t⟩
  by_cases h : t = H.skeleton.level (H.skeleton.parent i)
  · subst t
    rw [clockAddressNormalize_lower,sourceAddressField_parentCut]
  · rw [clockAddressNormalize,ite_eq_right h]

private theorem measurableSet_legal_clock_address {v k : ℕ} (T : MarkedSkeleton v k) :
    MeasurableSet {a | legalAddress T a} := by
  have h₁ : Measurable (fun a : TreeAddress v => T.level a.1) :=
    (measurable_of_finite T.level).comp measurable_fst
  have h₀ : Measurable (fun a : TreeAddress v => T.level (T.parent a.1)) :=
    (measurable_of_finite (T.level ∘ T.parent)).comp measurable_fst
  exact (measurableSet_eq_fun measurable_snd h₁).union
    ((measurableSet_lt (measurable_subtype_coe.comp h₀) (measurable_subtype_coe.comp measurable_snd)).inter
      (measurableSet_lt (measurable_subtype_coe.comp measurable_snd) (measurable_subtype_coe.comp h₁)))

theorem addressMeasure_ae_legal_clock {v k : ℕ} (E : Trial) (T : MarkedSkeleton v k) :
    ∀ᵐ a ∂addressMeasure E T, legalAddress T a := by
  unfold addressMeasure
  rw [ae_finsetSum_measure_iff]
  intro i hi
  rw [ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff (measurableSet_legal_clock_address T)).mpr (Or.inl rfl)
  · have hm : Measurable (fun q : Level => (i,q)) := measurable_const.prodMk measurable_id
    rw [ae_map_iff hm.aemeasurable (measurableSet_legal_clock_address T)]
    filter_upwards [ae_restrict_mem (μ := freeMeasure E) (measurableSet_Ioo (α := Level))] with q hq
    exact Or.inr hq

theorem sourceClockRefinement_charges_eq_addressIntegral_bounded {m k : ℕ}
    (D : Trial) (H : HistoryTree k) (R : CascadeRow m) (hμ : R.μ = D.profile.val) (hs : R.s = D.s)
    (j : ℕ) (hr : AdmissibleRow ((sourceMesh H.original).row R j)) (z : RowRecord m k H)
    (F : TreeAddress H.vertices → ℝ) (hMeas : Measurable F) (B : ℝ) (hF : ∀ a, |F a| ≤ B) :
    let M := sourceMesh H.original
    let E := SKUpper.Marked.FiveScore.roundedTrialV5 D M j
    let C := sourceClockRefinement H.original j
    let G := C.refine H.original
    let Rj := M.row R j
    let a := fun p => Paper.parisiCDF Rj.μ (G.level (p+1))
    clockVertexSum (finiteCascadeVertexCharges a Rj.s G.tree)
      (fun w => F (clockAddressNormalize H.skeleton (C.vertexAddress H H.original.tree [] w))) =
      ∫ a, F a ∂addressMeasure E H.skeleton := by
  intro M E C G Rj a
  let F₀ := F ∘ clockAddressNormalize H.skeleton
  have hm : Measurable F₀ := hMeas.comp (clockAddressNormalize_measurable H.skeleton)
  have hf (i : Fin (H.vertices+1)) : Integrable (fun t => F₀ (i,t)) (freeMeasure E) := by
    let _ : IsFiniteMeasure (freeMeasure E) := QuantitativeFollowup.parisiFreeMeasure_finite _ _
    refine Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      B (.of_forall fun t => ?_)
    simpa only [Real.norm_eq_abs,F₀,Function.comp_apply] using hF (clockAddressNormalize H.skeleton (i,t))
  have hp (i : Fin (H.vertices+1)) :
      F₀ (i,H.skeleton.level (H.skeleton.parent i)) =
      F₀ (H.skeleton.parent i,H.skeleton.level (H.skeleton.parent i)) := by
    dsimp only [F₀,Function.comp_apply]
    rw [clockAddressNormalize_lower,clockAddressNormalize_of_legal H.skeleton _ (Or.inl rfl)]
  have h := sourceClockRefinement_charges_eq_addressIntegral D H R hμ hs j hr z F₀ hm hf hp
  refine h.trans (integral_congr_ae ?_)
  filter_upwards [addressMeasure_ae_legal_clock E H.skeleton] with a ha
  exact congrArg F (clockAddressNormalize_of_legal H.skeleton a ha)

end SKUpper.Route.MarkedHeat
