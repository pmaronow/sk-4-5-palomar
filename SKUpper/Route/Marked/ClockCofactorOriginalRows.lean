module
public import SKUpper.Route.Marked.ClockObservedContactScore
public import SKUpper.Route.Marked.ClockOccurrenceLabels
public import SKUpper.Route.Marked.ClockOccurrenceIntegrals
public import SKUpper.Route.Marked.NativeClockContacts
public import SKUpper.Route.Marked.ConditionalFeatureMaps
import all SKUpper.W.K_III_1_1_2ccaf4d729a5.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set MeasureTheory FourPapersCommon FiniteTerminalGenealogy QuantitativePaper QuantitativeFollowup
open SKUpper.Marked SKUpper.Marked.FiveScore SKUpper.Marked.ClockRetained SpinGlass.AT
open scoped BigOperators Classical

namespace SKUpper.Route.MarkedHeat

open private measurable_sourceAddressField from SKUpper.W.K_III_1_1_2ccaf4d729a5.Main

set_option maxHeartbeats 3400000
set_option backward.isDefEq.respectTransparency false

theorem clockObservedContactScore_eq_originalPhysical (D : Trial) {k : ℕ} (H : HistoryTree k)
    (R₀ : CascadeRow ((D.N-1)+2)) (hμ : R₀.μ = D.profile.val) (hs : R₀.s = D.s) (j : ℕ)
    (hr : AdmissibleRow ((sourceMesh H.original).row R₀ j)) (color : Fin 2) (α : ℝ)
    (z : RowRecord ((D.N-1)+2) k H) :
    let M := sourceMesh H.original
    let R := M.row R₀ j
    let E := roundedTrialV5 D M j
    let C := sourceClockRefinement H.original j
    let G := C.refine H.original
    let xs := finiteCascadeVertexCharges (fun p => Paper.parisiCDF R.μ (G.level (p+1))) R.s G.tree
    let v (p : Fin xs.length) := xs[p.val].2
    clockObservedContactScore D R G color α (z.1,
      (fun i => spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) z.2),
      (fun p => sourceAddressField R H (C.vertexAddress H H.original.tree [] (v p)) z)) =
        α * (D.s + fivePhysicalContacts E H.skeleton (clockRecordContacts D R H color z)) := by
  intro M R E C G xs v
  let T := H.skeleton
  let F := sourceProbeFeature D color
  let L := Fin (observationLeaves G.tree).length
  let I := Fin xs.length
  let A := TreeAddress H.vertices
  let e : L ≃ Fin k := clockOccurrenceLabel G
  let t (i : L) := observationLeafVertex G.tree (observationLeaves G.tree)[i.val]
  let τ (i : Fin k) : A := (T.terminal i,1)
  let f (i : Fin k) := F (spinAt (E := VectorBrownianSample ((D.N-1)+2)) (H.original.labels i) z.2)
  let c (p : I) := xs[p.val].1
  let a (w : FiniteCascadeRecordVertex G.tree) := C.vertexAddress H H.original.tree [] w
  let A₀ (w : FiniteCascadeRecordVertex G.tree) := clockAddressNormalize T (a w)
  let b (p : I) := A₀ (v p)
  let x (a : A) := sourceAddressField R H a z
  let m (a : A) := sourceConditionalMean R z.1 a.2 (x a) F
  let J (a : A) (r : Level) := sourceFutureSquare R z.1 a.2 r (x a) F
  let q (p : I) := G.level (v p).depth
  let mean (p : I) := sourceConditionalMean R z.1 (q p) (x (a (v p))) F
  let pair (p : I) (r : Level) := sourceFutureSquare R z.1 (q p) r (x (a (v p))) F
  let w (u v : FiniteCascadeRecordVertex G.tree) := α * extendedMean D (G.level (finiteCascadeCommonPathDepth G.tree u v))
  let B := clockRecordContacts D R H color z
  let ν := addressMeasure E T
  let κ := parisiFreeMeasure R.μ R.s
  have hfloor : R.s = D.s := hs
  have hprofile : R.μ = E.profile.val := by
    change R₀.μ.map (M.round j) = D.profile.val.map (M.round j)
    rw [hμ]
  have hfree : κ = freeMeasure E := congrArg₂ parisiFreeMeasure hprofile hfloor
  have hterminal (i : L) : A₀ (t i) = τ (e i) := by
    have h := clockOccurrenceLabel_reads G i
    have hh := C.vertexAddress_leaf H (e i)
    change a (observationLeafVertex G.tree (G.labels (e i))) = τ (e i) at hh
    rw [h] at hh
    change clockAddressNormalize T (a (t i)) = τ (e i)
    rw [hh]
    exact clockAddressNormalize_of_legal T _ (Or.inl (T.ends _).symm)
  have htime (p : I) : (b p).2 = q p := by
    obtain ⟨_,_,_,h⟩ := C.vertexAddress_on_descendant H (v p) (clockVertexLabel G (v p))
      (clockVertexLabel_carries G (v p))
    change (a (v p)).2 = q p at h
    change (clockAddressNormalize T (a (v p))).2 = q p
    by_cases he : (a (v p)).2 = T.level (T.parent (a (v p)).1) <;> simpa [clockAddressNormalize,he] using h
  have hfield (p : I) : x (b p) = x (a (v p)) :=
    sourceAddressField_normalize R H z (a (v p))
  have hmean (p : I) : mean p = m (b p) := by
    dsimp only [mean,m]
    rw [htime,hfield]
  have hpair (p : I) (r : Level) : pair p r = J (b p) r := by
    dsimp only [pair,J]
    rw [htime,hfield]
  have hmeet (u v : FiniteCascadeRecordVertex G.tree) :
      w u v = α * extendedMean D (addressMeet T (A₀ u) (A₀ v)) := by
    exact congrArg (fun r => α * extendedMean D r) (C.vertexAddress_normalized_commonLevel H u v)
  have hMap : (clockOccurrenceMeasure xs).map b = ν :=
    sourceClockRefinement_occurrenceMeasure_map D H R₀ hμ hs j hr z
  have hn : ∀ p : I, 0 ≤ c p := finiteClockOccurrenceWeights_nonneg R hr G
  have hx : Measurable x :=
    (measurable_sourceAddressField (R := R) (fun j => (hr.2.2.2 j).2.1.measurable) H).comp
      (measurable_id.prodMk measurable_const)
  have hm : Measurable m := measurable_conditionalMean_at R hr F
    (fun _ : A => z.1) Prod.snd x measurable_const measurable_snd hx
  have hw : Measurable (fun a : A × A => extendedMean D (addressMeet T a.1 a.2)) :=
    (measurable_extendedMean D).comp (measurable_addressMeetV4 T)
  have hj : Measurable (fun a : A × Level => J a.1 a.2) :=
    measurable_futureSquare_at R hr F (fun _ : A × Level => z.1) (fun a => a.1.2) Prod.snd (x ∘ Prod.fst)
      measurable_const measurable_fst.snd measurable_snd (hx.comp measurable_fst)

  have oldPair :
      (∑ i : L, ∑ l : L, if i = l then 0 else f (e i)*f (e l)*w (t i) (t l)) =
        α * (∑ i : Fin k, ∑ l : Fin k, if i = l then 0 else B.oldPair i l) := by
    rw [Finset.mul_sum,← e.sum_comp (fun i : Fin k => α * (∑ l : Fin k, if i = l then 0 else B.oldPair i l))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,← e.sum_comp (fun l : Fin k => α * (if e i = l then 0 else B.oldPair (e i) l))]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : i = l
    · simp [h]
    · rw [ite_eq_right h,ite_eq_right (fun h' => h (e.injective h')),hmeet,hterminal,hterminal]
      change f (e i) * f (e l) * (α * extendedMean D (addressMeet T (τ (e i)) (τ (e l)))) =
        α * (f (e i) * f (e l) * extendedMean D (addressMeet T (τ (e i)) (τ (e l))))
      ring

  have oldFresh : (∑ i : L, ∑ p : I, f (e i)*(c p*mean p)*w (t i) (v p)) =
      α * (∑ i : Fin k, ∫ a, B.oldFresh i a ∂ν) := by
    rw [Finset.mul_sum,← e.sum_comp (fun i : Fin k => α * ∫ a, B.oldFresh i a ∂ν)]
    apply Finset.sum_congr rfl
    intro i _
    have hF : Measurable (B.oldFresh (e i)) :=
      (hm.const_mul _).mul (hw.comp (measurable_const.prodMk measurable_id))
    rw [← clockOccurrenceSum_eq_integral xs hn b ν hMap (B.oldFresh (e i)) hF,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [hmeet,hterminal,hmean]
    change f (e i) * (c p * m (b p)) * (α * extendedMean D (addressMeet T (τ (e i)) (b p))) =
      α * (c p * (f (e i) * m (b p) * extendedMean D (addressMeet T (τ (e i)) (b p))))
    ring

  have separate : (∑ p : I, ∑ l : I, (c p*mean p)*(c l*mean l)*w (v p) (v l)) =
      α * (∫ a, B.separate a.1 a.2 ∂ν.prod ν) := by
    let F₀ : A × A → ℝ := fun a => B.separate a.1 a.2
    have hF : Measurable F₀ := ((hm.comp measurable_fst).mul (hm.comp measurable_snd)).mul hw
    change _ = α * (∫ a, F₀ a ∂ν.prod ν)
    rw [← clockOccurrenceDoubleSum_eq_integral xs hn b ν hMap F₀ hF,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [hmeet,hmean,hmean]
    change (c p * m (b p)) * (c l * m (b l)) * (α * extendedMean D (addressMeet T (b p) (b l))) =
      α * ((c p * c l) * (m (b p) * m (b l) * extendedMean D (addressMeet T (b p) (b l))))
    ring

  have same : (∑ p : I, c p*(Paper.parisiCDF R.μ (q p)*(α*extendedMean D (q p))*(mean p)^2)) =
      α * (∫ a, cdf E a.2 * B.same a ∂ν) := by
    let F₀ : A → ℝ := fun a => cdf E a.2 * B.same a
    have hcdf : Measurable (fun a : A => cdf E a.2) :=
      (Paper.parisiCDF_measurable E.profile.val).comp (measurable_subtype_coe.comp measurable_snd)
    have hF : Measurable F₀ := hcdf.mul ((hm.pow_const 2).mul ((measurable_extendedMean D).comp measurable_snd))
    change _ = α * (∫ a, F₀ a ∂ν)
    rw [← clockOccurrenceSum_eq_integral xs hn b ν hMap F₀ hF,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [hmean,← htime]
    change c p * (Paper.parisiCDF R.μ (b p).2 * (α * extendedMean D (b p).2) * m (b p)^2) =
      α * (c p * (Paper.parisiCDF E.profile.val (b p).2 * (m (b p)^2 * extendedMean D (b p).2)))
    rw [hprofile]
    ring

  have future :
      (∑ p : I, c p*(∫ r in Ioi (q p), pair p r*(α*extendedMean D r) ∂κ)) =
        α * (∫ a, (if a.1.2 < a.2 then B.future a.1 a.2 else 0) ∂ν.prod (freeMeasure E)) := by
    let F₀ : A × Level → ℝ := fun a => if a.1.2 < a.2 then B.future a.1 a.2 else 0
    have hF : Measurable F₀ := Measurable.ite (measurableSet_lt measurable_fst.snd measurable_snd)
      (hj.mul ((measurable_extendedMean D).comp measurable_snd)) measurable_const
    let : IsFiniteMeasure κ := parisiFreeMeasure_finite _ _
    have hProbe (σ : SourceSpin D) : ‖F σ‖ ≤ 1 := by
      simp [F,sourceProbeFeature,Real.norm_eq_abs]
    have hI (p : I) : Integrable (fun r => F₀ (b p,r)) κ := by
      refine Integrable.of_bound ((hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        1 (.of_forall fun r => ?_)
      change ‖if (b p).2 < r then J (b p) r * extendedMean D r else 0‖ ≤ 1
      by_cases ht : (b p).2 < r
      · have hJ : ‖J (b p) r‖ ≤ 1 :=
          norm_sourceFutureSquare_le_oneV4 R hr F hProbe z.1 ht.le (x (b p))
        have hW : ‖extendedMean D r‖ ≤ 1 := by
          rw [Real.norm_eq_abs,abs_of_nonneg (extendedMean_mem_unit D r).1]
          exact (extendedMean_mem_unit D r).2
        rw [ite_eq_left ht,norm_mul]
        exact (mul_le_mul hJ hW (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      · simp [ht]
    change _ = α * (∫ a, F₀ a ∂ν.prod (freeMeasure E))
    rw [← hfree,← clockOccurrenceLevelSum_eq_integral xs hn b ν hMap κ F₀ hF hI,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    have hi : (∫ r, F₀ (b p,r) ∂κ) = ∫ r in Ioi (b p).2, J (b p) r * extendedMean D r ∂κ := by
      change (∫ r, (Ioi (b p).2).indicator (fun r => J (b p) r * extendedMean D r) r ∂κ) = _
      exact integral_indicator measurableSet_Ioi
    rw [hi,htime p]
    have hα :
        (∫ r in Ioi (q p), pair p r * (α * extendedMean D r) ∂κ) =
          α * ∫ r in Ioi (q p), J (b p) r * extendedMean D r ∂κ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r => by
        change pair p r * (α * extendedMean D r) = α * (J (b p) r * extendedMean D r)
        rw [hpair]
        ring
    rw [hα]
    ring

  change α * R.s +
      ((∑ i : L, ∑ l : L, if i = l then 0 else f (e i)*f (e l)*w (t i) (t l)) -
        2*(∑ i : L, ∑ p : I, f (e i)*(c p*mean p)*w (t i) (v p)) +
        (∑ p : I, ∑ l : I, (c p*mean p)*(c l*mean l)*w (v p) (v l)) +
        (∑ p : I, c p*(Paper.parisiCDF R.μ (q p)*(α*extendedMean D (q p))*(mean p)^2)) +
        (∑ p : I, c p*(∫ r in Ioi (q p), pair p r*(α*extendedMean D r) ∂κ))) = _
  rw [hfloor,oldPair,oldFresh,separate,same,future]
  unfold fivePhysicalContacts
  change _ = α * (D.s + ((∑ i : Fin k, ∑ l : Fin k, if i = l then 0 else B.oldPair i l) -
        2 * (∑ i : Fin k, ∫ a, B.oldFresh i a ∂ν) +
        (∫ a, B.separate a.1 a.2 ∂ν.prod ν) +
        (∫ a, cdf E a.2 * B.same a ∂ν) +
        (∫ a, (if a.1.2 < a.2 then B.future a.1 a.2 else 0) ∂ν.prod (freeMeasure E))))
  ring

end SKUpper.Route.MarkedHeat
