module
public import SKUpper.Route.TaggedTiedFourOldSeparate
import all SKUpper.Assemblies.III.RouteTiedTaggedSame
import all SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper
open scoped Classical BigOperators ENNReal

namespace SKUpper.Route

open TaggedEarlierV3
open private restrict_finset_sum from SKUpper.Assemblies.III.RouteEarlierFirstLaterRankLaw

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev tiedFourRankName {v : ℕ} (i : Fin (v+1)) (w : ℝ) : AddressChoice v :=
  Sum.inr (i,w)

private theorem tiedFourRankName_embedding {v : ℕ} (i : Fin (v+1)) :
    MeasurableEmbedding (tiedFourRankName i) := by
  let e : MeasurableEmbedding (Sum.inr : Fin (v+1) × ℝ → AddressChoice v) :=
    ⟨Sum.inr_injective,measurable_inr,fun _ hs => hs.inr_image⟩
  exact e.comp (measurableEmbedding_prodMk_left i)

theorem tiedFour_addressRankMeasure_restrict_rankFiber {D : Trial} {v k : ℕ}
    (T : MarkedSkeleton v k) (i : Fin (v+1)) (J : Set ℝ) (hJ : MeasurableSet J)
    (hLegal : ∀ w ∈ J, legalAddress T (i,freeQuantile D w)) :
    (addressRankMeasure D T).restrict ((fun w => Sum.inr (i,w)) '' J) =
      ((freeRanks D.s).restrict J).map (fun w => Sum.inr (i,w)) := by
  let f := fun i : Fin (v+1) => tiedFourRankName i
  let S := f i '' J
  have hS : MeasurableSet S := (tiedFourRankName_embedding i).measurableSet_image.mpr hJ
  have hPre (j : Fin (v+1)) : f j ⁻¹' S = if j = i then J else ∅ := by
    ext w
    by_cases e : j = i
    · subst j
      simp [S,f]
    · simp [S,f,e,Ne.symm e]
  have hout (j : Fin (v+1)) : (Sum.inl j : AddressChoice v) ∉ S := by
    rintro ⟨w,_,h⟩
    cases h
  change (addressRankMeasure D T).restrict S = _
  unfold addressRankMeasure
  rw [restrict_finset_sum]
  have component (j : Fin (v+1)) :
      (ENNReal.ofReal (((outgoingCount T j : ℝ)-1) * cdf D (T.level j)) •
          Measure.dirac (Sum.inl j : AddressChoice v) +
          ((freeRanks D.s).restrict {w | legalAddress T (j,freeQuantile D w)}).map (f j)).restrict S =
        if j = i then ((freeRanks D.s).restrict J).map (f i) else 0 := by
    rw [Measure.restrict_add,Measure.restrict_smul,restrict_dirac' hS,
      Measure.restrict_map (tiedFourRankName_embedding j).measurable hS,hPre]
    simp only [hout,ite_false,smul_zero,zero_add]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,Measure.restrict_restrict hJ]
      have hInt : J ∩ {w | legalAddress T (i,freeQuantile D w)} = J :=
        inter_eq_left.mpr hLegal
      rw [hInt]
    · simp [e]
  calc
    _ = ∑ j : Fin (v+1), if j = i then ((freeRanks D.s).restrict J).map (f i) else 0 :=
      Finset.sum_congr rfl fun j _ => component j
    _ = _ := by simp [f]

private theorem tiedFour_legal_after_tag {D : Trial} {p : Level} {k : ℕ}
    {H : HistoryTree k} {i : Fin (H.vertices+1)} {names : Fin 4 ↪ Fin k}
    (star : TiedFourOriginalStar H i p names) (l : Fin 4) (w : ℝ) (h : p < freeQuantile D w) :
    legalAddress H.skeleton (H.skeleton.terminal (names l),freeQuantile D w) := by
  change _ = H.skeleton.level (H.skeleton.terminal (names l)) ∨
    _ ∈ Ioo (H.skeleton.level (H.skeleton.parent (H.skeleton.terminal (names l))))
      (H.skeleton.level (H.skeleton.terminal (names l)))
  rw [star.parent l,star.level,H.skeleton.ends]
  rcases lt_or_eq_of_le (show freeQuantile D w ≤ (1 : Level) from
    (freeQuantile D w).property.2) with hi|hi
  · exact Or.inr ⟨h,hi⟩
  · exact Or.inl hi

theorem tiedFour_oldSpectators_separate_pricedRanks {D : Trial} {p : Level}
    (clock : VarianceClockGeometry D ∧ VarianceClockMassTransport D)
    (flow : PhysicalColumnScalarFlowProductStatement) (hN : 2 ≤ D.N)
    (hp : p ∈ physicalInterior) (A : protectedAppendsChoice D p p)
    (J K : Set ℝ) (hJ : MeasurableSet J) (hK : MeasurableSet K)
    (afterJ : ∀ w ∈ J, p < freeQuantile D w) (afterK : ∀ w ∈ K, p < freeQuantile D w)
    (ordered : ∀ w ∈ J, ∀ z ∈ K, freeQuantile D w ≤ freeQuantile D z) :
    let u : A.val.FirstChoice := .oldPair 2 3 (by decide)
    let U := u.apply A.val.first
    let a := U.after.skeleton.terminal (U.keep.spin 0)
    let b := U.after.skeleton.terminal (U.keep.spin 1)
    let q := varianceMap D p
    oldAndCurrentIntegral (D := D) U.after (fun v =>
      match v with
      | .separate r s =>
        (((fun w => Sum.inr (a,w)) '' J).indicator fun r =>
          (((fun z => Sum.inr (b,z)) '' K).indicator fun s =>
            taggedTieRawRead A u (.separate r s)) s) r
      | _ => 0) =
        ∫ w in J, ∫ z in K, scalarColumnTransition D 0 q (fun x =>
          tiedFourPairContinuation D q (varianceMap D (freeQuantile D w)) x *
          tiedFourPairContinuation D q (varianceMap D (freeQuantile D z)) x *
          scalarColumnGradient D q x ^ 2) 0 ∂freeRanks D.s ∂freeRanks D.s := by
  intro u U a b q
  let T := U.after.skeleton
  let t := U.keep.vertex (A.val.base.contraction.point [.advance]).1
  let names : Fin 4 ↪ Fin U.arity := ⟨U.keep.spin,U.keep.spin_injective⟩
  have star : TiedFourOriginalStar U.after t p names :=
    protectedTie_fourOriginalStar_afterOld hp A 2 3 (by decide)
  let ω := addressRankMeasure D T
  let I := tiedFourRankName a '' J
  let L := tiedFourRankName b '' K
  let F (r s : AddressChoice U.after.vertices) := taggedTieRawRead A u (.separate r s)
  have mI : MeasurableSet I := (tiedFourRankName_embedding a).measurableSet_image.mpr hJ
  have mL : MeasurableSet L := (tiedFourRankName_embedding b).measurableSet_image.mpr hK
  have iLaw : ω.restrict I = ((freeRanks D.s).restrict J).map (tiedFourRankName a) :=
    tiedFour_addressRankMeasure_restrict_rankFiber T a J hJ (fun w hw =>
      tiedFour_legal_after_tag star 0 w (afterJ w hw))
  have lLaw : ω.restrict L = ((freeRanks D.s).restrict K).map (tiedFourRankName b) :=
    tiedFour_addressRankMeasure_restrict_rankFiber T b K hK (fun w hw =>
      tiedFour_legal_after_tag star 1 w (afterK w hw))
  have unmask (r : AddressChoice U.after.vertices) :
      (∫ s, I.indicator (fun r => L.indicator (F r) s) r ∂ω) =
        I.indicator (fun r => ∫ s in L, F r s ∂ω) r := by
    by_cases hr : r ∈ I
    · simp only [indicator_of_mem hr,integral_indicator mL]
    · simp only [indicator_of_notMem hr,integral_zero]
  unfold oldAndCurrentIntegral
  simp only [dite_eq_ite,ite_self,Finset.sum_const_zero,integral_zero,mul_zero,sub_zero,zero_add,add_zero]
  change (∫ r, ∫ s, I.indicator (fun r => L.indicator (F r) s) r ∂ω ∂ω) = _
  simp_rw [unmask]
  rw [integral_indicator mI,iLaw,(tiedFourRankName_embedding a).integral_map]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hJ,
    ae_restrict_of_ae (s := J) (ae_restrict_mem (μ := volume)
      (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) (1-D.s))))] with w hw hw'
  rw [lLaw,(tiedFourRankName_embedding b).integral_map]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK,
    ae_restrict_of_ae (s := K) (ae_restrict_mem (μ := volume)
      (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) (1-D.s))))] with z hz hz'
  exact tiedFour_oldSpectators_separate_actualRanks clock flow hN hp A w z hw' hz'
    (afterJ w hw) (ordered w hw z hz)

end SKUpper.Route
