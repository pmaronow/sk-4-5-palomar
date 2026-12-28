module
public import URankRetained
public import UCapAnchor
public import UNativeLongKeep
import all UFineDensity
import all LowBands
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativeFollowup
open scoped ENNReal Classical BigOperators

namespace SKSharp.UpperFlank
noncomputable section

open private fineRankImage_apply from UFineDensity
open private bandBorel bandMass from LowBands

def capBlockWidth (O : Trial) : ℝ := rankWidth (radius O.N) (O.ρ/hardStart O.N)

def capAssigned (O : Trial) (j : ℕ) : ℝ :=
  canonicalFreeRank O (((j:ℝ)+1)*capBlockWidth O)

def capSuffixRanks (O D : Trial) (i j : ℕ) : Set ℝ :=
  let H := capBlockWidth O
  let A := O.ρ/hardStart O.N
  (freeQuantile D ⁻¹' cdfBand D i) ∩
    {x | Cap.index H x = j ∧
      capAssigned O j < Cap.line (canonicalFreeRank O) H (rankCut A) (rankSlope (radius O.N) A) x}

def capSuffixCount (O D : Trial) (i : ℕ) : ℕ :=
  ⌊2*bandValue D.s i/capBlockWidth O⌋₊+1

def capSuffixLaw (O D : Trial) (i : ℕ) (j : Fin (capSuffixCount O D i)) : Measure Level :=
  rankImage D (capSuffixRanks O D i j.val)

def capBandLaw (O D : Trial) (i : ℕ) : Measure Level :=
  ∑ j : Fin (capSuffixCount O D i), capSuffixLaw O D i j

def topBandLaw (D : Trial) (i : ℕ) (top A : ℝ) : Measure Level :=
  (freeMeasure D).restrict (cdfBand D i ∩ {q : Level | top < (q:ℝ)+A^(-(13/25:ℝ))})

theorem capSuffixRanks_measurable (O D : Trial) (i j : ℕ) : MeasurableSet (capSuffixRanks O D i j) := by
  let H := capBlockWidth O
  let A := O.ρ/hardStart O.N
  have hQ : Measurable (canonicalFreeRank O) := (leftRankMono O).measurable
  have hi : Measurable (Cap.index H) := Nat.measurable_floor.comp (measurable_id.div_const _)
  have hCast : Measurable (fun n : ℕ => (n:ℝ)) := Measurable.of_discrete
  have hs : Measurable (Cap.start H) := (hCast.comp hi).mul_const _
  have ht : Measurable (Cap.stop H) := hs.add_const _
  have hr : Measurable (Cap.rate H (rankCut A) (rankSlope (radius O.N) A)) :=
    measurable_const.div ((measurable_const.add ht).sqrt)
  have hl : Measurable (Cap.line (canonicalFreeRank O) H (rankCut A) (rankSlope (radius O.N) A)) :=
    hQ.add (hr.mul (measurable_id.sub hs))
  exact ((parisiFreeQuantile_measurable D.profile.val D.s) (bandBorel D i)).inter
    ((measurableSet_eq_fun hi measurable_const).inter (measurableSet_lt measurable_const hl))

theorem capSuffixRanks_disjoint (O D : Trial) (i : ℕ) :
    Pairwise (fun j k => Disjoint (capSuffixRanks O D i j) (capSuffixRanks O D i k)) :=
  fun _ _ h => disjoint_left.mpr (fun _ hj hk => h (hj.2.1.symm.trans hk.2.1))

theorem capBandLaw_eq_rankImage (O D : Trial) (i : ℕ) :
    capBandLaw O D i = rankImage D (⋃ j : Fin (capSuffixCount O D i), capSuffixRanks O D i j.val) := by
  ext U hU
  let Q := freeQuantile D
  let S := Ioo (0:ℝ) (1-D.s)
  let P := fun j : Fin (capSuffixCount O D i) => Q ⁻¹' U ∩ capSuffixRanks O D i j.val ∩ S
  have hSet : Q ⁻¹' U ∩ (⋃ j : Fin (capSuffixCount O D i), capSuffixRanks O D i j.val) ∩ S = ⋃ j, P j := by
    ext x
    simp only [P,mem_inter_iff,mem_iUnion]
    aesop
  have hP (j : Fin (capSuffixCount O D i)) : MeasurableSet (P j) :=
    (((parisiFreeQuantile_measurable D.profile.val D.s) hU).inter
      (capSuffixRanks_measurable O D i j.val)).inter measurableSet_Ioo
  have hDisp : Pairwise (fun j k => Disjoint (P j) (P k)) := fun j k h =>
    (capSuffixRanks_disjoint O D i (fun he => h (Fin.ext he))).mono
      (inter_subset_left.trans inter_subset_right) (inter_subset_left.trans inter_subset_right)
  unfold capBandLaw
  rw [Measure.finsetSum_apply _ _ U,fineRankImage_apply D _ hU]
  simp_rw [capSuffixLaw,fineRankImage_apply D _ hU]
  change (∑ j, volume (P j)) = volume (Q ⁻¹' U ∩ _ ∩ S)
  rw [hSet,measure_iUnion hDisp hP,tsum_fintype]

theorem capBandLaw_le_band (O D : Trial) (i : ℕ) :
    capBandLaw O D i ≤ (freeMeasure D).restrict (cdfBand D i) := by
  rw [capBandLaw_eq_rankImage]
  apply Measure.le_iff.mpr
  intro U hU
  have hMap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hQ : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  rw [fineRankImage_apply D _ hU,Measure.restrict_apply hU,
    ← hMap,
    Measure.map_apply hQ (hU.inter (bandBorel D i)),
    freeRanks,Measure.restrict_apply (hQ (hU.inter (bandBorel D i)))]
  apply measure_mono
  rintro x ⟨⟨hx,hj⟩,hxOpen⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hj
  exact ⟨⟨hx,hj.1⟩,hxOpen⟩

theorem capSuffixLaw_le_band (O D : Trial) (i : ℕ) (j : Fin (capSuffixCount O D i)) :
    capSuffixLaw O D i j ≤ (freeMeasure D).restrict (cdfBand D i) := by
  apply le_trans _ (capBandLaw_le_band O D i)
  unfold capBandLaw
  exact Finset.single_le_sum (fun j _ => bot_le : ∀ j ∈ Finset.univ, 0 ≤ capSuffixLaw O D i j)
    (Finset.mem_univ j)

theorem capSuffixCount_le (O D : Trial) (i : ℕ) (hH : 0 < capBlockWidth O) :
    (capSuffixCount O D i:ℝ) ≤ 1+2*bandValue D.s i/capBlockWidth O := by
  unfold capSuffixCount
  rw [Nat.cast_add,Nat.cast_one,add_comm (1:ℝ)]
  exact add_le_add_left (Nat.floor_le (div_nonneg (by positivity [Geometry.bandValue_pos D i]) hH.le)) _

private theorem rank_below_twice_band (D : Trial) (i : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 0 (1-D.s)) (hBand : freeQuantile D x ∈ cdfBand D i) :
    x ≤ 2*bandValue D.s i := by
  have hL := parisiFreeQuantile_printed_cumulative D.profile.val D.s
    ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ hx
  change D.s+x ≤ cdf D (freeQuantile D x) at hL
  have hU : cdf D (freeQuantile D x) ≤ 2*bandValue D.s i := by
    rcases hBand.2.2 with h | ⟨h,he⟩
    · exact h.le
    · rw [he]; exact h.le
  linarith only [hL,hU,D.floorRange.1]

theorem earlyBaseBand_complement (O D : Trial) (i : ℕ) (top A far : ℝ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (hH : 0 < capBlockWidth O) :
    (freeMeasure D).restrict (hardNear D i far) ≤
      baseBand O D top A i + topBandLaw D i top A + capBandLaw O D i := by
  let Q := freeQuantile D
  let S := Ioo (0:ℝ) (1-D.s)
  let B := cdfBand D i
  let F := ⋃ j, fineLineRanks O (bandValue D.s i) j
  let C := ⋃ j : Fin (capSuffixCount O D i), capSuffixRanks O D i j.val
  let U := closedBand D top A (bandValue D.s i)
  let T := {q : Level | top < (q:ℝ)+A^(-(13/25:ℝ))}
  let H := hardNear D i far
  have hM : (freeRanks D.s).map Q = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hQ : Measurable Q := parisiFreeQuantile_measurable D.profile.val D.s
  have hCdf := mass.2.2.2.1
  have hB : MeasurableSet B := bandBorel D i
  have hU : MeasurableSet U := (closedBand_closed hCdf).measurableSet
  have hT : MeasurableSet T := measurableSet_lt measurable_const (measurable_subtype_coe.add_const _)
  have hHset : MeasurableSet H := hardNear_measurable clock i far
  have hFree (E : Set Level) (hE : MeasurableSet E) :
      freeMeasure D E = volume (Q ⁻¹' E ∩ S) := by
    rw [← hM,Measure.map_apply hQ hE,freeRanks,Measure.restrict_apply (hQ hE)]
  apply Measure.le_iff.mpr
  intro X hX
  rw [Measure.add_apply,Measure.add_apply,Measure.restrict_apply hX,hFree _ (hX.inter hHset),
    capBandLaw_eq_rankImage,fineRankImage_apply D _ hX]
  unfold baseBand topBandLaw fineMeasure
  rw [Measure.restrict_apply hX,Measure.restrict_apply hX,hFree _ (hX.inter (hB.inter hT)),
    fineRankImage_apply D _ (hX.inter (hB.inter hU))]
  apply le_trans (measure_mono (show Q ⁻¹' (X ∩ H) ∩ S ⊆
    ((Q ⁻¹' (X ∩ (B ∩ U)) ∩ F ∩ S) ∪ (Q ⁻¹' (X ∩ (B ∩ T)) ∩ S)) ∪ (Q ⁻¹' X ∩ C ∩ S) from ?_))
    ((measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _))
  intro x hx
  have hxX : Q x ∈ X := hx.1.1
  have hxB : Q x ∈ B := hx.1.2.1
  have hxV : x ≤ 2*bandValue D.s i := rank_below_twice_band D i hx.2 hxB
  let j := Cap.index (capBlockWidth O) x
  have hEq : capAssigned O j = canonicalFreeRank O (Cap.stop (capBlockWidth O) x) := by
    unfold capAssigned j Cap.stop Cap.start
    congr 1
    ring
  by_cases hCap : Q x ∈ T
  · exact Or.inl (Or.inr ⟨⟨hxX,hxB,hCap⟩,hx.2⟩)
  have hxU : Q x ∈ U := by
    have hu : cdf D (Q x) ≤ 2*bandValue D.s i := by
      rcases hxB.2.2 with h | ⟨h,he⟩
      · exact h.le
      · rw [he]; exact h.le
    have h : (Q x:ℝ)+A^(-(13/25:ℝ)) ≤ top := le_of_not_gt (show ¬top < (Q x:ℝ)+A^(-(13/25:ℝ)) from hCap)
    exact ⟨⟨hxB.2.1,hu⟩,h⟩
  by_cases hline : Cap.line (canonicalFreeRank O) (capBlockWidth O)
      (rankCut (O.ρ/hardStart O.N)) (rankSlope (radius O.N) (O.ρ/hardStart O.N)) x ≤ capAssigned O j
  · have hxF : x ∈ F := mem_iUnion.mpr ⟨j,⟨⟨hx.2.1.le,hxV⟩,rfl,hline.trans_eq hEq⟩⟩
    exact Or.inl (Or.inl ⟨⟨⟨hxX,hxB,hxU⟩,hxF⟩,hx.2⟩)
  · have hj : j < capSuffixCount O D i := Nat.lt_succ_of_le
      (Nat.floor_mono (div_le_div_of_nonneg_right hxV hH.le))
    exact Or.inr ⟨⟨hxX,mem_iUnion.mpr ⟨⟨j,hj⟩,hxB,rfl,lt_of_not_ge hline⟩⟩,hx.2⟩

theorem earlyBaseBand_complement_on_near (O D : Trial) (i : ℕ) (top A far : ℝ)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (hH : 0 < capBlockWidth O) :
    (freeMeasure D).restrict (hardNear D i far) ≤
      (baseBand O D top A i).restrict (hardNear D i far)+topBandLaw D i top A+capBandLaw O D i := by
  let S := hardNear D i far
  have hS : MeasurableSet S := hardNear_measurable clock i far
  have h : ((freeMeasure D).restrict S).restrict S ≤
      (baseBand O D top A i+topBandLaw D i top A+capBandLaw O D i).restrict S :=
    Measure.restrict_mono le_rfl (earlyBaseBand_complement O D i top A far clock mass hH)
  rw [Measure.restrict_restrict hS,inter_self,Measure.restrict_add,Measure.restrict_add] at h
  exact h.trans (add_le_add (add_le_add le_rfl Measure.restrict_le_self) Measure.restrict_le_self)

end
end SKSharp.UpperFlank
