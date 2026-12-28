module
public import UActualClock
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open Set MeasureTheory SKUpper QuantitativeFollowup
open scoped ENNReal Function

namespace SKSharp
noncomputable section

def fineLineRanks (O : Trial) (v : ℝ) (j : ℕ) : Set ℝ :=
  let r := radius O.N
  let A := O.ρ/hardStart O.N
  let H := rankWidth r A
  let Q := canonicalFreeRank O
  {x ∈ Icc (0:ℝ) (2*v) | Cap.index H x = j ∧
    Cap.line Q H (rankCut A) (rankSlope r A) x ≤ Q (Cap.stop H x)}

theorem measurableSet_fineLineRanks (O : Trial) (v : ℝ) (j : ℕ) :
    MeasurableSet (fineLineRanks O v j) := by
  let r := radius O.N
  let A := O.ρ/hardStart O.N
  let H := rankWidth r A
  let Q := canonicalFreeRank O
  have hQ : Measurable Q := (leftRankMono O).measurable
  have hi : Measurable (Cap.index H) :=
    Nat.measurable_floor.comp (measurable_id.div measurable_const)
  have hCast : Measurable (fun n : ℕ => (n:ℝ)) := Measurable.of_discrete
  have hs : Measurable (Cap.start H) := (hCast.comp hi).mul measurable_const
  have ht : Measurable (Cap.stop H) := hs.add measurable_const
  have hr : Measurable (Cap.rate H (rankCut A) (rankSlope r A)) :=
    measurable_const.div ((measurable_const.add ht).sqrt)
  have hl : Measurable (Cap.line Q H (rankCut A) (rankSlope r A)) :=
    hQ.add (hr.mul (measurable_id.sub hs))
  exact measurableSet_Icc.inter ((measurableSet_eq_fun hi measurable_const).inter
    (measurableSet_le hl (hQ.comp ht)))

theorem fineLineRankSlope (O : Trial) (hN : 2 ≤ O.N)
    (hρ : hardStart O.N ≤ O.ρ) {v : ℝ} (j : ℕ)
    (hEarly : O.ρ/hardStart O.N ≤ (radius O.N)^(-(7/20:ℝ)))
    (hCut : rankCut (O.ρ/hardStart O.N) ≤ v)
    (hWidth : rankWidth (radius O.N) (O.ρ/hardStart O.N) ≤ v) :
    RankSlope (trialCenter O) (fineLineRanks O v j)
      ((O.ρ/hardStart O.N)^(-(51/50:ℝ))/(2*Real.sqrt v)) := by
  let r := radius O.N
  let A := O.ρ/hardStart O.N
  let H := rankWidth r A
  let Q := canonicalFreeRank O
  let τ := rankSlope r A
  let a := rankCut A
  let ε := rampWeight O.N
  have hA := (centerScales O hρ).1
  have hAr := zero_lt_one.trans_le hA
  have hH : 0 < H := mul_pos (radius_pos O.positiveSize) (Real.rpow_pos_of_pos hAr _)
  have ha : 0 < a := Real.rpow_pos_of_pos hAr _
  have hτ : 0 ≤ τ := (slopeRange hA r).1
  have hε := (centerScales O hρ).2.2
  have hεHalf : ε ≤ 1/2 := by
    have hn : (2:ℝ) ≤ O.N := by exact_mod_cast hN
    calc
      ε ≤ (2:ℝ)^(-(3:ℝ)) := Real.rpow_le_rpow_of_nonpos (by norm_num) hn (by norm_num)
      _ ≤ _ := by norm_num
  have hτE : τ = 2*A^(-(51/50:ℝ)) := ite_eq_left hEarly
  have hv : 0 < v := hH.trans_le hWidth
  intro x y hx hy hxy
  have hSame : Cap.index H x = Cap.index H y := hx.2.1.trans hy.2.1.symm
  have hRate := Cap.slope hH ha hτ hCut hWidth hx.1.1 hx.1.2
  have hPow : A^(-(51/50:ℝ))/Real.sqrt v ≤ Cap.rate H a τ x := by
    rw [hτE] at hRate ⊢
    exact (show A^(-(51/50:ℝ))/Real.sqrt v = (2*A^(-(51/50:ℝ)))/(2*Real.sqrt v) by ring).trans_le hRate
  have hCapY : Cap.capped Q H a τ y = Cap.line Q H a τ y := min_eq_left hy.2.2
  have hCapX : Cap.capped Q H a τ x ≤ Cap.line Q H a τ x := min_le_left _ _
  have hC : Cap.rate H a τ x*(y-x) ≤ Cap.capped Q H a τ y-Cap.capped Q H a τ x := by
    rw [hCapY]
    exact (Cap.lineSlope (u := a) (τ := τ) (leftRankMono O) hxy.le hSame).trans
      (sub_le_sub_left hCapX _)
  have hRate' : A^(-(51/50:ℝ))/(2*Real.sqrt v) ≤ (1-ε)*Cap.rate H a τ x := by
    have hεPos : 0 ≤ 1-ε := sub_nonneg.mpr hε.2
    calc
      _ = (1/2:ℝ)*(A^(-(51/50:ℝ))/Real.sqrt v) := by ring
      _ ≤ _ := mul_le_mul (by linarith only [hεHalf]) hPow (by positivity) hεPos
  change (A^(-(51/50:ℝ))/(2*Real.sqrt v))*(y-x) ≤
    Cap.center Q H a τ ε y-Cap.center Q H a τ ε x
  calc
    _ ≤ ((1-ε)*Cap.rate H a τ x)*(y-x) :=
      mul_le_mul_of_nonneg_right hRate' (sub_nonneg.mpr hxy.le)
    _ = (1-ε)*(Cap.rate H a τ x*(y-x)) := by ring
    _ ≤ _ := by
      unfold Cap.center
      have hP := mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr hε.2)
      have hR := mul_nonneg hε.1.le (sub_nonneg.mpr hxy.le)
      linarith only [hP,hR]

theorem fineLineDensity (O D : Trial) (hN : 2 ≤ O.N)
    (hρ : hardStart O.N ≤ O.ρ) {v : ℝ} (j : ℕ)
    (hEarly : O.ρ/hardStart O.N ≤ (radius O.N)^(-(7/20:ℝ)))
    (hCut : rankCut (O.ρ/hardStart O.N) ≤ v)
    (hWidth : rankWidth (radius O.N) (O.ρ/hardStart O.N) ≤ v)
    (hp : Penalized D (trialCenter O)) (J : Set Level) (hJ : MeasurableSet J)
    (hCarrier : rankImage D (fineLineRanks O v j) (Jᶜ) = 0) :
    rankImage D (fineLineRanks O v j) ≤
      ENNReal.ofReal (4*(O.ρ/hardStart O.N)^(51/50:ℝ)*Real.sqrt v) • levelLength.restrict J := by
  let A := O.ρ/hardStart O.N
  let κ := A^(-(51/50:ℝ))/(2*Real.sqrt v)
  have hA := (centerScales O hρ).1
  have hA₀ := zero_lt_one.trans_le hA
  have hCut₀ : 0 < rankCut A := Real.rpow_pos_of_pos hA₀ _
  have hv := hCut₀.trans_le hCut
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hh := rankSlopeDensity_of_deps
    (rankSlopeDensityAlmostEverywhereRankSlope_of_deps native.contact)
    rankSlopeDensityCanonicalRankDensity_of_deps
  have hd := hh D (trialCenter O) (fineLineRanks O v j) κ hp
    (measurableSet_fineLineRanks O v j) hκ (fineLineRankSlope O hN hρ j hEarly hCut hWidth)
    J hJ hCarrier _ le_rfl
  have he : 2/κ = 4*A^(51/50:ℝ)*Real.sqrt v := by
    dsimp [κ]
    rw [Real.rpow_neg hA₀.le]
    field_simp
    norm_num [A]
  rwa [he] at hd

def fineLineCarrier (O D : Trial) (j : ℕ) : Set Level :=
  let H := rankWidth (radius O.N) (O.ρ/hardStart O.N)
  Ico (freeQuantile D ((j:ℝ)*H)) (freeQuantile D (((j:ℝ)+1)*H))

private theorem fineRankImage_apply (D : Trial) (E : Set ℝ) {A : Set Level} (hA : MeasurableSet A) :
    rankImage D E A = volume (freeQuantile D ⁻¹' A ∩ E ∩ Ioo 0 (1-D.s)) := by
  have hQ : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
  unfold rankImage freeRanks
  rw [Measure.map_apply hQ hA, Measure.restrict_apply (hQ hA),
    Measure.restrict_apply' measurableSet_Ioo]

private theorem rankImage_le_freeMeasure (D : Trial) (E : Set ℝ) :
    rankImage D E ≤ freeMeasure D := by
  unfold rankImage
  exact (Measure.map_mono (Measure.restrict_le_self :
    (freeRanks D.s).restrict E ≤ freeRanks D.s) (parisiFreeQuantile_measurable D.profile.val D.s)).trans (by
    unfold freeRanks
    exact (parisiFreeQuantile_printed_open_map D.profile.val D.s).le)

theorem fineLine_carried (O D : Trial) (hρ : hardStart O.N ≤ O.ρ)
    (hp : Penalized D (trialCenter O)) (v : ℝ) (j : ℕ) :
    rankImage D (fineLineRanks O v j) (fineLineCarrier O D j)ᶜ = 0 := by
  let H := rankWidth (radius O.N) (O.ρ/hardStart O.N)
  let ℓ := freeQuantile D ((j:ℝ)*H)
  let u := freeQuantile D (((j:ℝ)+1)*H)
  let μ := rankImage D (fineLineRanks O v j)
  have hA : 0 < O.ρ/hardStart O.N := zero_lt_one.trans_le (centerScales O hρ).1
  have hH : 0 < H := mul_pos (radius_pos O.positiveSize) (Real.rpow_pos_of_pos hA _)
  have hm : Monotone (freeQuantile D) := leftRankMono D
  have hClosed : μ (Icc ℓ u)ᶜ = 0 := by
    change rankImage D (fineLineRanks O v j) (Icc ℓ u)ᶜ = 0
    rw [fineRankImage_apply D _ measurableSet_Icc.compl]
    apply measure_mono_null (t := (∅ : Set ℝ)) _ (measure_empty)
    intro x hx
    have h := Cap.bounds hH hx.1.2.1.1
    have hIndex : Cap.index H x = j := hx.1.2.2.1
    have h₁ : ℓ ≤ freeQuantile D x := hm (by simpa only [Cap.start,hIndex] using h.1)
    have h₂ : freeQuantile D x ≤ u := hm (by
      simpa only [add_mul, one_mul, Cap.stop, Cap.start, hIndex] using h.2.le)
    exact hx.1.1 ⟨h₁,h₂⟩
  have hAtom : μ {u} = 0 := le_antisymm
    ((rankImage_le_freeMeasure D _ {u}).trans (trialCenterAtomless O D hρ hp u).le) bot_le
  change μ (Ico ℓ u)ᶜ = 0
  refine measure_mono_null ?_ (measure_union_null hClosed hAtom)
  intro q hq
  by_cases hc : q ∈ Icc ℓ u
  · exact Or.inr (le_antisymm hc.2 (le_of_not_gt (fun h => hq ⟨hc.1,h⟩)))
  · exact Or.inl hc

private theorem fineLineCarrier_disjoint (O D : Trial) (hρ : hardStart O.N ≤ O.ρ) :
    Pairwise (Disjoint on fineLineCarrier O D) := by
  let H := rankWidth (radius O.N) (O.ρ/hardStart O.N)
  have hA : 0 < O.ρ/hardStart O.N := zero_lt_one.trans_le (centerScales O hρ).1
  have hH : 0 ≤ H := (mul_pos (radius_pos O.positiveSize) (Real.rpow_pos_of_pos hA _)).le
  have hm : Monotone (freeQuantile D) := leftRankMono D
  have hdir {i j : ℕ} (h : i < j) : Disjoint (fineLineCarrier O D i) (fineLineCarrier O D j) := by
    have hstep : (i:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
    have hd := hm (mul_le_mul_of_nonneg_right hstep hH)
    exact Set.disjoint_left.mpr fun _ hi hj => (not_lt.mpr (hd.trans hj.1)) hi.2
  intro i j h
  rcases lt_or_gt_of_ne h with hij | hji
  · exact hdir hij
  · exact (hdir hji).symm

theorem fineLineDensity_all (O D : Trial) (hN : 2 ≤ O.N)
    (hρ : hardStart O.N ≤ O.ρ) {v : ℝ}
    (hEarly : O.ρ/hardStart O.N ≤ (radius O.N)^(-(7/20:ℝ)))
    (hCut : rankCut (O.ρ/hardStart O.N) ≤ v)
    (hWidth : rankWidth (radius O.N) (O.ρ/hardStart O.N) ≤ v)
    (hp : Penalized D (trialCenter O)) :
    rankImage D (⋃ j : ℕ, fineLineRanks O v j) ≤
      ENNReal.ofReal (4*(O.ρ/hardStart O.N)^(51/50:ℝ)*Real.sqrt v) • levelLength := by
  let c := ENNReal.ofReal (4*(O.ρ/hardStart O.N)^(51/50:ℝ)*Real.sqrt v)
  let F := fineLineRanks O v
  let C := fineLineCarrier O D
  let R := fineRankImage_apply D
  refine Measure.le_iff.mpr fun A hA => ?_
  have hC (j : ℕ) : MeasurableSet (C j) := measurableSet_Ico
  have hPart (j : ℕ) : rankImage D (F j) A ≤ c * levelLength (A ∩ C j) := by
    have h := Measure.le_iff.mp (fineLineDensity O D hN hρ j hEarly hCut hWidth hp
      (C j) (hC j) (fineLine_carried O D hρ hp v j)) A hA
    rwa [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA] at h
  have hcov : freeQuantile D ⁻¹' A ∩ (⋃ j, F j) ∩ Ioo 0 (1-D.s) ⊆
      ⋃ j, freeQuantile D ⁻¹' A ∩ F j ∩ Ioo 0 (1-D.s) := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx.1.2
    exact Set.mem_iUnion.mpr ⟨j,⟨⟨hx.1.1,hj⟩,hx.2⟩⟩
  have hd : Pairwise (Disjoint on fun j => A ∩ C j) := by
    intro i j hij
    exact (fineLineCarrier_disjoint O D hρ hij).mono inter_subset_right inter_subset_right
  rw [Measure.smul_apply, smul_eq_mul, R _ hA]
  calc
    _ ≤ volume (⋃ j, freeQuantile D ⁻¹' A ∩ F j ∩ Ioo 0 (1-D.s)) := measure_mono hcov
    _ ≤ ∑' j, volume (freeQuantile D ⁻¹' A ∩ F j ∩ Ioo 0 (1-D.s)) := measure_iUnion_le _
    _ = ∑' j, rankImage D (F j) A := tsum_congr fun j => (R _ hA).symm
    _ ≤ ∑' j, c * levelLength (A ∩ C j) := ENNReal.tsum_le_tsum hPart
    _ = c * levelLength (⋃ j, A ∩ C j) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion hd (fun j => hA.inter (hC j))]
    _ ≤ _ := by
      gcongr
      exact iUnion_subset fun _ => inter_subset_left

end
end SKSharp
