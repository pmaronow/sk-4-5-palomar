module
public import SKUpper.MarkedAdapters.ClockRoundedValueContinuityV5
import all SKUpper.MarkedAdapters.ClockRetainedScoresV5
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open Set Filter MeasureTheory QuantitativePaper FourPapersCommon
open scoped Topology

set_option maxHeartbeats 1100000

namespace SKUpper.Marked.ClockRetained

open private rounded_admissible normalized_value_bound clockSlots_bound clockBranch_integral
  continuous_bounded_integral from SKUpper.MarkedAdapters.ClockRetainedScoresV5

theorem continuous_roundedClockScoreV5
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D) (hk : 0 < X.arity)
    (A : AddressedSource D X.history) (geom : CanonicalAppendGeometry A) (j : ℕ) :
    ContinuousOn (roundedClockScoreV5 ζ color X A j) (Icc (0:ℝ) 1) := by
  by_cases hz : incidentVariance D = 0
  · have hzero : roundedClockScoreV5 ζ color X A j = fun _ => 0 := by
      funext x
      simp [roundedClockScoreV5,hz]
    rw [hzero]
    exact continuousOn_const
  let T := X.history.skeleton
  let R := clock.row D ζ color
  let M := sourceMesh X.history.original
  let p := fun q : Level => Paper.parisiCDF (D.profile.val.map (M.round j)) (M.round j q)
  let w := extendedMean D ∘ M.round j
  let ω := addressRankMeasure D T
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := finite_addressRankMeasure D T
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  let L := fun (x : Level) => clockSlots X A color w (roundedValue (R (x : ℝ)) M j)
  have hm (x : Level) : ClockSections D T p (M.round j) (L x) :=
    clockRoundedRankSectionsV5 D K tag domain hz ζ color X hk A geom j x x.property
  have hv (Y : RawTreeTest D) : Continuous (fun x : Level => roundedValue (R (x : ℝ)) M j Y) :=
    (continuous_roundedClockValueV5 D K tag domain ζ color M j Y).comp continuous_subtype_val
  have hi (S : AddressedAppend X.history) : Continuous (fun x : Level =>
      pairWeight S.after.original S.first S.second w * roundedValue (R (x : ℝ)) M j
        (X.insert S (pairSpins D color))) :=
    (hv _).const_mul _
  have hval (x : Level) (Y : RawTreeTest D) (b : ℝ) (hb : ∀ σ, ‖Y.test σ‖ ≤ b) :
      ‖roundedValue (R (x : ℝ)) M j Y‖ ≤ b :=
    normalized_value_bound D _ (rounded_admissible _ (clock.admissible D K tag domain ζ color x) M j)
      _ Y.test b hb
  have hw (_ : Level) (q : Level) : ‖w q‖ ≤ 1 := by
    obtain ⟨ha, hb⟩ := extendedMean_mem_unit D (M.round j q)
    change ‖extendedMean D (M.round j q)‖ ≤ _
    simpa only [Real.norm_of_nonneg ha] using hb
  obtain ⟨B, hB, hb⟩ := clockSlots_bound X A color (fun (x : Level) => roundedValue (R (x : ℝ)) M j) hval hw
  have hOld : Continuous (fun x : Level =>
      ∑ i : Fin X.arity, ∑ l : Fin X.arity, if i = l then 0 else (L x).oldPair i l) := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro l _
    by_cases h : i = l
    · simp only [h, ite_true]
      exact continuous_const
    · simpa only [L, clockSlots, ite_eq_right h, dite_eq_left h] using hi (A.oldPair i l h)
  have hFresh : Continuous (fun x : Level => ∑ i : Fin X.arity, ∫ a, (L x).oldFresh i a ∂ω) :=
    continuous_finsetSum _ fun i _ => continuous_bounded_integral B (fun x => (hm x).1 i)
      (fun x => (hb x).1 i) (fun a => hi (A.oldFresh i a))
  have hSep : Continuous (fun x : Level => ∫ a, (∫ b, (L x).separate a b ∂ω) ∂ω) := by
    have hInt (x : Level) : Integrable (Function.uncurry (L x).separate) (ω.prod ω) :=
      Integrable.of_bound (hm x).2.1 B (.of_forall fun z => (hb x).2.1 z.1 z.2)
    simp_rw [integral_integral (hInt _)]
    exact continuous_bounded_integral B (fun x => (hm x).2.1)
      (fun x z => (hb x).2.1 z.1 z.2) (fun z => hi (A.separate z.1 z.2))
  have hSame : Continuous (fun x : Level => ∫ a, p (choiceAddress D T a).2 * (L x).same a ∂ω) := by
    apply continuous_bounded_integral B (fun x => (hm x).2.2.1) ?_
      (fun a => (hi (A.same a)).const_mul (p (choiceAddress D T a).2))
    intro x a
    change ‖p (choiceAddress D T a).2 * (L x).same a‖ ≤ B
    unfold p
    rw [norm_mul, Real.norm_of_nonneg (Paper.parisiCDF_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_right (Paper.parisiCDF_le_one _ _) (norm_nonneg _)).trans
      (by simpa only [one_mul] using (hb x).2.2.1 a)
  have hBranch : Continuous (fun x : Level =>
      ∫ a, (∫ r in {r | M.round j (choiceAddress D T a).2 < M.round j (freeQuantile D r)}, (L x).branch a r ∂ν) ∂ω) := by
    have hBrB (x : Level) (z : AddressChoice X.history.vertices × ℝ) :
        ‖clockBranch D T (M.round j) (L x) z‖ ≤ B := by
      unfold clockBranch
      split
      · exact (hb x).2.2.2.1 z.1 z.2
      · simpa only [norm_zero] using hB
    have hInt (x : Level) := Integrable.of_bound (hm x).2.2.2.1 B (.of_forall (hBrB x))
    have he (x : Level) := clockBranch_integral D T (M.round j) (M.measurable j) (L x) (hInt x)
    have hc (z : AddressChoice X.history.vertices × ℝ) :
        Continuous (fun x : Level => clockBranch D T (M.round j) (L x) z) := by
      by_cases h : M.round j (choiceAddress D T z.1).2 < M.round j (freeQuantile D z.2)
      · simpa only [clockBranch, ite_eq_left h, L, clockSlots] using hi (A.branch z.1 z.2)
      · simp only [clockBranch, ite_eq_right h]
        exact continuous_const
    simpa only [← he] using continuous_bounded_integral B
      (fun x => (hm x).2.2.2.1) hBrB hc
  have hInd : Continuous (fun x : Level => ∫ r, (L x).independent r ∂ν) :=
    continuous_bounded_integral B (fun x => (hm x).2.2.2.2) (fun x => (hb x).2.2.2.2)
      (fun r => (hv X).mul ((hv (rawIndependentTest D (A.independent r) (pairSpins D color))).const_mul _))
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun x : Level => -(incidentVariance D / 2) * clockRankEvaluation D T p (M.round j) (L x))
  dsimp only [clockRankEvaluation]
  exact (((((hOld.sub (hFresh.const_mul 2)).add hSep).add hSame).add hBranch).add
    (hInd.const_mul D.s)).const_mul _

theorem clockRoundedSlopeRemainder_of_interiorV5
    (control : ClockNormalizedFiniteScoreControlV4)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D) (hk : 0 < X.arity)
    (A : AddressedSource D X.history) (geom : CanonicalAppendGeometry A)
    (h : ∀ j x, x ∈ Ioo (0:ℝ) 1 →
      HasDerivAt (clock.profile D ζ color X j) (roundedClockScoreV5 ζ color X A j x) x)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    Tendsto (fun j => profileSlope (clock.profile D ζ color X) j u -
      roundedClockScoreV5 ζ color X A j u) atTop (𝓝 0) := by
  obtain ⟨reg,_,_⟩ := control D K tag domain ζ color X hk
  have he (j : ℕ) : EqOn (profileSlope (clock.profile D ζ color X) j)
      (roundedClockScoreV5 ζ color X A j) (Ioo 0 1) := by
    intro x hx
    exact (h j x hx).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x (Ioo_subset_Icc_self hx))
  have hcl : Icc (0:ℝ) 1 ⊆ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
  have hv (j : ℕ) : profileSlope (clock.profile D ζ color X) j u = roundedClockScoreV5 ζ color X A j u :=
    (he j).of_subset_closure (reg j).2 (continuous_roundedClockScoreV5 D K tag domain ζ color X hk A geom j)
      Ioo_subset_Icc_self hcl hu
  simp only [hv,sub_self,tendsto_const_nhds]

theorem clockTreeHeat_of_roundedV5 (control : ClockNormalizedFiniteScoreControlV4)
    (remainder : ClockRoundedSlopeRemainderV5) : CompensatingClockRawTreeHeatV3Statement :=
  clockTreeHeatFromProfilesV4 control (clockRetainedScores_of_roundedV5 clockRoundedRankSectionsV5 remainder)

end SKUpper.Marked.ClockRetained
