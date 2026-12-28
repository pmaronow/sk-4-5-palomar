module
public import SKUpper.Assemblies.III.ReservedPrivateForkPayoffV6
public import SKUpper.Marked.GenealogySourceSectionAssembly
public import SKUpper.Marked.ComparisonJetMass
public import SKUpper.Statements.II.VarianceMapTransport
import all SKUpper.Marked.GenealogySourceSectionAssembly

@[expose] public section
noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped BigOperators

namespace SKUpper.PrivateForkGeometry

def withinMoveSectionTestsV6 {v k : ℕ}
    (g : WithinMove v k → ℝ) : RankedSourceTests v k where
  oldPair := fun i j => if hij : i ≠ j then g (.oldPair i j hij) else 0
  oldFresh := fun i a => g (.oldFresh i a)
  separate := fun a b => g (.separate a b)
  same := fun a => g (.same a)
  branch := fun a r => g (.branch a r)
  independent := fun _ => 0

def PrivateForkUnsignedSectionsOnV6 {D : Trial} (A : ConnectedAppends D 4) : Prop :=
  let g := fun (u : A.FirstChoice) (v : A.SecondChoice u) => selectedCharge D (A.summand u v)
  Marked.RankedSourceSections D A.base.skeleton (withinMoveSectionTestsV6
    (fun u => unsignedWithinMoveIntegral (D := D) (u.apply A.first).after (g u))) ∧
  ∀ u, ReservedMoveLegalV4 D A.base u →
    Marked.RankedSourceSections D (u.apply A.first).after.skeleton
      (withinMoveSectionTestsV6 (g u))

theorem withinMoveRankedIntegrableV6_of_bounded_sections
    {D : Trial} {k : ℕ} (H : HistoryTree k) {g : WithinMove H.vertices k → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ u, |g u| ≤ B)
    (sections : Marked.RankedSourceSections D H.skeleton (withinMoveSectionTestsV6 g)) :
    RankedSourceIntegrable D H.skeleton (withinMoveSectionTestsV6 g) := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := sections
  refine ⟨fun i => Marked.integrable_of_abs_bound (h₁ i) B (fun a => hg (.oldFresh i a)),
    Marked.integrable_of_abs_bound h₂ B (fun a => hg (.separate a.1 a.2)), ?_, ?_, integrable_zero _ _ _⟩
  · apply Marked.integrable_of_abs_bound h₃ B
    intro a
    have hn : 0 ≤ cdf D (choiceAddress D H.skeleton a).2 := Paper.parisiCDF_nonneg _ _
    rw [abs_mul, abs_of_nonneg hn]
    exact (mul_le_mul (Paper.parisiCDF_le_one _ _) (hg (.same a)) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul B)
  · apply Marked.integrable_of_abs_bound h₄ B
    intro z
    dsimp only [withinMoveSectionTestsV6]
    split_ifs
    · exact hg _
    · simpa only [abs_zero] using hB

private theorem withinMoveChargeIntegrable_of_bounded_sections
    {D : Trial} {k : ℕ} (H : HistoryTree k) {g : WithinMove H.vertices k → ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ u, |g u| ≤ B)
    (sections : Marked.RankedSourceSections D H.skeleton (withinMoveSectionTestsV6 g)) :
    withinMoveChargeIntegrable (D := D) H g := by
  let ω := addressRankMeasure D H.skeleton
  let ν := freeRanks D.s
  let region := fun a => {w | (choiceAddress D H.skeleton a).2 < freeQuantile D w}
  let f := fun t : AddressChoice H.vertices × ℝ => if t.2 ∈ region t.1 then g (.branch t.1 t.2) else 0
  let _ : IsFiniteMeasure ω := Marked.finite_addressRankMeasure D H.skeleton
  let _ : IsFiniteMeasure ν := Marked.freeRanks_finite D
  have hm (a : AddressChoice H.vertices) : MeasurableSet (region a) :=
    measurableSet_lt measurable_const
      (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := withinMoveRankedIntegrableV6_of_bounded_sections H hB hg sections
  have he (a) : (fun w => f (a,w)) = (region a).indicator (fun w => g (.branch a w)) := rfl
  have hi₄ : Integrable f (ω.prod ν) := h₄
  refine ⟨h₁, ⟨h₂.prod_right_ae,h₂.integral_prod_left⟩,h₃, ?_, ?_⟩
  · filter_upwards [hi₄.prod_right_ae] with a ha
    change Integrable (fun w => f (a,w)) ν at ha
    rw [he a] at ha
    exact (integrable_indicator_iff (hm a)).mp ha
  · apply hi₄.integral_prod_left.congr
    exact Eventually.of_forall fun a => by
      change (∫ w, f (a,w) ∂ν) = ∫ w in region a, g (.branch a w) ∂ν
      rw [he a, integral_indicator (hm a)]

private theorem unsignedWithinMove_abs_le {D : Trial} {k : ℕ} (H : HistoryTree k)
    (hk : 0 < k) {g : WithinMove H.vertices k → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hg : ∀ u, |g u| ≤ B) :
    |unsignedWithinMoveIntegral (D := D) H g| ≤ (4 * (k : ℝ)^2 + 2 * k + 1) * B := by
  classical
  let G := withinMoveSectionTestsV6 g
  let F : RankedSourceTests H.vertices k := { G with oldFresh := fun i a => -(g (.oldFresh i a)) }
  change |rankedSourceEvaluation D H.skeleton F| ≤ _
  apply Marked.abs_rankedSourceEvaluation_le D H.skeleton hk F B hB
  · intro i j
    by_cases h : i ≠ j
    · simpa [F, G, withinMoveSectionTestsV6, h] using hg (.oldPair i j h)
    · simpa [F, G, withinMoveSectionTestsV6, Classical.not_not.mp h] using hB
  · intro i a
    simpa only [F, abs_neg] using hg (.oldFresh i a)
  · exact fun a b => hg (.separate a b)
  · exact fun a => hg (.same a)
  · exact fun a w => hg (.branch a w)
  · intro w
    change |(0 : ℝ)| ≤ B
    simpa only [abs_zero] using hB

theorem privateForkScalarMoment_abs_le_oneV6 (D : Trial)
    (adm : AdmissibleRow (responseScalarRow D))
    (mono : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {k : ℕ} {H : HistoryTree k} (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3)) :
    |scalarPairMoment D X left right B| ≤ 1 := by
  let G := X.history.original
  have hraw := (Marked.normalizedRowLawsV3.1 1 (responseScalarRow D) adm).2.2.2.2.2.2.2
  let _ : IsProbabilityMeasure (rawLaw (responseScalarRow D) (varianceMap D ∘ G.level) G.tree) :=
    hraw G.depth _ G.tree (by simp [G.schedule.2.1, one]) (mono.comp_antitone G.schedule.1)
      (by simp [G.schedule.2.2, zero])
  unfold scalarPairMoment
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z => ?_)).trans_eq
    (by simp)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  simp [abs_mul, Paper.abs_spinSign]

private theorem selectedCharge_abs_le_six (D : Trial)
    (adm : AdmissibleRow (responseScalarRow D))
    (mono : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    {H : HistoryTree 4} (X : ConnectedSummand H) : |selectedCharge D X| ≤ 6 := by
  have hm (B : Finset (Fin 3)) := privateForkScalarMoment_abs_le_oneV6 D adm mono zero one X 0 1 B
  unfold selectedCharge
  dsimp only
  split_ifs
  · rw [abs_abs]
    unfold scalarSourceCumulant
    let m := scalarPairMoment D X 0 1
    change |m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2} -
      m {2} * m {0,1} + 2 * m {0} * m {1} * m {2}| ≤ _
    have mul₁ {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x*y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h₁ := mul₁ (hm {0}) (hm {1,2})
    have h₂ := mul₁ (hm {1}) (hm {0,2})
    have h₃ := mul₁ (hm {2}) (hm {0,1})
    have h₄ := mul₁ (mul₁ (hm {0}) (hm {1})) (hm {2})
    have hA := abs_sub (m {0,1,2}) (m {0} * m {1,2})
    have hB := abs_sub (m {0,1,2} - m {0} * m {1,2}) (m {1} * m {0,2})
    have hC := abs_sub (m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2}) (m {2} * m {0,1})
    have hD := abs_add_le (m {0,1,2} - m {0} * m {1,2} - m {1} * m {0,2} -
      m {2} * m {0,1}) (2 * (m {0} * m {1} * m {2}))
    have hE : |2 * (m {0} * m {1} * m {2})| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    rw [show 2 * m {0} * m {1} * m {2} = 2 * (m {0} * m {1} * m {2}) by ring]
    linarith only [hA,hB,hC,hD,hE,h₁,h₂,h₃,hm {0,1,2}]
  · norm_num

theorem privateForkUnsignedChargeOnV6_of_sections {D : Trial} (A : ConnectedAppends D 4)
    (adm : AdmissibleRow (responseScalarRow D))
    (mono : Monotone (varianceMap D)) (zero : varianceMap D 0 = 0) (one : varianceMap D 1 = 1)
    (sections : PrivateForkUnsignedSectionsOnV6 A) :
    PrivateForkUnsignedChargeOnV6 A := by
  let g := fun (u : A.FirstChoice) (v : A.SecondChoice u) => selectedCharge D (A.summand u v)
  have hg (u : A.FirstChoice) (v : A.SecondChoice u) : |g u v| ≤ 6 :=
    selectedCharge_abs_le_six D adm mono zero one (A.summand u v)
  have hout (u : A.FirstChoice) :
      |unsignedWithinMoveIntegral (D := D) (u.apply A.first).after (g u)| ≤ 942 := by
    let V := u.apply A.first
    have hs : 0 < V.arity := Nat.zero_lt_of_lt V.first.isLt
    have hb : (V.arity : ℝ) ≤ 6 := by
      exact_mod_cast (Marked.addressedAppend_arity_bounds V).2
    have hn : 0 ≤ (V.arity : ℝ) := Nat.cast_nonneg _
    refine (unsignedWithinMove_abs_le V.after hs (by norm_num) (hg u)).trans ?_
    nlinarith [mul_nonneg hn (sub_nonneg.mpr hb)]
  exact ⟨withinMoveChargeIntegrable_of_bounded_sections A.base (by norm_num) hout sections.1,
    fun u hu => withinMoveChargeIntegrable_of_bounded_sections (u.apply A.first).after
      (by norm_num) (hg u) (sections.2 u hu)⟩

end SKUpper.PrivateForkGeometry
