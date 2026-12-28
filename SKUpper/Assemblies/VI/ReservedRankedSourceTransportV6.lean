module
public import SKUpper.Assemblies.VI.ReservedUnaryRankTransportV6
public import SKUpper.Marked.ComparisonJetMass
public import SKUpper.Statements.VI.ReservedClassChoiceSpanV6

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Classical
namespace SKUpper

def RankedSourceTests.pullNamesV6 {u v k l : ℕ} (e : Fin k ≃ Fin l)
    (g : AddressChoice u → AddressChoice v) (F : RankedSourceTests v l) : RankedSourceTests u k where
  oldPair i j := F.oldPair (e i) (e j)
  oldFresh i := F.oldFresh (e i) ∘ g
  separate a b := F.separate (g a) (g b)
  same := F.same ∘ g
  branch a := F.branch (g a)
  independent := F.independent

def RankedSourceTests.pullRankV6 {u v k : ℕ} (g : AddressChoice u → AddressChoice v)
    (F : RankedSourceTests v k) : RankedSourceTests u k := F.pullNamesV6 (Equiv.refl _) g

theorem rankedSourceEvaluation_namedRankMap_eqV6 {u v k l : ℕ} (D : Trial)
    (T : MarkedSkeleton u k) (U : MarkedSkeleton v l) (e : Fin k ≃ Fin l)
    (g : AddressChoice u → AddressChoice v) (hg : Measurable g)
    (rankLaw : (addressRankMeasure D T).map g = addressRankMeasure D U)
    (levels : ∀ᵐ x ∂addressRankMeasure D T, (choiceAddress D T x).2 = (choiceAddress D U (g x)).2)
    (F : RankedSourceTests v l) (borel : RankedSourceReadoutBorelV6 F) :
    rankedSourceEvaluation D T (F.pullNamesV6 e g) = rankedSourceEvaluation D U F := by
  let μ := addressRankMeasure D T
  let ν := addressRankMeasure D U
  let τ := freeRanks D.s
  let _ : IsFiniteMeasure ν := Marked.finite_addressRankMeasure D U
  let _ : IsFiniteMeasure τ := Marked.freeRanks_finite D
  have pull (f : AddressChoice v → ℝ) (hf : Measurable f) :
      (∫ a, f (g a) ∂μ) = ∫ a, f a ∂ν := by
    rw [show ν = μ.map g from rankLaw.symm, integral_map hg.aemeasurable hf.aestronglyMeasurable]
  have fresh (i : Fin l) :
      (∫ a, F.oldFresh i (g a) ∂μ) = (∫ a, F.oldFresh i a ∂ν) :=
    pull (F.oldFresh i) (borel.oldFresh i)
  have separated :
      (∫ a, (∫ b, F.separate (g a) (g b) ∂μ) ∂μ) =
      ∫ a, (∫ b, F.separate a b ∂ν) ∂ν := by
    have order (a : AddressChoice v) : Measurable (F.separate a) :=
      borel.separate.comp measurable_prodMk_left
    calc
      _ = ∫ a, (∫ b, F.separate (g a) b ∂ν) ∂μ :=
        integral_congr_ae (.of_forall fun a => pull _ (order (g a)))
      _ = _ := pull _ borel.separate.stronglyMeasurable.integral_prod_right'.measurable
  have hlevel : Measurable (fun a => (choiceAddress D U a).2) :=
    measurable_snd.comp (measurable_choiceAddress D U)
  have hcdf : Measurable (cdf D) := (Paper.parisiCDF_monotone D.profile.val).measurable
  have same :
      (∫ a, cdf D (choiceAddress D T a).2 * F.same (g a) ∂μ) =
      ∫ a, cdf D (choiceAddress D U a).2 * F.same a ∂ν := by
    calc
      _ = ∫ a, cdf D (choiceAddress D U (g a)).2 * F.same (g a) ∂μ := by
        apply integral_congr_ae
        filter_upwards [levels] with a h
        rw [h]
      _ = _ := pull _ ((hcdf.comp (measurable_subtype_coe.comp hlevel)).mul borel.same)
  let allowed := {z : AddressChoice v × ℝ | (choiceAddress D U z.1).2 < freeQuantile D z.2}
  have hallowed : MeasurableSet allowed :=
    measurableSet_lt (hlevel.comp measurable_fst)
      ((QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s).comp measurable_snd)
  have hrow : Measurable (fun a => ∫ w in {w | (choiceAddress D U a).2 < freeQuantile D w},
      F.branch a w ∂τ) := by
    have h := ((borel.branch.indicator hallowed).stronglyMeasurable.integral_prod_right'
      (ν := τ)).measurable
    convert h using 1
    funext a
    have hs : MeasurableSet {w : ℝ | (choiceAddress D U a).2 < freeQuantile D w} :=
      measurableSet_lt measurable_const (QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s)
    rw [← integral_indicator hs]
    rfl
  have branch :
      (∫ a, (∫ w in {w | (choiceAddress D T a).2 < freeQuantile D w}, F.branch (g a) w ∂τ) ∂μ) =
      ∫ a, (∫ w in {w | (choiceAddress D U a).2 < freeQuantile D w}, F.branch a w ∂τ) ∂ν := by
    calc
      _ = ∫ a, (∫ w in {w | (choiceAddress D U (g a)).2 < freeQuantile D w}, F.branch (g a) w ∂τ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [levels] with a ha
        rw [ha]
      _ = _ := pull _ hrow
  simp only [μ, ν, τ] at fresh separated same branch
  have pairNames :
      (∑ i, ∑ j, if i = j then 0 else F.oldPair (e i) (e j)) =
        ∑ i, ∑ j, if i = j then 0 else F.oldPair i j := by
    calc
      _ = ∑ i, ∑ j : Fin l, if e i = j then 0 else F.oldPair (e i) j := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [e.apply_eq_iff_eq] using
          (Equiv.sum_comp e (fun j => if e i = j then 0 else F.oldPair (e i) j))
      _ = _ := Equiv.sum_comp e (fun i => ∑ j, if i = j then 0 else F.oldPair i j)
  have freshNames := Equiv.sum_comp e (fun i => ∫ a, F.oldFresh i a ∂addressRankMeasure D U)
  simp only [rankedSourceEvaluation, RankedSourceTests.pullNamesV6, Function.comp_apply,
    fresh, separated, same, branch, pairNames, freshNames]

theorem rankedSourceEvaluation_rankMap_eqV6 {u v k : ℕ} (D : Trial)
    (T : MarkedSkeleton u k) (U : MarkedSkeleton v k)
    (g : AddressChoice u → AddressChoice v) (hg : Measurable g)
    (rankLaw : (addressRankMeasure D T).map g = addressRankMeasure D U)
    (levels : ∀ᵐ x ∂addressRankMeasure D T, (choiceAddress D T x).2 = (choiceAddress D U (g x)).2)
    (F : RankedSourceTests v k) (borel : RankedSourceReadoutBorelV6 F) :
    rankedSourceEvaluation D T (F.pullRankV6 g) = rankedSourceEvaluation D U F :=
  rankedSourceEvaluation_namedRankMap_eqV6 D T U (Equiv.refl _) g hg rankLaw levels F borel

theorem rankedSourceEvaluation_unarySubdivision_eqV6 {v k : ℕ} (D : Trial)
    (T : MarkedSkeleton v k) (i : Fin (v+1)) (q : Level)
    (lo : T.level (T.parent i) < q) (hi : q < T.level i)
    (F : RankedSourceTests v k) (borel : RankedSourceReadoutBorelV6 F) :
    rankedSourceEvaluation D (Subdivision.skeleton T i q lo hi)
      (F.pullRankV6 (Subdivision.dropRankChoiceV6 i)) = rankedSourceEvaluation D T F :=
  rankedSourceEvaluation_rankMap_eqV6 D _ _ _ (Subdivision.measurable_dropRankChoiceV6 i)
    (Subdivision.addressRankMeasure_dropSubdivisionV6 D T i q lo hi)
    ((Subdivision.ae_choiceAddressLevel_dropSubdivisionV6 D T i q lo hi).mono fun _ h => h.symm)
    F borel

end SKUpper
