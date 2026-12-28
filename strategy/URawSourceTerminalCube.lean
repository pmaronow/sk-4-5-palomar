module
public import URawSourceTapeTests

@[expose] public section

open Set MeasureTheory Filter ProbabilityTheory FourPapersCommon QuantitativePaper
  QuantitativeFollowup SKUpper SKUpper.Marked FiniteTerminalGenealogy
open scoped BigOperators Classical

namespace SKSharp.RawTape
noncomputable section

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

private def testSpinLaw {D : Trial} (X : RawTreeTest D) (ζ : SourceParameters) :
    Measure (Fin X.arity → SourceSpin D) :=
  let G := X.history.original
  (rawLaw (twoProbeRow D ζ) G.level G.tree).map (fun z i => spinAt (G.labels i) z.2)

private theorem measurable_testSpin {D : Trial} (X : RawTreeTest D) :
    Measurable (fun z : RowRecord ((D.N - 1)+2) X.arity X.history =>
      fun i => spinAt (X.history.original.labels i) z.2) :=
  Measurable.of_eval fun i =>
    (measurable_observationLeafSpin X.history.original.tree
      (X.history.original.labels i)).comp measurable_snd

private theorem testSpinLaw_prob {D : Trial} (clock : VarianceClockGeometry D)
    (X : RawTreeTest D) (ζ : SourceParameters) : IsProbabilityMeasure (testSpinLaw X ζ) := by
  let G := X.history.original
  let _ : IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) G.level G.tree) :=
    (Marked.normalizedRowLawsV3.1 _ _ ((rows_of_clockGeometry D clock).1 ζ)).2.2.2.2.2.2.2
      _ G.level G.tree G.schedule.2.1 G.schedule.1 G.schedule.2.2
  unfold testSpinLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_testSpin X).aemeasurable).2 inferInstance

private theorem testSpinLaw_value {D : Trial} (X : RawTreeTest D) (ζ : SourceParameters)
    (P : SourceTest D X.arity) :
    (∫ s, P s ∂testSpinLaw X ζ) = originalTestValue D ζ X.history.original P :=
  integral_map (measurable_testSpin X).aemeasurable (measurable_of_finite P).aestronglyMeasurable

private theorem finite_prod_list_get {α M : Type*} [CommMonoid M] (xs : List α) (f : α → M) :
    (xs.map f).prod = ∏ i : Fin xs.length, f (xs.get i) := by
  rw [← List.prod_ofFn]
  simp

private theorem finite_sum_list_get {α M : Type*} [AddCommMonoid M] (xs : List α) (f : α → M) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  rw [← List.sum_ofFn]
  simp

private theorem threeProd_le_cubeMean (x : Fin 3 → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ (∑ i, x i^3)/3 := by
  rw [Fin.prod_univ_three,Fin.sum_univ_three]
  have h₀ := add_nonneg (add_nonneg (hx 0) (hx 1)) (hx 2)
  have h₁ := mul_nonneg h₀ (sq_nonneg (x 0-x 1))
  have h₂ := mul_nonneg h₀ (sq_nonneg (x 1-x 2))
  have h₃ := mul_nonneg h₀ (sq_nonneg (x 2-x 0))
  nlinarith only [h₁,h₂,h₃]

theorem terminalCube_bound {D : Trial} (clock : VarianceClockGeometry D)
    (A : SourceChoices D) (ζ : SourceParameters) (xs : List (DecoratedTest D))
    {W : ℝ} (hcount : totalPairs xs = 3)
    (hM : ∀ X ∈ xs, ∀ ab ∈ X.pairs, originalTestValue D ζ X.raw.history.original
      (fun σ => |pairDefect X.raw ab σ| ^ 3) ≤ W) :
    |sourceJet A ζ [] (xs.map DecoratedTest.raw)| ≤ totalCoefficient xs * W := by
  let I := Fin xs.length
  let X (i : I) := xs.get i
  let S (i : I) := Fin (X i).raw.arity → SourceSpin D
  let μ (i : I) : Measure (S i) := testSpinLaw (X i).raw ζ
  let _ (i : I) : IsProbabilityMeasure (μ i) := testSpinLaw_prob clock (X i).raw ζ
  have hc : (∑ i : I, (X i).pairs.length) = 3 :=
    (finite_sum_list_get xs (fun x => x.pairs.length)).symm.trans hcount
  let e : (Σ i : I, Fin (X i).pairs.length) ≃ Fin 3 := finSigmaFinEquiv.trans (finCongr hc)
  let δ (i : I) (j : Fin (X i).pairs.length) (σ : S i) :=
    |pairDefect (X i).raw ((X i).pairs.get j) σ|
  let f (j : Fin 3) := (e.symm j).1
  let Δ (j : Fin 3) : S (f j) → ℝ := δ _ (e.symm j).2
  let B := totalCoefficient xs
  have hB : 0 ≤ B := totalCoefficient_nonneg xs
  have hw (j : Fin 3) : (∫ s, |Δ j s| ^ 3 ∂μ (f j)) ≤ W := by
    let i := f j
    let ab := (X i).pairs.get (e.symm j).2
    have hx : X i ∈ xs := List.get_mem ..
    have hab : ab ∈ (X i).pairs := List.get_mem ..
    change (∫ s, abs (abs (pairDefect (X i).raw ab s)) ^ 3 ∂μ i) ≤ _
    rw [show (fun s : S i => abs (abs (pairDefect (X i).raw ab s)) ^ 3) =
      (fun s : S i => |pairDefect (X i).raw ab s| ^ 3) by simp only [abs_abs]]
    rw [show μ i = testSpinLaw (X i).raw ζ from rfl, testSpinLaw_value]
    exact hM _ hx _ hab
  let H (s : (i : I) → S i) := ∏ i, (X i).raw.test (s i)
  let Q (s : (i : I) → S i) := B * ∏ j, Δ j (s (f j))
  have hmajor (s : (i : I) → S i) : |H s| ≤ Q s := by
    have hp : ∏ i : I, ∏ j, δ i j (s i) = ∏ j : Fin 3, Δ j (s (f j)) := by
      let p (a : Σ i : I, Fin (X i).pairs.length) := δ a.1 a.2 (s a.1)
      calc
        _ = ∏ a, p a := (Fintype.prod_sigma p).symm
        _ = ∏ a, Δ (e a) (s (f (e a))) :=
          Finset.prod_congr rfl fun a _ => congrArg p (e.symm_apply_apply a).symm
        _ = _ := e.prod_comp (fun j => Δ j (s (f j)))
    have hb : (∏ i : I, (X i).coefficient) = B := (finite_prod_list_get _ _).symm
    change |∏ i : I, (X i).raw.test (s i)| ≤ _
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ i : I, (X i).coefficient * ∏ j, δ i j (s i) := by
        apply Finset.prod_le_prod₀
        · exact fun _ _ => abs_nonneg _
        · intro i _
          rw [← finite_prod_list_get ((X i).pairs) (fun ab => |pairDefect (X i).raw ab (s i)|)]
          exact (X i).bound (s i)
      _ = Q s := by rw [Finset.prod_mul_distrib, hb, hp]
  have hEq : sourceJet A ζ [] (xs.map DecoratedTest.raw) = ∫ s, H s ∂Measure.pi μ := by
    rw [show (∫ s, H s ∂Measure.pi μ) = ∏ i, ∫ s, (X i).raw.test s ∂μ i from
      integral_fintype_prod_eq_prod _]
    simp only [sourceJet, List.map_map]
    rw [finite_prod_list_get]
    exact Finset.prod_congr rfl fun i _ => (testSpinLaw_value _ _ _).symm
  have hI' : Integrable Q (Measure.pi μ) := Integrable.of_finite
  let R (s : (i : I) → S i) := (B/3) * ∑ j, (Δ j (s (f j)))^3
  have hQR (s : (i : I) → S i) : Q s ≤ R s := by
    exact (mul_le_mul_of_nonneg_left (threeProd_le_cubeMean
      (fun j => Δ j (s (f j))) (fun _ => abs_nonneg _)) hB).trans_eq (by dsimp [R]; ring)
  have hMarginal (j : Fin 3) :
      (∫ s, (Δ j (s (f j)))^3 ∂Measure.pi μ) = ∫ s, |Δ j s|^3 ∂μ (f j) := by
    let ϕ := fun s : S (f j) => |Δ j s|^3
    have hmp := measurePreserving_eval μ (f j)
    calc
      _ = ∫ s, ϕ (Function.eval (f j) s) ∂Measure.pi μ := by
        congr 1
        funext s
        change (Δ j (s (f j)))^3 = |Δ j (s (f j))|^3
        rw [abs_of_nonneg (abs_nonneg _)]
      _ = ∫ s, ϕ s ∂μ (f j) := by
        rw [← integral_map hmp.measurable.aemeasurable (measurable_of_finite ϕ).aestronglyMeasurable,
          hmp.map_eq]
  rw [hEq]
  calc
    _ ≤ ∫ s, Q s ∂Measure.pi μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := H) hI'
        (Eventually.of_forall fun s => by simpa only [Real.norm_eq_abs] using hmajor s)
    _ ≤ ∫ s, R s ∂Measure.pi μ := integral_mono hI' Integrable.of_finite hQR
    _ = (B/3)*∑ j, ∫ s, |Δ j s|^3 ∂μ (f j) := by
      unfold R
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => Integrable.of_finite)]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => hMarginal j)
    _ ≤ B*W := by
      calc
        _ ≤ (B/3) * ∑ _ : Fin 3, W :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hw j) (by positivity)
        _ = _ := by rw [Fin.sum_univ_three]; ring

end
end SKSharp.RawTape
