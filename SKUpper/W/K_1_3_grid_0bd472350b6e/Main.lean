module
public import SKUpper.Statements.I.FixedTrialSecantParts
import QuantitativePaper.VectorDyadicGridLawAgreement
import QuantitativePaper.VectorEuclideanCoordinates

noncomputable section

open Set ProbabilityTheory MeasureTheory
open scoped BigOperators

namespace SKUpper

open QuantitativePaper SpinGlass.Targets

private def trialGridEquiv (D : Trial) (j : ℕ) :
    TrialGridCoordinate D j ≃ Fin (Fintype.card (TrialGridCoordinate D j)) :=
  Fintype.equivFin _

private def trialGridIntercept (D : Trial) (j : ℕ) : TrialGridCoordinate D j → ℝ
  | .inl none => D.β ^ 2 / 2
  | .inl (some _) => D.β ^ 2 / (D.N : ℝ)
  | .inr _ => 0

private def trialGridSlope (D : Trial) (j : ℕ) : TrialGridCoordinate D j → ℝ
  | .inl none => -(D.β ^ 2 / 2)
  | .inl (some _) => -(D.β ^ 2 / (D.N : ℝ))
  | .inr (i, _) => D.β ^ 2 *
      (Paper.parisiGridSchemeOverlap (QuantitativePaper.vectorDyadicIndex j) (i.val + 1) -
        Paper.parisiGridSchemeOverlap (QuantitativePaper.vectorDyadicIndex j) i.val)

private def trialGaussianVarianceGrid (D : Trial) (j : ℕ) :
    GaussianVarianceGrid D.N (Fintype.card (TrialGridCoordinate D j)) (trialGridBlocks j) := by
  classical
  let e := trialGridEquiv D j
  refine {
    mass := trialGridMass D j
    monotoneMass := ?_
    oldMass := ?_
    spinMass := ?_
    block := fun a => ⟨trialGridBlock D j (e.symm a), ?_⟩
    character := fun a => trialGridCharacter D j (e.symm a)
    left := 0
    right := 1
    orderedEndpoints := by norm_num
    intercept := fun a => trialGridIntercept D j (e.symm a)
    slope := fun a => trialGridSlope D j (e.symm a)
    nonnegativeVariance := ?_ }
  · intro a b hab
    unfold trialGridMass
    exact max_le_max le_rfl (Paper.parisiGridSchemeMass_monotone _ _ (Nat.sub_le_sub_right hab 1))
  · unfold trialGridMass
    simp [Paper.parisiGridSchemeMass]
    exact ⟨D.floorRange.1, by simpa using D.floorRange.2⟩
  · have hm : Paper.parisiGridSchemeMass D.profile.val
        (QuantitativePaper.vectorDyadicIndex j) (QuantitativePaper.vectorDyadicIndex j + 3) = 1 := by
      rw [Paper.parisiGridSchemeMass]
      rw [ite_eq_right (by omega : QuantitativePaper.vectorDyadicIndex j + 3 ≠ 0)]
      rw [Paper.parisiGridSchemeOverlap_top]
      exact Paper.parisiCDF_eq_one_of_one_le _ le_rfl
    unfold trialGridMass trialGridBlocks
    rw [show QuantitativePaper.vectorDyadicIndex j + 3 + 1 - 1 =
      QuantitativePaper.vectorDyadicIndex j + 3 by omega, hm]
    exact max_eq_right (le_trans D.floorRange.2 (by norm_num : (1/2 : ℝ) ≤ 1))
  · cases e.symm a with
    | inl o =>
      cases o <;> simp [trialGridBlock, trialGridBlocks]
    | inr p =>
      rcases p with ⟨i, q⟩
      simp only [trialGridBlock, trialGridBlocks]
      omega
  · intro θ hθ a
    cases hcoord : e.symm a with
    | inl o =>
      cases o with
      | none =>
        simp [trialGridIntercept, trialGridSlope]
        have hc : 0 ≤ D.β ^ 2 / 2 := by positivity
        nlinarith [mul_nonneg hc (sub_nonneg.mpr hθ.2)]
      | some edge =>
        simp [trialGridIntercept, trialGridSlope]
        have hc : 0 ≤ D.β ^ 2 / (D.N : ℝ) := by positivity
        nlinarith [mul_nonneg hc (sub_nonneg.mpr hθ.2)]
    | inr p =>
      rcases p with ⟨i, q⟩
      simp [trialGridIntercept, trialGridSlope]
      have hd : 0 ≤ Paper.parisiGridSchemeOverlap (QuantitativePaper.vectorDyadicIndex j) (i.val + 1) -
          Paper.parisiGridSchemeOverlap (QuantitativePaper.vectorDyadicIndex j) i.val := by
        exact sub_nonneg.mpr (Paper.parisiGridSchemeOverlap_monotone _ (by omega))
      exact mul_nonneg (mul_nonneg (sq_nonneg D.β) hd) hθ.1

@[simp] private theorem trialGaussianVarianceGrid_varianceAt (D : Trial) (j : ℕ) (r : ℝ)
    (a : TrialGridCoordinate D j) :
    (trialGaussianVarianceGrid D j).varianceAt r (trialGridEquiv D j a) =
      trialGridVariance D j r a := by
  cases a with
  | inl o =>
    cases o <;> simp [trialGaussianVarianceGrid, GaussianVarianceGrid.varianceAt,
      trialGridIntercept, trialGridSlope, trialGridVariance] <;> ring
  | inr p =>
    rcases p with ⟨i, site⟩
    simp [trialGaussianVarianceGrid, GaussianVarianceGrid.varianceAt,
      trialGridIntercept, trialGridSlope, trialGridVariance]
    ring

@[simp] private theorem trialGaussianVarianceGrid_block (D : Trial) (j : ℕ)
    (a : TrialGridCoordinate D j) :
    ((trialGaussianVarianceGrid D j).block (trialGridEquiv D j a)).val =
      trialGridBlock D j a := by
  simp [trialGaussianVarianceGrid, trialGridEquiv]

private theorem trialGridCdfZero_eq (D : Trial) (j : ℕ) :
    Paper.parisiCDF (Paper.parisiGridMeasure D.profile.val
      (QuantitativePaper.vectorDyadicIndex j)) 0 = Paper.parisiCDF D.profile.val 0 := by
  let q : Paper.Overlap := ⟨0, by constructor <;> norm_num⟩
  have h := FourPapersCommon.parisiCDF_grid_at_round D.profile.val
    (QuantitativePaper.vectorDyadicIndex j) q
  have hq : Paper.parisiGridRound (QuantitativePaper.vectorDyadicIndex j) q = q := by
    apply Subtype.ext
    simp [q, Paper.parisiGridRound, Paper.parisiGridPoint, Paper.parisiGridIndex]
  simpa [q, hq] using h

private theorem trialGridSchemeMass_ge_floor (D : Trial) (j p : ℕ) (hp : 1 ≤ p) :
    D.s ≤ Paper.parisiGridSchemeMass D.profile.val
      (QuantitativePaper.vectorDyadicIndex j) p := by
  have hfloor : D.s ≤ Paper.parisiCDF D.profile.val 0 :=
    QuantitativePaper.scalarFloor_cdf_lower D.profile.property (by norm_num)
  have hfloor' : D.s ≤ Paper.parisiCDF
      (Paper.parisiGridMeasure D.profile.val (QuantitativePaper.vectorDyadicIndex j)) 0 := by
    rw [trialGridCdfZero_eq]
    exact hfloor
  have hp0 : p ≠ 0 := by omega
  unfold Paper.parisiGridSchemeMass
  rw [ite_eq_right hp0]
  have hq : 0 ≤ Paper.parisiGridSchemeOverlap (QuantitativePaper.vectorDyadicIndex j) p := by
    unfold Paper.parisiGridSchemeOverlap
    positivity
  exact hfloor'.trans (Paper.parisiCDF_monotone
    (Paper.parisiGridMeasure D.profile.val (QuantitativePaper.vectorDyadicIndex j)) hq)

private theorem gaussianProjection {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ → ι) (he : Function.Injective e) :
    MeasurePreserving (fun z : EuclideanSpace ℝ ι => WithLp.toLp 2 (fun i => z (e i)))
      (stdGaussian (EuclideanSpace ℝ ι)) (stdGaussian (EuclideanSpace ℝ κ)) := by
  classical
  have hm : Measurable (fun z : ι → ℝ => fun i : κ => z (e i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e i)
  refine ⟨(WithLp.measurable_toLp 2 _).comp (hm.comp (WithLp.measurable_ofLp 2 _)), ?_⟩
  let r := Set.range e
  let a : κ ≃ r := Equiv.ofInjective e he
  let g : r → Measure ℝ := fun _ => gaussianReal 0 1
  let : Fintype r := Fintype.ofFinite _
  have hr : (Measure.pi (fun _ : ι => gaussianReal 0 1)).map r.domRestrict = Measure.pi g := by
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_restrict' (fun _ : ι => gaussianReal 0 1) (I := r))
  have hp : (Measure.pi (fun _ : ι => gaussianReal 0 1)).map
      (fun z : ι → ℝ => fun i : κ => z (e i)) = Measure.pi (fun _ : κ => gaussianReal 0 1) := by
    rw [← Measure.pi_map_piCongrLeft a.symm (fun _ : κ => gaussianReal 0 1)]
    change _ = (Measure.pi g).map (MeasurableEquiv.piCongrLeft (fun _ : κ => ℝ) a.symm)
    rw [← hr, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop)]
    congr 1
    funext z i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) a.symm
      (r.domRestrict z) (a i)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    ← hp, Measure.map_map (WithLp.measurable_toLp 2 _) hm]
  rfl

private def oldCoordinates {N k J : ℕ} (e : VectorGaussianIndex N k ≃ Fin J)
    (z : GaussianVarianceGrid.Drivers J) : Couplings N × ℝ :=
  flatCompletionCoordinates N (fun i => z (e (.inl i)))

private theorem oldCoordinates_law {N k J : ℕ} (e : VectorGaussianIndex N k ≃ Fin J) :
    MeasurePreserving (oldCoordinates e) (stdGaussian (GaussianVarianceGrid.Drivers J))
      (completionLaw N) := by
  have h := gaussianProjection (fun i : Option (Edge N) => e (.inl i))
    (e.injective.comp Sum.inl_injective)
  have hf : MeasurePreserving (fun z : EuclideanSpace ℝ (Option (Edge N)) =>
      flatCompletionCoordinates N z.ofLp) (stdGaussian _) (completionLaw N) := by
    have hf' : Measurable (fun z : EuclideanSpace ℝ (Option (Edge N)) =>
        flatCompletionCoordinates N z.ofLp) :=
      (measurable_flatCompletionCoordinates N).comp (WithLp.measurable_ofLp 2 _)
    refine ⟨hf', ?_⟩
    rw [← map_pi_eq_stdGaussian, Measure.map_map hf' (WithLp.measurable_toLp 2 _)]
    exact flatCompletionCoordinates_map N
  exact hf.comp h

private def fieldCoordinates {N k J : ℕ} (e : VectorGaussianIndex N k ≃ Fin J)
    (i : Fin (k+2)) (z : GaussianVarianceGrid.Drivers J) : Field N :=
  WithLp.toLp 2 (fun ℓ => z (e (.inr (i, ℓ))))

private theorem fieldCoordinates_law {N k J : ℕ} (e : VectorGaussianIndex N k ≃ Fin J)
    (i : Fin (k+2)) :
    MeasurePreserving (fieldCoordinates e i) (stdGaussian (GaussianVarianceGrid.Drivers J))
      (fieldGaussian N) := by
  rw [show fieldGaussian N = stdGaussian (Field N) from map_pi_eq_stdGaussian]
  exact gaussianProjection (fun ℓ : Fin N => e (.inr (i, ℓ))) (fun _ _ h => by
    have hp := Sum.inr_injective (e.injective h)
    exact congrArg Prod.snd hp)

private theorem integral_of_measurePreserving {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (h : MeasurePreserving f μ ν) {g : Y → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

private def nativeGridScheme (D : Trial) (j : ℕ) : RSBScheme (vectorDyadicIndex j + 1) :=
  Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j)

private def nativeFieldVariance (D : Trial) (j : ℕ) (r : ℝ) (i : ℕ) : ℝ :=
  r * (D.β^2 * ((nativeGridScheme D j).q (i + 1) - (nativeGridScheme D j).q i))

private def nativePrefixField (D : Trial) (j : ℕ) (r : ℝ) (p : ℕ)
    (z : GaussianVarianceGrid.Drivers (Fintype.card (TrialGridCoordinate D j))) : Field D.N :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (trialGridBlocks j) => i.val < p),
    Real.sqrt (nativeFieldVariance D j r i) • fieldCoordinates (trialGridEquiv D j) i z

private theorem nativePrefixField_replace (D : Trial) (j : ℕ) (r : ℝ)
    (i : Fin (trialGridBlocks j))
    (z y : GaussianVarianceGrid.Drivers (Fintype.card (TrialGridCoordinate D j))) :
    nativePrefixField D j r (i.val+1)
        ((trialGaussianVarianceGrid D j).replaceBlock (i.val+1) z y) =
      fieldShift (nativeFieldVariance D j r i) (nativePrefixField D j r i.val z)
        (fieldCoordinates (trialGridEquiv D j) i y) := by
  classical
  let K := trialGridBlocks j
  let e := trialGridEquiv D j
  let G := trialGaussianVarianceGrid D j
  have hset : (Finset.univ.filter (fun b : Fin K => b.val < i.val+1)) =
      insert i (Finset.univ.filter (fun b : Fin K => b.val < i.val)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hreplace (b : Fin K) :
      fieldCoordinates e b (G.replaceBlock (i.val+1) z y) =
        if b.val = i.val then fieldCoordinates e b y else fieldCoordinates e b z := by
    by_cases hb : b.val = i.val <;>
      ext ℓ <;> simp [fieldCoordinates, GaussianVarianceGrid.replaceBlock, G, e, trialGridBlock, hb]
  change (∑ b ∈ Finset.univ.filter (fun b : Fin K => b.val < i.val+1),
      Real.sqrt (nativeFieldVariance D j r b) • fieldCoordinates e b
        (G.replaceBlock (i.val+1) z y)) =
    (∑ b ∈ Finset.univ.filter (fun b : Fin K => b.val < i.val),
      Real.sqrt (nativeFieldVariance D j r b) • fieldCoordinates e b z) +
    Real.sqrt (nativeFieldVariance D j r i) • fieldCoordinates e i y
  rw [hset, Finset.sum_insert (by simp : i ∉
    Finset.univ.filter (fun b : Fin K => b.val < i.val))]
  simp_rw [hreplace]
  simp only [ite_true]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun b hb => by
    rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_filter.mp hb).2)])

private theorem nativeGridEnergy_eq_terminal (D : Trial) (j : ℕ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1)
    (z : GaussianVarianceGrid.Drivers (Fintype.card (TrialGridCoordinate D j)))
    (σ : Configuration D.N) :
    (trialGaussianVarianceGrid D j).energy r z σ =
      vectorTerminalExponent D.N D.β (1-r) (oldCoordinates (trialGridEquiv D j) z)
        (nativePrefixField D j r (trialGridBlocks j) z) σ := by
  let e := trialGridEquiv D j
  let K := trialGridBlocks j
  have ht : 0 ≤ 1-r := sub_nonneg.mpr hr.2
  have hb : Real.sqrt ((1-r) * D.β^2 / (D.N : ℝ)) =
      D.β * Real.sqrt (1-r) * (1 / Real.sqrt (D.N : ℝ)) := by
    rw [Real.sqrt_div (mul_nonneg ht (sq_nonneg _)), Real.sqrt_mul ht,
      Real.sqrt_sq_eq_abs, abs_of_pos D.positiveBeta]
    ring
  have hc : Real.sqrt ((1-r) * D.β^2 / 2) =
      D.β * Real.sqrt (1-r) * Real.sqrt (1/2 : ℝ) := by
    rw [show (1-r) * D.β^2 / 2 = ((1-r) * D.β^2) * (1/2) by ring,
      Real.sqrt_mul (mul_nonneg ht (sq_nonneg _)), Real.sqrt_mul ht,
      Real.sqrt_sq_eq_abs, abs_of_pos D.positiveBeta]
    ring
  have hfield : fieldDot (nativePrefixField D j r K z) σ =
      ∑ i : Fin K, ∑ ℓ : Fin D.N,
        Real.sqrt (nativeFieldVariance D j r i) * z (e (.inr (i, ℓ))) *
          Paper.spinSign (σ ℓ) := by
    have hf : (Finset.univ.filter (fun i : Fin (trialGridBlocks j) => i.val < K)) = Finset.univ :=
      Finset.filter_true_of_mem (fun i _ => i.isLt)
    simp only [fieldDot, nativePrefixField, hf, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, fieldCoordinates, Finset.sum_mul]
    exact Finset.sum_comm
  have hv (i : Fin K) (ℓ : Fin D.N) :
      trialGridVariance D j r (.inr (i, ℓ)) = nativeFieldVariance D j r i := by
    simp only [trialGridVariance, nativeFieldVariance, nativeGridScheme, Paper.parisiGridRSBScheme]
    ring
  unfold GaussianVarianceGrid.energy
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type]
  dsimp only [e]
  simp_rw [trialGaussianVarianceGrid_varianceAt D j r]
  simp only [trialGaussianVarianceGrid, Equiv.symm_apply_apply, trialGridCharacter,
    GaussianSpinCharacter.eval, trialGridVariance, hb, hc, mul_one]
  rw [vectorTerminalExponent, hfield]
  dsimp only [oldCoordinates, flatCompletionCoordinates]
  unfold energy Paper.skHamiltonian
  simp only [zero_mul, add_zero]
  rw [mul_add, add_comm _ (D.β * _ * _)]
  congr 1
  · have he (i : Edge D.N) :
        D.β * Real.sqrt (1-r) * (1 / Real.sqrt (D.N : ℝ)) *
          z (trialGridEquiv D j (.inl (some i))) *
          (Paper.spinSign (σ i.val.1) * Paper.spinSign (σ i.val.2)) =
        (D.β * Real.sqrt (1-r) * (1 / Real.sqrt (D.N : ℝ))) *
          (z (trialGridEquiv D j (.inl (some i))) *
            Paper.spinSign (σ i.val.1) * Paper.spinSign (σ i.val.2)) := by ring
    simp_rw [he, ← Finset.mul_sum]
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro ℓ _
    change Real.sqrt (trialGridVariance D j r (.inr (i, ℓ))) * z (e (.inr (i, ℓ))) *
      Paper.spinSign (σ ℓ) =
      Real.sqrt (nativeFieldVariance D j r i) * z (e (.inr (i, ℓ))) * Paper.spinSign (σ ℓ)
    exact congrArg (fun v => Real.sqrt v * z (e (.inr (i, ℓ))) * Paper.spinSign (σ ℓ)) (hv i ℓ)

private theorem nativeGrid_reversePotential_eq_recursion (D : Trial) (j : ℕ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (l : ℕ) (hl : l ≤ trialGridBlocks j)
    (z : GaussianVarianceGrid.Drivers (Fintype.card (TrialGridCoordinate D j))) :
    (trialGaussianVarianceGrid D j).reversePotential r l z =
      vectorRecursion (nativeGridScheme D j) D.β (1-r) (oldCoordinates (trialGridEquiv D j) z) l
        (nativePrefixField D j r (trialGridBlocks j-l) z) := by
  let G := trialGaussianVarianceGrid D j
  let K := trialGridBlocks j
  let S := nativeGridScheme D j
  let e := trialGridEquiv D j
  induction l generalizing z with
  | zero =>
    simp only [GaussianVarianceGrid.reversePotential, vectorRecursion, Nat.sub_zero,
      vectorTerminalPotential, terminalPotential, terminalPartition]
    simp_rw [nativeGridEnergy_eq_terminal D j hr]
  | succ l ih =>
    let i : Fin K := ⟨K-1-l, by omega⟩
    have hi : K-l = i.val+1 := by dsimp [i]; omega
    have hi' : K-(l+1) = i.val := by dsimp [i]; omega
    have hIndex : vectorDyadicIndex j + 1 + 1 - l = i.val := rfl
    have hVar : (1-(1-r)) * (D.β^2 * (S.q (vectorDyadicIndex j + 1 + 2-l) -
        S.q (vectorDyadicIndex j + 1 + 1-l))) = nativeFieldVariance D j r i := by
      rw [hIndex, show vectorDyadicIndex j + 1 + 2-l = i.val+1 from hi]
      unfold nativeFieldVariance
      ring
    have hOld (y : GaussianVarianceGrid.Drivers (Fintype.card (TrialGridCoordinate D j))) :
        oldCoordinates e (G.replaceBlock (i.val+1) z y) = oldCoordinates e z := by
      unfold oldCoordinates
      congr 1
      funext a
      simp [G, e, GaussianVarianceGrid.replaceBlock, trialGaussianVarianceGrid, trialGridBlock]
    have hm : G.mass (i.val+1) = max D.s (S.m i.val) := by
      simp [G, trialGaussianVarianceGrid, trialGridMass, S, nativeGridScheme,
        Paper.parisiGridRSBScheme]
    let m := G.mass (i.val+1)
    let v := nativeFieldVariance D j r i
    let f := vectorRecursion S D.β (1-r) (oldCoordinates e z) l
    let x := nativePrefixField D j r i.val z
    have hIntegrand (y : GaussianVarianceGrid.Drivers (Fintype.card (TrialGridCoordinate D j))) :
        G.reversePotential r l (G.replaceBlock (i.val+1) z y) =
          f (fieldShift v x (fieldCoordinates e i y)) := by
      rw [ih (by omega), hi, hOld, nativePrefixField_replace]
    have hMeasure : Measurable (fun y : Field D.N => Real.exp (m * f (fieldShift v x y))) := by
      have hf := (vectorRecursion_lipschitz S D.β (1-r) (oldCoordinates e z) l).continuous
      have hs : Continuous (fieldShift v x) := by unfold fieldShift; fun_prop
      exact (Real.continuous_exp.comp (continuous_const.mul (hf.comp hs))).measurable
    change G.reversePotential r (l+1) z =
      vectorRecursion S D.β (1-r) (oldCoordinates e z) (l+1)
        (nativePrefixField D j r (K-(l+1)) z)
    rw [GaussianVarianceGrid.reversePotential, hi, hi']
    simp_rw [hIntegrand]
    rw [integral_of_measurePreserving (fieldCoordinates_law e i) hMeasure]
    change Real.log (vectorStepPartition v m f x) / m = _
    rw [vectorRecursion, hVar, hIndex]
    change Real.log (vectorStepPartition v m f x) / m = vectorColeHopfStep v (S.m i.val) f x
    by_cases hi0 : i.val = 0
    · have hv : v = 0 := by
        simp [v, hi0, nativeFieldVariance, nativeGridScheme, Paper.parisiGridRSBScheme]
      have hm0 : m ≠ 0 := by
        change G.mass (i.val+1) ≠ 0
        rw [hm]
        exact (D.floorRange.1.trans_le (le_max_left D.s (S.m i.val))).ne'
      rw [hv, vectorColeHopfStep_zero_variance]
      simp [vectorStepPartition, fieldShift, Real.log_exp, hm0]
    · have hmass : D.s ≤ S.m i.val := trialGridSchemeMass_ge_floor D j i.val (by omega)
      have hm' : m = S.m i.val := hm.trans (max_eq_right hmass)
      rw [← hm', vectorColeHopfStep, ite_eq_right (D.floorRange.1.trans_le (hm' ▸ hmass)).ne']

private theorem nativeGrid_root (D : Trial) (j : ℕ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (trialGaussianVarianceGrid D j).root r =
      FourPapersCommon.normalizedCGF (completionLaw D.N)
        (fun p => vectorMeasurePotential (trialGridProfile D j) D.β (1-r) p 0) D.s := by
  let G := trialGaussianVarianceGrid D j
  let K := trialGridBlocks j
  let e := trialGridEquiv D j
  have ht : 1-r ≤ 1 := sub_le_self 1 hr.1
  have hm : G.mass 0 = D.s := by
    simp [G, trialGaussianVarianceGrid, trialGridMass, Paper.parisiGridSchemeMass,
      max_eq_left D.floorRange.1.le]
  have hOld (z y : GaussianVarianceGrid.Drivers (Fintype.card (TrialGridCoordinate D j))) :
      oldCoordinates e (G.replaceBlock 0 z y) = oldCoordinates e y := by
    unfold oldCoordinates
    congr 1
    funext a
    simp [G, e, GaussianVarianceGrid.replaceBlock, trialGaussianVarianceGrid, trialGridBlock]
  have hPoint (y : GaussianVarianceGrid.Drivers (Fintype.card (TrialGridCoordinate D j))) :
      G.reversePotential r K (G.replaceBlock 0 0 y) =
        vectorMeasurePotential (trialGridProfile D j) D.β (1-r) (oldCoordinates e y) 0 := by
    have hzero : nativePrefixField D j r (K - K) (G.replaceBlock 0 0 y) = 0 := by
      unfold nativePrefixField
      rw [Nat.sub_self]
      apply Finset.sum_eq_zero
      intro i hi
      exact (Nat.not_lt_zero _ (Finset.mem_filter.mp hi).2).elim
    rw [nativeGrid_reversePotential_eq_recursion D j hr _ le_rfl, hOld,
      hzero, trialGridProfile, vectorMeasurePotential_grid_eq_finite _ _ _ _ ht]
    rfl
  have hMeas : Measurable (fun p : Couplings D.N × ℝ =>
      Real.exp (D.s * vectorMeasurePotential (trialGridProfile D j) D.β (1-r) p 0)) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_vectorMeasurePotential_joint (trialGridProfile D j) D.β (1-r) ht).comp
        (continuous_id.prodMk continuous_const)))).measurable
  rw [GaussianVarianceGrid.root, GaussianVarianceGrid.node]
  change G.reversePotential r (K+1) 0 = _
  rw [GaussianVarianceGrid.reversePotential, Nat.sub_self, hm]
  simp_rw [hPoint]
  rw [integral_of_measurePreserving (oldCoordinates_law e) hMeas,
    FourPapersCommon.normalizedCGF_of_ne _ _ D.floorRange.1.ne']
  rfl

public theorem W.K_1_3_grid_0bd472350b6e.main : FixedTrialFiniteGridRepresentationStatement := by
  intro D j
  refine ⟨trialGaussianVarianceGrid D j, trialGridEquiv D j, rfl, rfl, rfl, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_, fun r => trialGaussianVarianceGrid_varianceAt D j r a⟩ <;>
      simp [trialGaussianVarianceGrid]
  · intro r hr
    rw [fieldFunctional, vectorMeasureFunctional, nativeGrid_root D j hr, trialGridCompensator]
    ring

end SKUpper
