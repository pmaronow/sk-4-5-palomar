module
public import SKUpper.Statements.I.AffineVarianceConcavity
public import SKUpper.Statements.I.ProfileContinuity
public import SKUpper.Statements.I.QuantileTangentParts
import QuantitativePaper.VectorEuclideanCoordinates
import QuantitativePaper.VectorVarianceBounds
import QuantitativePaper.VectorColeHopfSignedMass
import QuantitativePaper.VectorProfileMeasure
import QuantitativeFollowup.QuantileWindowSupport

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators NNReal ENNReal

namespace SKUpper

open QuantitativePaper QuantitativeFollowup SpinGlass.Targets

private theorem freeRankEntropy_eq_normalizedCGF (D : Trial) :
    freeRankEntropy D =
      FourPapersCommon.normalizedCGF (completionLaw D.N)
        (fun p => vectorMeasurePotential D.profile.val D.β (oldTime D) p 0) D.s / (D.N : ℝ) := by
  unfold freeRankEntropy trialValue fieldFunctional oldTime fieldSpeed vectorMeasureFunctional
  simp only [cdf]
  ring

private theorem uniformCells {N : ℕ} (M : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (ν : Paper.ParisiMeasure) (f : Field N → ℝ) (L : ℝ≥0) (hf : LipschitzWith L f)
    (m : ℝ) (hm : 0 ≤ m) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ M)
    (hcell : ∀ i : ℕ, a ≤ i → i < b → Paper.parisiCDF ν ((i : ℝ) / M) = m) :
    vectorUniformGridCascade M c (Paper.parisiCDF ν) f (M - a) =
      vectorColeHopfStep (c * ((b : ℝ) - a) / M) m
        (vectorUniformGridCascade M c (Paper.parisiCDF ν) f (M - b)) := by
  induction d : b - a generalizing a with
  | zero =>
    have : a = b := by omega
    subst a
    funext x
    simp
  | succ d ih =>
    have ha : a < b := by omega
    rw [show M - a = (M - (a + 1)) + 1 by omega, vectorUniformGridCascade]
    rw [show M - 1 - (M - (a + 1)) = a by omega, hcell a le_rfl ha]
    rw [ih (by omega) (fun i hi => hcell i (by omega)) (by omega)]
    funext x
    rw [vectorColeHopfStep_semigroup _ L
      (vectorUniformGridCascade_lipschitz M c _ (Paper.parisiCDF_nonneg ν) f L hf _)
      m hm _ _ (div_nonneg hc (Nat.cast_nonneg _))
      (div_nonneg (mul_nonneg hc (sub_nonneg.mpr (by exact_mod_cast (show a + 1 ≤ b by omega))))
        (Nat.cast_nonneg _))]
    push_cast
    ring_nf

private def roundNode {k : ℕ} (S : RSBScheme k) (M i : ℕ) : ℕ :=
  ⌈(M : ℝ) * S.q i⌉₊

private def roundedScheme {k : ℕ} (S : RSBScheme k) (M : ℕ) (hM : 0 < M) :
    RSBScheme k where
  m := S.m
  m_zero := S.m_zero
  m_top := S.m_top
  m_mono := S.m_mono
  q i := (roundNode S M i : ℝ) / M
  q_zero := by simp [roundNode, S.q_zero]
  q_top := by simp [roundNode, S.q_top, Nat.cast_ne_zero.mpr hM.ne']
  q_mono i hi := by
    gcongr
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (S.q_mono i hi) (Nat.cast_nonneg _))

private theorem roundedScheme_error {k : ℕ} (S : RSBScheme k) (M : ℕ) (hM : 0 < M)
    {i : ℕ} (hi : i ≤ k + 2) :
    |(roundedScheme S M hM).q i - S.q i| ≤ 1 / (M : ℝ) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast hM
  have hq : 0 ≤ (M : ℝ) * S.q i := mul_nonneg hMp.le (S.q_nonneg hi)
  change |(⌈(M : ℝ) * S.q i⌉₊ : ℝ) / M - S.q i| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hMp).mpr
    (by simpa only [mul_comm] using Nat.le_ceil ((M : ℝ) * S.q i)))),
    sub_le_iff_le_add, div_le_iff₀ hMp]
  have hb := (Nat.ceil_lt_add_one hq).le
  rw [add_mul, div_mul_cancel₀ _ hMp.ne']
  linarith

private theorem roundedRecursion_grid {N k : ℕ} (S : RSBScheme k) (M : ℕ) (hM : 0 < M)
    (β t : ℝ) (ht : t ≤ 1) (p : Couplings N × ℝ) :
    vectorUniformGridCascade M ((1-t)*β^2) (Paper.parisiCDF (Paper.parisiSchemeMeasure S))
      (vectorTerminalPotential N β t p) M =
      vectorRecursion (roundedScheme S M hM) β t p (k+2) := by
  let A := roundNode S M
  let ν := Paper.parisiSchemeMeasure S
  let c := (1-t)*β^2
  let V := vectorUniformGridCascade M c (Paper.parisiCDF ν) (vectorTerminalPotential N β t p)
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg β)
  have htop : A (k+2) = M := by simp [A, roundNode, S.q_top]
  have hzero : A 0 = 0 := by simp [A, roundNode, S.q_zero]
  have hle {i : ℕ} (hi : i ≤ k + 2) : A i ≤ M := by
    apply Nat.ceil_le.mpr
    exact mul_le_of_le_one_right hM'.le (S.q_le_one hi)
  have hstep {i : ℕ} (hi : i ≤ k + 1) : A i ≤ A (i+1) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_left (S.q_mono i hi) hM'.le)
  have hmass {i : ℕ} (hi : i ≤ k+1) (d : ℕ) (hl : A i ≤ d) (hr : d < A (i+1)) :
      Paper.parisiCDF ν ((d : ℝ)/M) = S.m i := by
    apply Paper.parisiCDF_scheme_cell S hi
    refine ⟨(le_div_iff₀ hM').mpr ?_, (div_lt_iff₀ hM').mpr ?_⟩
    · simpa only [mul_comm] using (Nat.ceil_le.mp hl)
    · simpa only [mul_comm] using (Nat.lt_ceil.mp hr)
  have hmatch (j : ℕ) (hj : j ≤ k+2) :
      V (M - A (k+2-j)) = vectorRecursion (roundedScheme S M hM) β t p j := by
    induction j with
    | zero => simp [htop, V, vectorUniformGridCascade, vectorRecursion]
    | succ j ih =>
      let i := k+1-j
      have hi : i ≤ k+1 := Nat.sub_le _ _
      have hei : k+2-(j+1) = i := by omega
      have hei' : k+2-j = i+1 := by omega
      have h := uniformCells M c hc ν (vectorTerminalPotential N β t p) _
        (vectorTerminalPotential_lipschitz N β t p) (S.m i) (S.m_nonneg hi)
        (hstep hi) (hle (show i+1 ≤ k+2 by omega)) (hmass hi)
      change V (M - A i) = vectorColeHopfStep _ _ (V (M - A (i+1))) at h
      rw [hei, h, ← hei', ih (by omega), vectorRecursion]
      congr 1
      change c * ((A (k+2-j) : ℝ) - A i) / M =
        (1-t)*(β^2*((A (k+2-j) : ℝ)/M - (A (k+1-j) : ℝ)/M))
      rw [hei']
      dsimp only [c, i]
      ring
  simpa only [Nat.sub_self, hzero, Nat.sub_zero, V, c, ν] using hmatch (k+2) le_rfl

private theorem recursion_position_error {N k : ℕ} (S R : RSBScheme k) (hm : S.m = R.m)
    (β t : ℝ) (ht : t ≤ 1) (p : Couplings N × ℝ) (ε : ℝ)
    (he : ∀ i ≤ k+2, |S.q i - R.q i| ≤ ε) (j : ℕ) (hj : j ≤ k+2) (x : Field N) :
    |vectorRecursion S β t p j x - vectorRecursion R β t p j x| ≤
      (j : ℝ) * ((N : ℝ) * ((1-t)*β^2)) * ε := by
  induction j generalizing x with
  | zero => simp [vectorRecursion]
  | succ j ih =>
    let i := k+1-j
    let c := (1-t)*β^2
    let v := (1-t)*(β^2*(S.q (i+1) - S.q i))
    let w := (1-t)*(β^2*(R.q (i+1) - R.q i))
    let L := (Real.sqrt (N : ℝ)).toNNReal
    have hi : i ≤ k+1 := Nat.sub_le _ _
    have hi' : i+1 ≤ k+2 := by omega
    have hc : 0 ≤ c := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg β)
    have hv : 0 ≤ v := mul_nonneg (sub_nonneg.mpr ht)
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (S.q_mono i hi)))
    have hw : 0 ≤ w := mul_nonneg (sub_nonneg.mpr ht)
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (R.q_mono i hi)))
    have hd : |v-w| ≤ c*(ε+ε) := by
      rw [show v-w = c*((S.q (i+1)-R.q (i+1)) - (S.q i-R.q i)) by
        dsimp only [v, w, c]; ring, abs_mul, abs_of_nonneg hc]
      apply mul_le_mul_of_nonneg_left _ hc
      calc
        _ ≤ |S.q (i+1)-R.q (i+1)| + |S.q i-R.q i| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le (S.q (i+1)-R.q (i+1)) 0 (S.q i-R.q i)
        _ ≤ _ := add_le_add (he (i+1) hi') (he i (by omega))
    rw [vectorRecursion, vectorRecursion, show k+2-j = i+1 by omega,
      show k+1-j = i from rfl, ← hm]
    change |vectorColeHopfStep v (S.m i) (vectorRecursion S β t p j) x -
      vectorColeHopfStep w (S.m i) (vectorRecursion R β t p j) x| ≤ _
    calc
      _ ≤ |vectorColeHopfStep v (S.m i) (vectorRecursion S β t p j) x -
            vectorColeHopfStep v (S.m i) (vectorRecursion R β t p j) x| +
          |vectorColeHopfStep v (S.m i) (vectorRecursion R β t p j) x -
            vectorColeHopfStep w (S.m i) (vectorRecursion R β t p j) x| := abs_sub_le _ _ _
      _ ≤ (j : ℝ)*((N : ℝ)*c)*ε + (N : ℝ)/2*(c*(ε+ε)) := by
        apply add_le_add
        · exact abs_vectorColeHopfStep_comparison_all_mass _ _ L L
            (vectorRecursion_lipschitz S β t p j) (vectorRecursion_lipschitz R β t p j)
            v (S.m i) x x _ (fun _ => ih (by omega) _)
        · exact (vectorColeHopfStep_recursion_variance_abs_sub_le R β t p j (S.m i)
            ⟨S.m_nonneg hi, S.m_le_one hi⟩ w v hw hv x).trans
              (mul_le_mul_of_nonneg_left hd (by positivity))
      _ = _ := by rw [Nat.cast_succ]; dsimp only [c]; ring

private theorem measurePotential_scheme {N k : ℕ} (S : RSBScheme k) (β t : ℝ)
    (ht : t ≤ 1) (p : Couplings N × ℝ) (x : Field N) :
    vectorMeasurePotential (Paper.parisiSchemeMeasure S) β t p x =
      vectorRecursion S β t p (k+2) x := by
  let ν := Paper.parisiSchemeMeasure S
  have hM (j : ℕ) : 0 < vectorDyadicIndex j+1 := by omega
  have he (j : ℕ) : |vectorDyadicPotential ν β t j p x - vectorRecursion S β t p (k+2) x| ≤
      ((k+2 : ℕ) : ℝ)*((N : ℝ)*((1-t)*β^2))*(1 / (vectorDyadicIndex j+1 : ℕ)) := by
    rw [vectorDyadicPotential, vectorRecursion_grid_eq_uniform,
      roundedRecursion_grid S _ (hM j) β t ht p]
    exact recursion_position_error (roundedScheme S _ (hM j)) S rfl β t ht p _
      (fun _ hi => roundedScheme_error S _ (hM j) hi) _ le_rfl x
  have hzero : Tendsto (fun j : ℕ => 1 / (vectorDyadicIndex j+1 : ℕ) : ℕ → ℝ)
      atTop (𝓝 0) := by
    simp only [vectorDyadicIndex_add_one, Nat.cast_pow, Nat.cast_ofNat, ← one_div_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply tendsto_nhds_unique (tendsto_vectorDyadicPotential ν β t ht p x)
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) he (by
    simpa only [mul_zero] using (hzero.const_mul (((k+2 : ℕ) : ℝ)*((N : ℝ)*((1-t)*β^2)))))

private def movingScheme {k : ℕ} (A B : RSBScheme k) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : RSBScheme k where
  m := A.m
  m_zero := A.m_zero
  m_top := A.m_top
  m_mono := A.m_mono
  q i := (1-θ)*A.q i + θ*B.q i
  q_zero := by simp [A.q_zero, B.q_zero]
  q_top := by simp [A.q_top, B.q_top]
  q_mono i hi := add_le_add
    (mul_le_mul_of_nonneg_left (A.q_mono i hi) (sub_nonneg.mpr hθ.2))
    (mul_le_mul_of_nonneg_left (B.q_mono i hi) hθ.1)

private def coordinateBlock {N k : ℕ} : VectorGaussianIndex N k → Fin ((k+2)+1)
  | .inl _ => 0
  | .inr (j, _) => ⟨j.val+1, by omega⟩

private def coordinateCharacter {N k : ℕ} : VectorGaussianIndex N k → GaussianSpinCharacter N
  | .inl none => .constant
  | .inl (some e) => .bond e.val.1 e.val.2
  | .inr (_, i) => .site i

private def fieldVariance {k : ℕ} (D : Trial) (S : RSBScheme k) (i : ℕ) : ℝ :=
  (1-oldTime D)*(D.β^2*(S.q (i+1)-S.q i))

private def coordinateVariance {k : ℕ} (D : Trial) (S : RSBScheme k) :
    VectorGaussianIndex D.N k → ℝ
  | .inl none => oldTime D * D.β^2 / 2
  | .inl (some _) => oldTime D * D.β^2 / (D.N : ℝ)
  | .inr (j, _) => fieldVariance D S j

private theorem coordinateVariance_nonneg {k : ℕ} (D : Trial) (S : RSBScheme k)
    (i : VectorGaussianIndex D.N k) : 0 ≤ coordinateVariance D S i := by
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hρ : 0 ≤ 1-oldTime D := sub_nonneg.mpr (oldTimeBound D)
  cases i with
  | inl i => cases i <;> simp only [coordinateVariance] <;> positivity
  | inr i =>
    exact mul_nonneg hρ (mul_nonneg (sq_nonneg _)
      (sub_nonneg.mpr (S.q_mono i.1 (by have := i.1.isLt; omega))))

private theorem floor_le_one (D : Trial) : D.s ≤ 1 := by linarith [D.floorRange.2]

private def movingGrid {k J : ℕ} (D : Trial) (A B : RSBScheme k)
    (e : VectorGaussianIndex D.N k ≃ Fin J) : GaussianVarianceGrid D.N J (k+2) where
  mass b := max D.s (A.m (min (b-1) (k+1)))
  monotoneMass a b hab := max_le_max_left _ (A.m_mono' _ (min_le_right _ _) _
    (min_le_min_right _ (Nat.sub_le_sub_right hab _)))
  oldMass := by
    simpa [A.m_zero, max_eq_left D.floorRange.1.le] using D.floorRange
  spinMass := by simp [A.m_top, max_eq_right (floor_le_one D)]
  block i := coordinateBlock (e.symm i)
  character i := coordinateCharacter (e.symm i)
  left := 0
  right := 1
  orderedEndpoints := zero_le_one
  intercept i := coordinateVariance D A (e.symm i)
  slope i := coordinateVariance D B (e.symm i) - coordinateVariance D A (e.symm i)
  nonnegativeVariance θ hθ i := by
    let a := coordinateVariance D A (e.symm i)
    let b := coordinateVariance D B (e.symm i)
    change 0 ≤ a + (b-a)*θ
    rw [show a + (b-a)*θ = (1-θ)*a + θ*b by ring]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hθ.2) (coordinateVariance_nonneg D A _))
      (mul_nonneg hθ.1 (coordinateVariance_nonneg D B _))

private theorem movingGrid_variance {k J : ℕ} (D : Trial) (A B : RSBScheme k)
    (e : VectorGaussianIndex D.N k ≃ Fin J) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (i : VectorGaussianIndex D.N k) :
    (movingGrid D A B e).varianceAt θ (e i) = coordinateVariance D (movingScheme A B hθ) i := by
  simp only [GaussianVarianceGrid.varianceAt, movingGrid, Equiv.symm_apply_apply]
  cases i with
  | inl i => cases i <;> simp [coordinateVariance]
  | inr i => simp only [coordinateVariance, fieldVariance, movingScheme]; ring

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

private def prefixField {k J : ℕ} (D : Trial) (S : RSBScheme k)
    (e : VectorGaussianIndex D.N k ≃ Fin J) (p : ℕ) (z : GaussianVarianceGrid.Drivers J) : Field D.N :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (k+2) => i.val < p),
    Real.sqrt (fieldVariance D S i) • fieldCoordinates e i z

private theorem prefixField_replace {k J : ℕ} (D : Trial) (A B : RSBScheme k)
    (e : VectorGaussianIndex D.N k ≃ Fin J) (S : RSBScheme k) (i : Fin (k+2))
    (z y : GaussianVarianceGrid.Drivers J) :
    prefixField D S e (i.val+1) ((movingGrid D A B e).replaceBlock (i.val+1) z y) =
      fieldShift (fieldVariance D S i) (prefixField D S e i.val z) (fieldCoordinates e i y) := by
  classical
  have hset : (Finset.univ.filter (fun j : Fin (k+2) => j.val < i.val+1)) =
      insert i (Finset.univ.filter (fun j : Fin (k+2) => j.val < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hreplace (j : Fin (k+2)) :
      fieldCoordinates e j ((movingGrid D A B e).replaceBlock (i.val+1) z y) =
        if j.val = i.val then fieldCoordinates e j y else fieldCoordinates e j z := by
    by_cases hj : j.val = i.val <;>
      ext ℓ <;> simp [fieldCoordinates, GaussianVarianceGrid.replaceBlock, movingGrid,
        coordinateBlock, hj]
  simp only [prefixField, hset, Finset.sum_insert (by simp : i ∉
    Finset.univ.filter (fun j : Fin (k+2) => j.val < i.val)), hreplace, fieldShift]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl (fun j hj => by
    rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_filter.mp hj).2)])

private theorem gridEnergy_eq_terminal {k J : ℕ} (D : Trial) (A B : RSBScheme k)
    (e : VectorGaussianIndex D.N k ≃ Fin J) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (z : GaussianVarianceGrid.Drivers J) (σ : Configuration D.N) :
    (movingGrid D A B e).energy θ z σ =
      vectorTerminalExponent D.N D.β (oldTime D) (oldCoordinates e z)
        (prefixField D (movingScheme A B hθ) e (k+2) z) σ := by
  let S := movingScheme A B hθ
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hb : Real.sqrt (oldTime D * D.β^2 / (D.N : ℝ)) =
      D.β * Real.sqrt (oldTime D) * (1 / Real.sqrt (D.N : ℝ)) := by
    rw [Real.sqrt_div (mul_nonneg ht (sq_nonneg _)), Real.sqrt_mul ht,
      Real.sqrt_sq_eq_abs, abs_of_pos D.positiveBeta]
    ring
  have hc : Real.sqrt (oldTime D * D.β^2 / 2) =
      D.β * Real.sqrt (oldTime D) * Real.sqrt (1/2 : ℝ) := by
    rw [show oldTime D * D.β^2 / 2 = (oldTime D * D.β^2) * (1/2) by ring,
      Real.sqrt_mul (mul_nonneg ht (sq_nonneg _)), Real.sqrt_mul ht,
      Real.sqrt_sq_eq_abs, abs_of_pos D.positiveBeta]
    ring
  have hfield : fieldDot (prefixField D S e (k+2) z) σ =
      ∑ i : Fin (k+2), ∑ ℓ : Fin D.N,
        Real.sqrt (fieldVariance D S i) * z (e (.inr (i, ℓ))) * Paper.spinSign (σ ℓ) := by
    have hf : (Finset.univ.filter (fun i : Fin (k+2) => i.val < k+2)) = Finset.univ :=
      Finset.filter_true_of_mem (fun i _ => i.isLt)
    simp only [fieldDot, prefixField, hf, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul, fieldCoordinates, Finset.sum_mul]
    exact Finset.sum_comm
  unfold GaussianVarianceGrid.energy
  rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type]
  simp_rw [movingGrid_variance D A B e hθ]
  simp only [movingGrid, Equiv.symm_apply_apply,
    coordinateCharacter, GaussianSpinCharacter.eval, coordinateVariance, hb, hc, mul_one]
  rw [vectorTerminalExponent, hfield]
  dsimp only [oldCoordinates, flatCompletionCoordinates]
  unfold energy Paper.skHamiltonian
  simp only [zero_mul, add_zero]
  rw [mul_add, add_comm _ (D.β * _ * _)]
  congr 1
  have he : ∀ i : Edge D.N,
      D.β * Real.sqrt (oldTime D) * (1 / Real.sqrt (D.N : ℝ)) *
        z (e (.inl (some i))) * (Paper.spinSign (σ i.val.1) * Paper.spinSign (σ i.val.2)) =
      (D.β * Real.sqrt (oldTime D) * (1 / Real.sqrt (D.N : ℝ))) *
        (z (e (.inl (some i))) * Paper.spinSign (σ i.val.1) * Paper.spinSign (σ i.val.2)) := by
    intro i
    ring
  simp_rw [he, ← Finset.mul_sum]
  ring

private theorem integral_of_measurePreserving {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (h : MeasurePreserving f μ ν) {g : Y → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hg.aestronglyMeasurable]

private theorem reversePotential_eq_recursion {k J : ℕ} (D : Trial) (A B : RSBScheme k)
    (hAq : A.q 1 = 0) (hBq : B.q 1 = 0) (hA : D.s ≤ A.m 1)
    (e : VectorGaussianIndex D.N k ≃ Fin J) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (j : ℕ) (hj : j ≤ k+2) (z : GaussianVarianceGrid.Drivers J) :
    (movingGrid D A B e).reversePotential θ j z =
      vectorRecursion (movingScheme A B hθ) D.β (oldTime D) (oldCoordinates e z) j
        (prefixField D (movingScheme A B hθ) e (k+2-j) z) := by
  let S := movingScheme A B hθ
  let G := movingGrid D A B e
  induction j generalizing z with
  | zero =>
    simp only [GaussianVarianceGrid.reversePotential, vectorRecursion, Nat.sub_zero,
      vectorTerminalPotential, terminalPotential, terminalPartition]
    simp_rw [gridEnergy_eq_terminal D A B e hθ]
  | succ j ih =>
    let i : Fin (k+2) := ⟨k+1-j, by omega⟩
    have hi : k+2-j = i.val+1 := by dsimp [i]; omega
    have hi' : k+2-(j+1) = i.val := by dsimp [i]; omega
    have hOld (y : GaussianVarianceGrid.Drivers J) :
        oldCoordinates e (G.replaceBlock (i.val+1) z y) = oldCoordinates e z := by
      unfold oldCoordinates
      congr 1
      funext a
      simp [G, GaussianVarianceGrid.replaceBlock, movingGrid, coordinateBlock]
    have hm : G.mass (i.val+1) = max D.s (A.m i.val) := by
      simp [G, movingGrid, Nat.min_eq_left (show i.val ≤ k+1 from by have := i.isLt; omega)]
    let m := G.mass (i.val+1)
    let v := fieldVariance D S i
    let f := vectorRecursion S D.β (oldTime D) (oldCoordinates e z) j
    let x := prefixField D S e i.val z
    have hIntegrand (y : GaussianVarianceGrid.Drivers J) :
        G.reversePotential θ j (G.replaceBlock (i.val+1) z y) =
          f (fieldShift v x (fieldCoordinates e i y)) := by
      rw [ih (by omega), hi, hOld, prefixField_replace]
    have hMeasure : Measurable (fun y : Field D.N => Real.exp (m * f (fieldShift v x y))) := by
      have hf := (vectorRecursion_lipschitz S D.β (oldTime D) (oldCoordinates e z) j).continuous
      have hs : Continuous (fieldShift v x) := by unfold fieldShift; fun_prop
      exact (Real.continuous_exp.comp (continuous_const.mul (hf.comp hs))).measurable
    change G.reversePotential θ (j+1) z =
      vectorRecursion S D.β (oldTime D) (oldCoordinates e z) (j+1)
        (prefixField D S e (k+2-(j+1)) z)
    rw [GaussianVarianceGrid.reversePotential, hi, hi']
    simp_rw [hIntegrand]
    rw [integral_of_measurePreserving (fieldCoordinates_law e i) hMeasure]
    change Real.log (vectorStepPartition v m f x) / m = _
    rw [vectorRecursion, hi]
    change Real.log (vectorStepPartition v m f x) / m = vectorColeHopfStep v (A.m i.val) f x
    by_cases hi0 : i.val = 0
    · have hv : v = 0 := by simp [v, hi0, fieldVariance, S, movingScheme, A.q_zero, B.q_zero, hAq, hBq]
      have hm0 : m ≠ 0 := by
        change G.mass (i.val+1) ≠ 0
        rw [hm]
        exact (D.floorRange.1.trans_le (le_max_left D.s (A.m i.val))).ne'
      rw [hv, vectorColeHopfStep_zero_variance]
      simp [vectorStepPartition, fieldShift, Real.log_exp, hm0]
    · have hmass : D.s ≤ A.m i.val := hA.trans
        (A.m_mono' _ (by have := i.isLt; omega) 1 (by omega))
      have hm' : m = A.m i.val := hm.trans (max_eq_right hmass)
      rw [← hm', vectorColeHopfStep, ite_eq_right (D.floorRange.1.trans_le (hm' ▸ hmass)).ne']

private theorem movingGrid_root {k J : ℕ} (D : Trial) (A B : RSBScheme k)
    (hAq : A.q 1 = 0) (hBq : B.q 1 = 0) (hA : D.s ≤ A.m 1)
    (e : VectorGaussianIndex D.N k ≃ Fin J) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hfloor : Paper.parisiSchemeMeasure (movingScheme A B hθ) ∈ scalarFloor D.s) :
    (movingGrid D A B e).root θ / (D.N : ℝ) =
      freeRankEntropy (atProfile D ⟨Paper.parisiSchemeMeasure (movingScheme A B hθ), hfloor⟩) := by
  let S := movingScheme A B hθ
  let G := movingGrid D A B e
  have hm : G.mass 0 = D.s := by simp [G, movingGrid, A.m_zero, max_eq_left D.floorRange.1.le]
  have hOld (z y : GaussianVarianceGrid.Drivers J) :
      oldCoordinates e (G.replaceBlock 0 z y) = oldCoordinates e y := by
    unfold oldCoordinates
    congr 1
    funext a
    simp [G, GaussianVarianceGrid.replaceBlock, movingGrid, coordinateBlock]
  have hPoint (y : GaussianVarianceGrid.Drivers J) :
      G.reversePotential θ (k+2) (G.replaceBlock 0 0 y) =
        vectorMeasurePotential (Paper.parisiSchemeMeasure S) D.β (oldTime D) (oldCoordinates e y) 0 := by
    rw [reversePotential_eq_recursion D A B hAq hBq hA e hθ _ le_rfl, hOld,
      measurePotential_scheme _ _ _ (oldTimeBound D)]
    simp [prefixField, S]
  have hMeas : Measurable (fun p : Couplings D.N × ℝ =>
      Real.exp (D.s * vectorMeasurePotential (Paper.parisiSchemeMeasure S) D.β (oldTime D) p 0)) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_vectorMeasurePotential_joint (Paper.parisiSchemeMeasure S)
        D.β (oldTime D) (oldTimeBound D)).comp (continuous_id.prodMk continuous_const)))).measurable
  rw [freeRankEntropy_eq_normalizedCGF]
  change G.root θ / (D.N : ℝ) = FourPapersCommon.normalizedCGF (completionLaw D.N)
    (fun p => vectorMeasurePotential (Paper.parisiSchemeMeasure S) D.β (oldTime D) p 0) D.s / (D.N : ℝ)
  rw [GaussianVarianceGrid.root, GaussianVarianceGrid.node]
  change G.reversePotential θ ((k+2)+1) 0 / (D.N : ℝ) = _
  rw [GaussianVarianceGrid.reversePotential, Nat.sub_self, hm]
  simp_rw [hPoint]
  rw [integral_of_measurePreserving (oldCoordinates_law e) hMeas,
    FourPapersCommon.normalizedCGF_of_ne _ _ D.floorRange.1.ne']
  rfl

private def rankMesh (s : ℝ) (j : ℕ) : ℝ := (1-s)/((j+1 : ℕ) : ℝ)

private theorem rankMesh_pos (D : Trial) (j : ℕ) : 0 < rankMesh D.s j := by
  exact div_pos (by linarith [D.floorRange.2]) (by positivity)

private theorem rankMesh_mul_size (s : ℝ) (j : ℕ) :
    ((j+1 : ℕ) : ℝ) * rankMesh s j = 1-s := by
  unfold rankMesh
  field_simp

private def rankBin (s : ℝ) {j : ℕ} (i : Fin (j+1)) : Set ℝ :=
  Ioo ((i.val : ℝ)*rankMesh s j) (((i.val+1 : ℕ) : ℝ)*rankMesh s j)

private theorem rankBin_subset (D : Trial) {j : ℕ} (i : Fin (j+1)) :
    rankBin D.s i ⊆ Ioo 0 (1-D.s) := by
  intro w hw
  have h := rankMesh_pos D j
  have hi : i.val+1 ≤ j+1 := i.isLt
  refine ⟨(mul_nonneg (Nat.cast_nonneg _) h.le).trans_lt hw.1, hw.2.trans_le ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.le).trans_eq
    (rankMesh_mul_size D.s j)

private theorem sampleRanks (D : Trial) (j : ℕ) {P : ℝ → Prop}
    (hP : ∀ᵐ w ∂freeRanks D.s, P w) :
    ∃ w : Fin (j+1) → ℝ, ∀ i, w i ∈ rankBin D.s i ∧ P (w i) := by
  have hex (i : Fin (j+1)) : ∃ w, w ∈ rankBin D.s i ∧ P w := by
    have hpos : volume (rankBin D.s i) ≠ 0 := by
      rw [rankBin, Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      push_cast
      linarith [rankMesh_pos D j]
    apply Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    have hle : volume.restrict (rankBin D.s i) ≤ freeRanks D.s :=
      Measure.restrict_mono_set _ (rankBin_subset D i)
    exact ae_mono hle hP
  choose w hw using hex
  exact ⟨w, hw⟩

private theorem rankSamples_monotone (D : Trial) {j : ℕ} (w : Fin (j+1) → ℝ)
    (hw : ∀ i, w i ∈ rankBin D.s i) : Monotone w := by
  intro i l hil
  rcases eq_or_lt_of_le hil with rfl | h
  · exact le_rfl
  · have hil' : i.val+1 ≤ l.val := h
    exact (hw i).2.le.trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hil') (rankMesh_pos D j).le).trans
        (hw l).1.le)

private def rankScheme (D : Trial) (j : ℕ) (Q : Fin (j+1) → Level) (hQ : Monotone Q) :
    RSBScheme (j+1) where
  m
    | 0 => 0
    | i+1 => D.s + (min i (j+1) : ℕ) * rankMesh D.s j
  m_zero := rfl
  m_top := by
    change D.s + (min (j+1) (j+1) : ℕ) * rankMesh D.s j = 1
    rw [min_self, rankMesh_mul_size]
    ring
  m_mono i _ := by
    cases i with
    | zero => simpa using D.floorRange.1.le
    | succ i =>
      have hi : ((min i (j+1) : ℕ) : ℝ) ≤ ((min (i+1) (j+1) : ℕ) : ℝ) := by
        exact_mod_cast min_le_min_right (j+1) (Nat.le_succ i)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hi (rankMesh_pos D j).le)
  q
    | 0 => 0
    | 1 => 0
    | i+2 => if hi : i < j+1 then (Q ⟨i, hi⟩ : ℝ) else 1
  q_zero := rfl
  q_top := by
    change (if hi : j+1 < j+1 then (Q ⟨j+1, hi⟩ : ℝ) else 1) = 1
    simp
  q_mono i _ := by
    cases i with
    | zero => exact le_rfl
    | succ i =>
      cases i with
      | zero =>
        change 0 ≤ if hi : 0 < j+1 then (Q ⟨0, hi⟩ : ℝ) else (1 : ℝ)
        split
        · exact (Q _).property.1
        · exact zero_le_one
      | succ i =>
        change (if hi : i < j+1 then (Q ⟨i, hi⟩ : ℝ) else 1) ≤
          (if hi : i+1 < j+1 then (Q ⟨i+1, hi⟩ : ℝ) else 1)
        by_cases h : i+1 < j+1
        · rw [dite_eq_left (by omega : i < j+1), dite_eq_left h]
          exact hQ (Fin.mk_le_mk.mpr (Nat.le_succ _))
        · rw [dite_eq_right h]
          split
          · exact (Q _).property.2
          · exact le_rfl

private theorem rankCDF_le_iff (D : Trial) (μ : Profile D.s) {w x : ℝ}
    (hw : w ∈ Ioo 0 (1-D.s)) (hx : x ∈ Icc (0 : ℝ) 1) :
    canonicalFreeRank (atProfile D μ) w ≤ x ↔ D.s+w ≤ Paper.parisiCDF μ.val x := by
  have h : D.s+w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [D.floorRange.1, hw.1], by linarith [hw.2]⟩
  change parisiQuantile μ.val (D.s+w) ≤ x ↔ _
  rw [parisiQuantile_le_iff _ _ _ hx, quantileLevel_eq h]

private theorem rankScheme_CDFDistance {j : ℕ} (D : Trial) (μ : Profile D.s)
    (S : RSBScheme (j+1)) (hzero : S.q 1 = 0)
    (hm : ∀ i ≤ j+1, S.m (i+1) = D.s + (i : ℝ)*rankMesh D.s j)
    (w : Fin (j+1) → ℝ) (hw : ∀ i, w i ∈ rankBin D.s i)
    (hq : ∀ i : Fin (j+1), S.q (i.val+2) = canonicalFreeRank (atProfile D μ) (w i)) :
    Paper.parisiCDFDistance (Paper.parisiSchemeMeasure S) μ.val ≤ rankMesh D.s j := by
  have hpoint (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      |Paper.parisiCDF (Paper.parisiSchemeMeasure S) x - Paper.parisiCDF μ.val x| ≤
        rankMesh D.s j := by
    rcases eq_or_lt_of_le hx.2 with he | hlt
    · rw [he, Paper.parisiCDF_eq_one_of_one_le _ le_rfl,
        Paper.parisiCDF_eq_one_of_one_le _ le_rfl, sub_self, abs_zero]
      exact (rankMesh_pos D j).le
    have hex : ∃ n, x < S.q n := ⟨j+1+2, by rw [S.q_top]; exact hlt⟩
    let l := Nat.find hex
    have hl : x < S.q l := Nat.find_spec hex
    have hltop : l ≤ j+1+2 := Nat.find_min' hex (by rw [S.q_top]; exact hlt)
    have hl2 : 2 ≤ l := by
      by_contra! h
      interval_cases l <;> simp [S.q_zero, hzero, not_lt.mpr hx.1] at hl
    let i := l-2
    have hi : i ≤ j+1 := by omega
    have hjq : x < S.q (i+2) := by rwa [show i+2 = l by omega]
    have hprev : S.q (i+1) ≤ x := le_of_not_gt (Nat.find_min hex (show i+1 < l by omega))
    rw [Paper.parisiCDF_scheme_cell S (show i+1 ≤ j+1+1 by omega) ⟨hprev, hjq⟩, hm i hi, abs_le]
    constructor
    · rcases eq_or_lt_of_le hi with he | hi'
      · have ht : (i : ℝ)*rankMesh D.s j = 1-D.s := by rw [he, rankMesh_mul_size]
        linarith [Paper.parisiCDF_le_one μ.val x, (rankMesh_pos D j).le]
      · let r : Fin (j+1) := ⟨i, hi'⟩
        have hn := not_le.mpr hjq
        rw [hq r] at hn
        have h := lt_of_not_ge (fun hh => hn ((rankCDF_le_iff D μ (rankBin_subset D r (hw r)) hx).mpr hh))
        have hw' : w r < ((i+1 : ℕ) : ℝ)*rankMesh D.s j := (hw r).2
        push_cast at hw'
        linarith
    · by_cases hi0 : i = 0
      · simp only [hi0, Nat.cast_zero, zero_mul, add_zero]
        linarith [scalarFloor_cdf_lower μ.property hx.1, (rankMesh_pos D j).le]
      · let r : Fin (j+1) := ⟨i-1, by omega⟩
        have hq' : S.q (i+1) = canonicalFreeRank (atProfile D μ) (w r) := by
          rw [← hq r, show r.val+2 = i+1 by dsimp [r]; omega]
        have h := (rankCDF_le_iff D μ (rankBin_subset D r (hw r)) hx).mp (hq' ▸ hprev)
        have hw' : ((i-1 : ℕ) : ℝ)*rankMesh D.s j < w r := (hw r).1
        rw [Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one] at hw'
        linarith
  unfold Paper.parisiCDFDistance
  calc
    _ ≤ ∫ _ in (0 : ℝ)..1, rankMesh D.s j :=
      intervalIntegral.integral_mono_on zero_le_one
        (Paper.parisiCDF_abs_diff_intervalIntegrable _ _ _ _) intervalIntegrable_const hpoint
    _ = _ := by simp

private theorem entropy_profile_limit (h : VectorFieldProfileContinuityStatement) (D : Trial)
    (P : ℕ → Profile D.s)
    (hP : Tendsto (fun j => Paper.parisiCDFDistance (P j).val D.profile.val) atTop (𝓝 0)) :
    Tendsto (fun j => freeRankEntropy (atProfile D (P j))) atTop (𝓝 (freeRankEntropy D)) := by
  have hf := (h D P hP).2.2
  have hc : Tendsto (fun j => ∫ x in (0 : ℝ)..1, x * Paper.parisiCDF (P j).val x)
      atTop (𝓝 (∫ x in (0 : ℝ)..1, x * cdf D x)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun j => Paper.parisiCorrection_integral_sub_le (P j).val D.profile.val) hP
  exact hf.add (hc.const_mul (fieldSpeed D.β D.ρ / 2))

public theorem quantileTangentOrderedPositionUpdate_of_deps :
    AffineVarianceConcavityStatement → ProfileContinuityStatement →
      QuantileTangentOrderedPositionUpdateStatement := by
  intro hVariance hContinuity D μ path _ hPath
  classical
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a*x + b*y
  have hz : z ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  let E (θ w : ℝ) := canonicalFreeRank (atProfile D (path θ)) w =
    canonicalFreeRank D w + θ * freeRankVelocity D μ w
  have hE : ∀ᵐ w ∂freeRanks D.s, E x w ∧ E y w ∧ E z w :=
    (hPath.2.2 x hx).and ((hPath.2.2 y hy).and (hPath.2.2 z hz))
  choose w hw using fun j : ℕ => sampleRanks D j hE
  have hmono (j : ℕ) : Monotone (w j) := rankSamples_monotone D (w j) (fun i => (hw j i).1)
  let A (j : ℕ) := rankScheme D j (fun i => freeQuantile D (w j i))
    ((parisiFreeQuantile_monotone D.profile.val D.s).comp (hmono j))
  let B (j : ℕ) := rankScheme D j (fun i => freeQuantile (atProfile D μ) (w j i))
    ((parisiFreeQuantile_monotone μ.val D.s).comp (hmono j))
  let e (j : ℕ) := Fintype.equivFin (VectorGaussianIndex D.N (j+1))
  let G (j : ℕ) := movingGrid D (A j) (B j) (e j)
  let F (j : ℕ) (θ : ℝ) := (G j).root θ / (D.N : ℝ)
  have hfinite (j : ℕ) : ConcaveOn ℝ (Icc (0 : ℝ) 1) (F j) := hVariance D.positiveSize (G j)
  have hlim (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) (he : ∀ j i, E θ (w j i)) :
      Tendsto (fun j => F j θ) atTop (𝓝 (freeRankEntropy (atProfile D (path θ)))) := by
    let S (j : ℕ) := movingScheme (A j) (B j) hθ
    have hS0 (j : ℕ) : (S j).q 1 = 0 := by simp [S, movingScheme, A, B, rankScheme]
    have hSm (j i : ℕ) (hi : i ≤ j+1) :
        (S j).m (i+1) = D.s + (i : ℝ)*rankMesh D.s j := by
      change D.s + (min i (j+1) : ℕ)*rankMesh D.s j = _
      rw [Nat.min_eq_left hi]
    have hS1 (j : ℕ) : D.s ≤ (S j).m 1 := by
      rw [hSm j 0 (Nat.zero_le _)]
      simp
    have hSq (j : ℕ) (i : Fin (j+1)) :
        (S j).q (i.val+2) = canonicalFreeRank (atProfile D (path θ)) (w j i) := by
      rw [he j i]
      simp only [S, movingScheme, A, B, rankScheme, dite_eq_left i.isLt, freeRankVelocity]
      ring
    let P (j : ℕ) : Profile D.s := ⟨Paper.parisiSchemeMeasure (S j),
      parisiSchemeMeasure_mem_scalarFloor (S j) D.s D.floorRange.1.le (hS1 j) (hS0 j)⟩
    have hMesh : Tendsto (fun j => rankMesh D.s j) atTop (𝓝 0) := by
      simpa only [rankMesh, Nat.cast_add, Nat.cast_one, mul_one_div, mul_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1-D.s))
    have hDist : Tendsto (fun j => Paper.parisiCDFDistance (P j).val (path θ).val) atTop (𝓝 0) :=
      squeeze_zero (fun _ => Paper.parisiCDFDistance_nonneg _ _)
        (fun j => rankScheme_CDFDistance D (path θ) (S j) (hS0 j) (hSm j) (w j)
          (fun i => (hw j i).1) (hSq j)) hMesh
    have hC := entropy_profile_limit hContinuity.1 (atProfile D (path θ)) P hDist
    apply hC.congr
    intro j
    exact (movingGrid_root D (A j) (B j) rfl rfl (hS1 j) (e j) hθ (P j).property).symm
  have hxlim := hlim x hx (fun j i => (hw j i).2.1)
  have hylim := hlim y hy (fun j i => (hw j i).2.2.1)
  have hzlim := hlim z hz (fun j i => (hw j i).2.2.2)
  exact le_of_tendsto_of_tendsto ((hxlim.const_mul a).add (hylim.const_mul b)) hzlim
    (Eventually.of_forall fun j => (hfinite j).2 hx hy ha hb hab)

end SKUpper
