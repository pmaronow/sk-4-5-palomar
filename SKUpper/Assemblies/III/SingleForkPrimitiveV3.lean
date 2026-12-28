module
public import SKUpper.Statements.III.SingleForkPrimitiveV3
public import SKUpper.Assemblies.III.SingleForkPrimitiveV2

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SKUpper

private theorem partitionSum_le_of_variation {f : Level → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hvar : eVariationOn f physicalInterior ≤ ENNReal.ofReal B)
    {p : ℕ → Level} (hp : Monotone p) (hi : ∀ j, p j ∈ physicalInterior) (n : ℕ) :
    (∑ j ∈ Finset.range n, |f (p (j + 1)) - f (p j)|) ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  simpa only [edist_dist, Real.dist_eq] using (eVariationOn.sum_le (f := f) (n := n) hp hi).trans hvar

private theorem projection_bound (moving : MovingForkVariationStatement) (R : SingleForkProjectionTerm) :
    (∀ q : Level, |R.value q| ≤ R.budget) ∧
      eVariationOn (fun q : Level => R.value q) physicalInterior ≤ ENNReal.ofReal R.budget := by
  let _ := R.measurableSpace
  let _ := R.finite
  have h := moving R.Ω R.law R.filtration R.monotone R.subfield R.left R.right
  refine ⟨fun q => h.2.1 q, ?_⟩
  have hv := eVariationOn.comp_le_of_monotoneOn R.value (fun q : Level => (q : ℝ))
    (fun _ _ _ _ hab => hab) (fun q _ => q.property : MapsTo Subtype.val physicalInterior (Icc (0 : ℝ) 1))
  exact hv.trans (h.2.2 0 1)

private theorem orderedProjection_abs_le (moving : MovingForkVariationStatement)
    (R : SingleForkOrderedProjection) {q : Level} (hq : q ∈ physicalInterior) :
    |R.value q| ≤ R.budget := by
  have hnorm : 0 ≤ R.projection.budget := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [SingleForkOrderedProjection.value, abs_mul]
  refine (mul_le_mul (R.amplitude_bound q hq) ((projection_bound moving R.projection).1 q)
    (abs_nonneg _) R.amplitude_nonneg).trans ?_
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right R.variation_nonneg) hnorm

private theorem orderedProjection_partition_le (moving : MovingForkVariationStatement)
    (R : SingleForkOrderedProjection) {p : ℕ → Level}
    (hp : Monotone p) (hi : ∀ j, p j ∈ physicalInterior) (n : ℕ) :
    (∑ j ∈ Finset.range n, |R.value (p (j + 1)) - R.value (p j)|) ≤ R.budget := by
  let w := R.scalarWeight
  let c : Level → ℝ := fun q => R.projection.value q
  let A := R.scalarAmplitude
  let V := R.scalarVariation
  let B := R.projection.budget
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  obtain ⟨hc, hcvar⟩ := projection_bound moving R.projection
  have hcSum := partitionSum_le_of_variation hB hcvar hp hi n
  have hwSum := partitionSum_le_of_variation R.variation_nonneg R.variation_bound hp hi n
  have hstep (j : ℕ) : |R.value (p (j + 1)) - R.value (p j)| ≤
      A * |c (p (j + 1)) - c (p j)| + |w (p (j + 1)) - w (p j)| * B := by
    change |w (p (j + 1)) * c (p (j + 1)) - w (p j) * c (p j)| ≤ _
    rw [show w (p (j + 1)) * c (p (j + 1)) - w (p j) * c (p j) =
      w (p (j + 1)) * (c (p (j + 1)) - c (p j)) + (w (p (j + 1)) - w (p j)) * c (p j) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (R.amplitude_bound _ (hi _)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _))
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        (A * |c (p (j + 1)) - c (p j)| + |w (p (j + 1)) - w (p j)| * B) :=
      Finset.sum_le_sum fun j _ => hstep j
    _ = A * (∑ j ∈ Finset.range n, |c (p (j + 1)) - c (p j)|) +
        (∑ j ∈ Finset.range n, |w (p (j + 1)) - w (p j)|) * B := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    _ ≤ A * B + V * B :=
      add_le_add (mul_le_mul_of_nonneg_left hcSum R.amplitude_nonneg)
        (mul_le_mul_of_nonneg_right hwSum hB)
    _ = _ := by exact (add_mul A V B).symm

private theorem tupleProjection_abs_le (moving : MovingForkVariationStatement)
    (A : SingleForkTupleProjectionIntegral) {q : Level} (hq : q ∈ physicalInterior)
    (t : A.Tuple) : |A.value q t| ≤ A.budget t :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => orderedProjection_abs_le moving (A.piece t i) hq)

private theorem tupleProjection_partition_le (moving : MovingForkVariationStatement)
    (A : SingleForkTupleProjectionIntegral) {p : ℕ → Level}
    (hp : Monotone p) (hi : ∀ j, p j ∈ physicalInterior) (n : ℕ) (t : A.Tuple) :
    (∑ j ∈ Finset.range n, |A.value (p (j + 1)) t - A.value (p j) t|) ≤ A.budget t := by
  calc
    _ ≤ ∑ j ∈ Finset.range n, ∑ i,
        |(A.piece t i).value (p (j + 1)) - (A.piece t i).value (p j)| := by
      apply Finset.sum_le_sum
      intro j _
      simp only [SingleForkTupleProjectionIntegral.value, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j ∈ Finset.range n,
        |(A.piece t i).value (p (j + 1)) - (A.piece t i).value (p j)| := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      orderedProjection_partition_le moving (A.piece t i) hp hi n

private theorem tupleProjectionIntegral_le (moving : MovingForkVariationStatement)
    (A : SingleForkTupleProjectionIntegral) {f : Level → ℝ}
    (hBudget : Integrable A.budget A.creationLaw)
    (hActual : ∀ q ∈ physicalInterior, Integrable (A.value q) A.creationLaw ∧
      f q = ∫ t, A.value q t ∂A.creationLaw) {B : ℝ}
    (hPrice : (∫ t, A.budget t ∂A.creationLaw) ≤ B) :
    (∀ q ∈ physicalInterior, |f q| ≤ B) ∧ eVariationOn f physicalInterior ≤ ENNReal.ofReal B := by
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨hqInt, hqEq⟩ := hActual q hq
    rw [hqEq]
    exact abs_integral_le_integral_abs.trans
      ((integral_mono hqInt.abs hBudget (tupleProjection_abs_le moving A hq)).trans hPrice)
  · unfold eVariationOn
    refine iSup_le fun ⟨n, ⟨p, hp, hi⟩⟩ => ?_
    simp only [edist_dist, Real.dist_eq]
    rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    apply ENNReal.ofReal_le_ofReal
    let g (j : ℕ) (t : A.Tuple) := |A.value (p (j + 1)) t - A.value (p j) t|
    have hg (j : ℕ) : Integrable (g j) A.creationLaw :=
      ((hActual _ (hi _)).1.sub (hActual _ (hi _)).1).abs
    calc
      _ ≤ ∑ j ∈ Finset.range n, ∫ t, g j t ∂A.creationLaw := by
        apply Finset.sum_le_sum
        intro j _
        rw [(hActual _ (hi (j + 1))).2, (hActual _ (hi j)).2,
          ← integral_sub (hActual _ (hi (j + 1))).1 (hActual _ (hi j)).1]
        exact abs_integral_le_integral_abs
      _ = ∫ t, ∑ j ∈ Finset.range n, g j t ∂A.creationLaw :=
        (integral_finsetSum _ fun j _ => hg j).symm
      _ ≤ _ := (integral_mono (integrable_finsetSum _ fun j _ => hg j)
        hBudget (tupleProjection_partition_le moving A hp hi n)).trans hPrice

private theorem variation_add_le {s : Set Level} (f g : Level → ℝ) :
    eVariationOn (fun x => f x + g x) s ≤ eVariationOn f s + eVariationOn g s := by
  unfold eVariationOn at ⊢
  refine iSup_le fun p => ?_
  calc
    _ ≤ ∑ i ∈ Finset.range p.1,
        (edist (f (p.2.1 (i + 1))) (f (p.2.1 i)) + edist (g (p.2.1 (i + 1))) (g (p.2.1 i))) :=
      Finset.sum_le_sum fun i _ => edist_add_add_le _ _ _ _
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      exact add_le_add
        (eVariationOn.sum_le (f := f) p.2.2.1 p.2.2.2)
        (eVariationOn.sum_le (f := g) p.2.2.1 p.2.2.2)

theorem singleForkStationaritySingleSourcePrimitiveV3_of_deps
    (clock : VarianceMapTransportStatement) (moving : MovingForkVariationStatement)
    (sections : SingleForkBothFreshSectionsStatement)
    (distinct : SingleForkBothFreshDistinctTupleProjectionV3Statement)
    (reused : SingleForkBothFreshReusedTupleProjectionV3Statement) :
    SingleForkStationaritySingleSourcePrimitiveStatement := by
  apply singleForkStationaritySingleSourcePrimitive_of_interior_bound clock
  intro β hβ
  obtain ⟨C₀, k₀, hC₀, hk₀, N₀, h₀⟩ := distinct β hβ
  obtain ⟨C₁, k₁, hC₁, _, N₁, h₁⟩ := reused β hβ
  refine ⟨2 * (C₀ + C₁), max k₀ k₁, by positivity, hk₀.trans (le_max_left _ _), max N₀ N₁, ?_⟩
  intro D K tag hβD hN htag hD
  obtain ⟨A₀, int₀, eq₀, price₀⟩ := h₀ D K tag hβD ((le_max_left _ _).trans hN) htag hD
  obtain ⟨A₁, int₁, eq₁, price₁⟩ := h₁ D K tag hβD ((le_max_right _ _).trans hN) htag hD
  have hlog : 1 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) D.N] : (1 : ℝ) ≤ 2 + D.N)]
  have hdef : 0 ≤ paddedDefect D := add_nonneg
    (QuantitativePaper.vectorInterpolationDefect_nonneg D.positiveSize D.profile.val D.s
      D.β (oldTime D) (oldTimeBound D)) (sq_nonneg _)
  let B₀ := C₀ * logSize D.N ^ (max k₀ k₁) * paddedDefect D
  let B₁ := C₁ * logSize D.N ^ (max k₀ k₁) * paddedDefect D
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  have hB₁ : 0 ≤ B₁ := by dsimp [B₁]; positivity
  have hprice₀ : (∫ t, A₀.budget t ∂A₀.creationLaw) ≤ B₀ :=
    price₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)) hC₀.le) hdef)
  have hprice₁ : (∫ t, A₁.budget t ∂A₁.creationLaw) ≤ B₁ :=
    price₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)) hC₁.le) hdef)
  obtain ⟨abs₀, var₀⟩ := tupleProjectionIntegral_le moving A₀ int₀ eq₀ hprice₀
  obtain ⟨abs₁, var₁⟩ := tupleProjectionIntegral_le moving A₁ int₁ eq₁ hprice₁
  have heq {q : Level} (hq : q ∈ physicalInterior) :=
    singleForkBothFresh_eq_add sections (K := K) htag hD hq
  have hvar : eVariationOn (fun q => -oneOriginalBothFreshQuadratic D q) physicalInterior ≤
      ENNReal.ofReal (B₀ + B₁) := by
    have hneg : eVariationOn (fun q => -oneOriginalBothFreshQuadratic D q) physicalInterior =
        eVariationOn (oneOriginalBothFreshQuadratic D) physicalInterior := by
      simp only [eVariationOn, edist_neg_neg]
    rw [hneg, eVariationOn.congr (fun _ hq => heq hq), ENNReal.ofReal_add hB₀ hB₁]
    exact (variation_add_le _ _).trans (add_le_add var₀ var₁)
  dsimp only
  intro q hq
  have hpoint : |oneOriginalBothFreshQuadratic D q| ≤ B₀ + B₁ := by
    rw [heq hq]
    exact (abs_add_le _ _).trans (add_le_add (abs₀ q hq) (abs₁ q hq))
  simp only [abs_neg]
  calc
    _ ≤ ENNReal.ofReal (B₀ + B₁) + ENNReal.ofReal (B₀ + B₁) :=
      add_le_add (ENNReal.ofReal_le_ofReal hpoint) hvar
    _ = _ := by
      rw [← ENNReal.ofReal_add (add_nonneg hB₀ hB₁) (add_nonneg hB₀ hB₁)]
      congr 1
      dsimp [B₀, B₁]
      ring

end SKUpper
