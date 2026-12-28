module

public import SKUpper.Assemblies.III.CrossedReuseRanks
import all SKUpper.Assemblies.III.CrossedReuseRanks
public import SKUpper.Statements.III.SingleForkRankChartsV4
public import SKUpper.MarkedAdapters.SingleForkRealizedSectionsV4
import all SKUpper.Assemblies.III.SingleForkPrimitiveV2
import all SKUpper.Assemblies.III.SingleForkRankChartsV4
public import SKUpper.Assemblies.VI.ReservedAddressProductChartsV4
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open QuantitativePaper QuantitativeFollowup

namespace SKUpper.Route

private theorem integrable_of_abs_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  (integrable_const B).mono' hf.aestronglyMeasurable
    (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hB x)

private theorem abs_le_sqrt_mul_of_quadratic {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x y : ℝ, 0 ≤ x ^ 2 * a + 2 * x * y * c + y ^ 2 * b) :
    |c| ≤ Real.sqrt a * Real.sqrt b := by
  suffices hsq : c ^ 2 ≤ a * b by
    rw [← Real.sqrt_mul ha]
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  by_contra! hgt
  rcases ha.eq_or_lt with hzero | hpos
  · have hneg := mul_pos (show 0 < b + 2 by linarith) (show 0 < c ^ 2 by
      rw [← hzero, zero_mul] at hgt
      exact hgt)
    have he := h (-(b + 1)) c
    rw [← hzero] at he
    nlinarith only [he, hneg]
  · have hneg := mul_pos hpos (sub_pos.mpr hgt)
    nlinarith only [h c (-a), hneg]

private theorem geometricEnergy_variation {ι : Type*} [LinearOrder ι]
    (S : Set ι) (value left right : ι → ℝ) (D₁ D₂ : ℝ)
    (nonneg : ∀ q ∈ S, ∀ x y : ℝ,
      0 ≤ x ^ 2 * left q + 2 * x * y * value q + y ^ 2 * right q)
    (increases : ∀ x y : ℝ, MonotoneOn
      (fun q => x ^ 2 * left q + 2 * x * y * value q + y ^ 2 * right q) S)
    (cap₁ : ∀ q ∈ S, left q ≤ D₁) (cap₂ : ∀ q ∈ S, right q ≤ D₂) :
    (∀ q ∈ S, |value q| ≤ Real.sqrt D₁ * Real.sqrt D₂) ∧
      eVariationOn value S ≤ ENNReal.ofReal (Real.sqrt D₁ * Real.sqrt D₂) := by
  have leftNonneg (q) (hq : q ∈ S) : 0 ≤ left q := by simpa using nonneg q hq 1 0
  have rightNonneg (q) (hq : q ∈ S) : 0 ≤ right q := by simpa using nonneg q hq 0 1
  have leftMono : MonotoneOn left S := by simpa using increases 1 0
  have rightMono : MonotoneOn right S := by simpa using increases 0 1
  have capMul {a b : ℝ} (ha : a ≤ D₁) (hb : b ≤ D₂) :
      Real.sqrt a * Real.sqrt b ≤ Real.sqrt D₁ * Real.sqrt D₂ :=
    mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨fun q hq => (abs_le_sqrt_mul_of_quadratic (leftNonneg q hq) (rightNonneg q hq)
    (nonneg q hq)).trans (capMul (cap₁ q hq) (cap₂ q hq)), ?_⟩
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  let L := fun i => left (u (i + 1)) - left (u i)
  let R := fun i => right (u (i + 1)) - right (u i)
  have hL (i : ℕ) : 0 ≤ L i := sub_nonneg.mpr (leftMono (hus i) (hus (i + 1)) (hu (Nat.le_succ i)))
  have hR (i : ℕ) : 0 ≤ R i := sub_nonneg.mpr (rightMono (hus i) (hus (i + 1)) (hu (Nat.le_succ i)))
  calc
    (∑ i ∈ Finset.range n, edist (value (u (i + 1))) (value (u i))) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal (Real.sqrt (L i) * Real.sqrt (R i)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist, Real.dist_eq]
      apply ENNReal.ofReal_le_ofReal
      apply abs_le_sqrt_mul_of_quadratic (hL i) (hR i)
      intro x y
      have hinc := increases x y (hus i) (hus (i + 1)) (hu (Nat.le_succ i))
      dsimp [L, R] at *
      linarith only [hinc]
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, Real.sqrt (L i) * Real.sqrt (R i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (Real.sqrt_nonneg (L i)) (Real.sqrt_nonneg (R i)))]
    _ ≤ ENNReal.ofReal (Real.sqrt D₁ * Real.sqrt D₂) := by
      apply ENNReal.ofReal_le_ofReal
      refine (Real.sum_sqrt_mul_sqrt_le (Finset.range n) hL hR).trans ?_
      apply capMul
      · dsimp only [L]
        rw [Finset.sum_range_sub (fun i => left (u i))]
        linarith only [cap₁ (u n) (hus n), leftNonneg (u 0) (hus 0)]
      · dsimp only [R]
        rw [Finset.sum_range_sub (fun i => right (u i))]
        linarith only [cap₂ (u n) (hus n), rightNonneg (u 0) (hus 0)]

private theorem squareEnergy_le_of_kernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsFiniteMeasure μ] (κ : Kernel X Y) [IsMarkovKernel κ]
    (f : X → ℝ) (g : Y → ℝ) (hf : Integrable (fun x => f x ^ 2) μ)
    (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B)
    (hmean : ∀ᵐ x ∂μ, f x = ∫ y, g y ∂κ x) :
    (∫ x, f x ^ 2 ∂μ) ≤ ∫ y, g y ^ 2 ∂(κ ∘ₘ μ) := by
  have hgSq (ν : Measure Y) [IsFiniteMeasure ν] :
      Integrable (fun y => g y ^ 2) ν :=
    integrable_of_abs_bound (hg.pow_const 2) fun y => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB y) 2
  have hComp : Integrable (fun y => g y ^ 2) ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact hgSq _
  have hIter : Integrable (fun x => ∫ y, g y ^ 2 ∂κ x) μ := by
    simpa only [Kernel.const_apply] using hComp.integral_comp
  calc
    (∫ x, f x ^ 2 ∂μ) ≤ ∫ x, ∫ y, g y ^ 2 ∂κ x ∂μ := by
      apply integral_mono_ae hf hIter
      filter_upwards [hmean] with x hx
      rw [hx]
      exact (Even.convexOn_pow (𝕜 := ℝ) (even_two : Even (2 : ℕ))).map_integral_le
        (continuous_id.pow 2).continuousOn isClosed_univ (.of_forall fun _ => mem_univ _)
        (integrable_of_abs_bound hg hB) (hgSq (κ x))
    _ = ∫ y, g y ^ 2 ∂(κ ∘ₘ μ) := by
      rw [Measure.comp_eq_comp_const_apply]
      simpa only [Kernel.const_apply] using (Kernel.integral_comp hComp).symm

theorem singleForkPhysicalVariation_of_twoTime {ι X : Type*} [LinearOrder ι]
    [MeasurableSpace X] (s : Set ι) (μ : ι → Measure X)
    (f g : ι → X → ℝ) (value : ι → ℝ) {Bf Bg D₁ D₂ : ℝ}
    (finite : ∀ q ∈ s, IsFiniteMeasure (μ q))
    (hf : ∀ q ∈ s, Measurable (f q)) (hg : ∀ q ∈ s, Measurable (g q))
    (hBf : ∀ q ∈ s, ∀ x, |f q x| ≤ Bf) (hBg : ∀ q ∈ s, ∀ x, |g q x| ≤ Bg)
    (hvalue : ∀ q ∈ s, value q = ∫ x, f q x * g q x ∂μ q)
    (cap₁ : ∀ q ∈ s, (∫ x, (f q x)^2 ∂μ q) ≤ D₁)
    (cap₂ : ∀ q ∈ s, (∫ x, (g q x)^2 ∂μ q) ≤ D₂)
    (transport : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → ∃ κ : Kernel X X, IsMarkovKernel κ ∧
      μ b = κ ∘ₘ μ a ∧
      (∀ᵐ x ∂μ a, f a x = ∫ y, f b y ∂κ x) ∧
      (∀ᵐ x ∂μ a, g a x = ∫ y, g b y ∂κ x)) :
    (∀ q ∈ s, |value q| ≤ Real.sqrt D₁ * Real.sqrt D₂) ∧
      eVariationOn value s ≤ ENNReal.ofReal (Real.sqrt D₁ * Real.sqrt D₂) := by
  let left q := ∫ x, (f q x)^2 ∂μ q
  let right q := ∫ x, (g q x)^2 ∂μ q
  let energy (c d : ℝ) q x := c * f q x + d * g q x
  have hlinMeas c d q (hq : q ∈ s) : Measurable (energy c d q) :=
    ((hf q hq).const_mul c).add ((hg q hq).const_mul d)
  have hlinBound c d q (hq : q ∈ s) x : |energy c d q x| ≤ |c| * Bf + |d| * Bg := by
    dsimp only [energy]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hBf q hq x) (abs_nonneg c))
      (mul_le_mul_of_nonneg_left (hBg q hq x) (abs_nonneg d))
  have hlinSq q (hq : q ∈ s) c d : Integrable (fun x => (energy c d q x)^2) (μ q) := by
    let := finite q hq
    apply integrable_of_abs_bound ((hlinMeas c d q hq).pow_const 2)
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hlinBound c d q hq x) 2
  have henergy q (hq : q ∈ s) c d :
      (∫ x, (energy c d q x)^2 ∂μ q) =
        c ^ 2 * left q + 2 * c * d * value q + d ^ 2 * right q := by
    let := finite q hq
    have hfInt := integrable_of_abs_bound (μ := μ q) (hf q hq) (hBf q hq)
    have hfSq := integrable_of_abs_bound (μ := μ q) ((hf q hq).pow_const 2) (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBf q hq x) 2)
    have hgSq := integrable_of_abs_bound (μ := μ q) ((hg q hq).pow_const 2) (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBg q hq x) 2)
    have hfg : Integrable (fun x => f q x * g q x) (μ q) := by
      simpa only [mul_comm] using hfInt.bdd_mul (hg q hq).aestronglyMeasurable
        (.of_forall fun x => by simpa only [Real.norm_eq_abs] using hBg q hq x)
    have expand (x : X) :
        (energy c d q x)^2 = c ^ 2 * (f q x)^2 + (2 * c * d) * (f q x * g q x) +
          d ^ 2 * (g q x)^2 := by
      dsimp only [energy]
      ring
    simp_rw [expand]
    have hsum : Integrable (fun x => c ^ 2 * (f q x)^2 +
        (2 * c * d) * (f q x * g q x)) (μ q) :=
      (hfSq.const_mul (c ^ 2)).add (hfg.const_mul (2 * c * d))
    rw [integral_add hsum (hgSq.const_mul (d ^ 2)),
      integral_add (hfSq.const_mul (c ^ 2)) (hfg.const_mul (2 * c * d)),
      integral_const_mul, integral_const_mul, integral_const_mul, hvalue q hq]
  apply geometricEnergy_variation s value left right D₁ D₂ _ _ cap₁ cap₂
  · intro q hq c d
    rw [← henergy q hq]
    exact integral_nonneg fun x => sq_nonneg _
  · intro c d a ha b hb hab
    obtain ⟨κ, hMarkov, hμ, hfMean, hgMean⟩ := transport a ha b hb hab
    let := hMarkov
    let := finite a ha
    dsimp only
    rw [← henergy a ha, ← henergy b hb, hμ]
    apply squareEnergy_le_of_kernel (μ a) κ _ _ (hlinSq a ha c d)
      (hlinMeas c d b hb) (hlinBound c d b hb)
    filter_upwards [hfMean, hgMean] with x hx hy
    have hfInt := integrable_of_abs_bound (hf b hb) (hBf b hb) (μ := κ x)
    have hgInt := integrable_of_abs_bound (hg b hb) (hBg b hb) (μ := κ x)
    simp only [energy]
    rw [integral_add (hfInt.const_mul c) (hgInt.const_mul d), integral_const_mul,
      integral_const_mul, hx, hy]

theorem singleForkWeightedCell_variation {ι : Type*} [LinearOrder ι] {s : Set ι}
    {value weight : ι → ℝ} {A V B : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hvalue : ∀ q ∈ s, |value q| ≤ B)
    (hvalueVar : eVariationOn value s ≤ ENNReal.ofReal B)
    (hweight : ∀ q ∈ s, |weight q| ≤ A)
    (hweightVar : eVariationOn weight s ≤ ENNReal.ofReal V) :
    (∀ q ∈ s, |weight q * value q| ≤ A * B) ∧
      eVariationOn (fun q => weight q * value q) s ≤ ENNReal.ofReal ((A + V) * B) := by
  refine ⟨fun q hq => ?_, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hweight q hq) (hvalue q hq) (abs_nonneg _) hA
  have normBound {f : ι → ℝ} {T : ℝ} (h : ∀ q ∈ s, |f q| ≤ T) :
      ∀ q ∈ s, ‖f q‖ₑ ≤ ENNReal.ofReal T := by
    intro q hq
    rw [← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (h q hq)
  calc
    _ ≤ ENNReal.ofReal A * eVariationOn value s +
        ENNReal.ofReal B * eVariationOn weight s :=
      eVariationOn_fun_mul_le (normBound hweight) (normBound hvalue)
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal B + ENNReal.ofReal B * ENNReal.ofReal V :=
      by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_add (mul_nonneg hA hB) (mul_nonneg hB hV)]
      congr 1
      ring

private theorem variation_threshold_le (a b : ℕ) :
    eVariationOn (fun j : ℕ => if a ≤ j ∧ j ≤ b then (1 : ℝ) else 0) univ ≤ 2 := by
  let step (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0
  have mono : Monotone step := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · simp [step, hx, hx.trans hxy]
    · simp only [step, ite_eq_right hx]
      split <;> norm_num
  have nonneg (x : ℝ) : 0 ≤ step x := by simp only [step]; split <;> norm_num
  have bounded (x : ℝ) : step x ≤ 1 := by simp only [step]; split <;> norm_num
  have normBound (x : ℝ) : ‖step x‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal (nonneg x), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (bounded x)
  have varStep : eVariationOn step univ ≤ 1 := by
    rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup_le fun q => iSup_le fun _ => ?_
    rw [(mono.monotoneOn univ).eVariationOn_eq (mem_univ q.1) (mem_univ q.2),
      ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [nonneg q.1, bounded q.2])
  let lower (j : ℕ) := step ((j : ℝ) - a)
  let upper (j : ℕ) := step ((b : ℝ) - j)
  have varLower : eVariationOn lower univ ≤ 1 :=
    (eVariationOn.comp_le_of_monotoneOn step (fun j : ℕ => (j : ℝ) - a)
      (fun _ _ _ _ h => sub_le_sub_right (by exact_mod_cast h) _) (fun _ _ => mem_univ _)).trans varStep
  have varUpper : eVariationOn upper univ ≤ 1 :=
    (eVariationOn.comp_le_of_antitoneOn step (fun j : ℕ => (b : ℝ) - j)
      (fun _ _ _ _ h => sub_le_sub_left (by exact_mod_cast h) _) (fun _ _ => mem_univ _)).trans varStep
  have hsplit (j : ℕ) : (if a ≤ j ∧ j ≤ b then (1 : ℝ) else 0) = lower j * upper j := by
    by_cases h₁ : a ≤ j <;> by_cases h₂ : j ≤ b <;>
      simp [lower, upper, step, sub_nonneg, Nat.cast_le, h₁, h₂]
  rw [eVariationOn.congr fun j _ => hsplit j]
  exact (eVariationOn_fun_mul_le (s := univ) (f := lower) (g := upper)
    (fun j _ => normBound _) (fun j _ => normBound _)).trans (by
      simpa only [one_mul, one_add_one_eq_two] using add_le_add varUpper varLower)

theorem singleForkOrderedCell_indicator_variation {ι : Type*} [LinearOrder ι] {s : Set ι}
    (ordered : s.OrdConnected) (value : ι → ℝ) {A V : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V)
    (amplitude : ∀ q ∈ s, |value q| ≤ A)
    (variation : eVariationOn value s ≤ ENNReal.ofReal V) :
    (∀ q, |s.indicator value q| ≤ A) ∧
      eVariationOn (s.indicator value) univ ≤ ENNReal.ofReal (V + 2 * A) := by
  classical
  refine ⟨fun q => ?_, ?_⟩
  · by_cases hq : q ∈ s
    · simpa only [indicator_of_mem hq] using amplitude q hq
    · simpa only [indicator_of_notMem hq, abs_zero] using hA
  unfold eVariationOn
  refine iSup_le fun ⟨n, ⟨u, hu, _⟩⟩ => ?_
  dsimp only
  let chosen := (Finset.range (n + 1)).filter fun j => u j ∈ s
  have memChosen (j : ℕ) : j ∈ chosen ↔ j ≤ n ∧ u j ∈ s := by
    simp [chosen]
  by_cases h : chosen.Nonempty
  · let a := chosen.min' h
    let b := chosen.max' h
    have ha : a ∈ chosen := Finset.min'_mem chosen h
    have hb : b ∈ chosen := Finset.max'_mem chosen h
    have hab : a ≤ b := Finset.min'_le chosen _ hb
    have has : u a ∈ s := ((memChosen a).mp ha).2
    have hbs : u b ∈ s := ((memChosen b).mp hb).2
    let clip (j : ℕ) := max a (min j b)
    let trace (j : ℕ) := value (u (clip j))
    let mask (j : ℕ) : ℝ := if a ≤ j ∧ j ≤ b then 1 else 0
    have clipMem (j : ℕ) : u (clip j) ∈ s :=
      ordered.out has hbs ⟨hu (le_max_left _ _), hu (max_le hab (min_le_right _ _))⟩
    have htrace : eVariationOn trace (Iic n) ≤ ENNReal.ofReal V := by
      apply (eVariationOn.comp_le_of_monotoneOn value (u ∘ clip) ?_ (fun j _ => clipMem j)).trans variation
      intro j _ k _ hjk
      exact hu (max_le_max_left a (min_le_min_right b hjk))
    have hmask : eVariationOn mask (Iic n) ≤ 2 :=
      (eVariationOn.mono (f := mask) (subset_univ _)).trans (variation_threshold_le a b)
    have traceNorm (j : ℕ) : ‖trace j‖ₑ ≤ ENNReal.ofReal A := by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (amplitude _ (clipMem j))
    have maskNorm (j : ℕ) : ‖mask j‖ₑ ≤ 1 := by
      dsimp [mask]
      split <;> simp
    have eqTrace (j : ℕ) (hj : j ≤ n) : s.indicator value (u j) = mask j * trace j := by
      by_cases hs : u j ∈ s
      · have hj' : j ∈ chosen := (memChosen j).2 ⟨hj, hs⟩
        have h₁ : a ≤ j := Finset.min'_le chosen _ hj'
        have h₂ : j ≤ b := Finset.le_max' chosen _ hj'
        simp [indicator_of_mem hs, mask, trace, clip, h₁, h₂]
      · have hm : ¬ (a ≤ j ∧ j ≤ b) := fun hm => hs (ordered.out has hbs ⟨hu hm.1, hu hm.2⟩)
        simp [indicator_of_notMem hs, mask, hm]
    calc
      _ ≤ eVariationOn (fun j => s.indicator value (u j)) (Iic n) :=
        eVariationOn.sum_le_of_monotoneOn_Iic (u := id)
          (monotone_id.monotoneOn _) (fun _ hj => hj)
      _ = eVariationOn (fun j => mask j * trace j) (Iic n) := eVariationOn.congr eqTrace
      _ ≤ 1 * eVariationOn trace (Iic n) + ENNReal.ofReal A * eVariationOn mask (Iic n) :=
        eVariationOn_fun_mul_le (fun j _ => maskNorm j) (fun j _ => traceNorm j)
      _ ≤ ENNReal.ofReal V + ENNReal.ofReal A * 2 := by
        rw [one_mul]
        gcongr
      _ = ENNReal.ofReal (V + 2 * A) := by
        rw [← (show ENNReal.ofReal (2 : ℝ) = 2 by norm_num), ← ENNReal.ofReal_mul hA,
          ← ENNReal.ofReal_add hV (by positivity)]
        congr 1
        ring
  · have hnot (j : ℕ) (hj : j ≤ n) : u j ∉ s := fun hs => h ⟨j, (memChosen j).2 ⟨hj, hs⟩⟩
    have hzero : (∑ j ∈ Finset.range n,
        edist (s.indicator value (u (j + 1))) (s.indicator value (u j))) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [indicator_of_notMem (hnot _ (Nat.succ_le_of_lt hj)),
        indicator_of_notMem (hnot _ hj.le), edist_self]
    rw [hzero]
    exact bot_le

theorem singleForkWeightedCell_indicator_variation
    {ι : Type*} [LinearOrder ι] {s : Set ι} (ordered : s.OrdConnected)
    {value weight : ι → ℝ} {A V B : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hvalue : ∀ q ∈ s, |value q| ≤ B)
    (hvalueVar : eVariationOn value s ≤ ENNReal.ofReal B)
    (hweight : ∀ q ∈ s, |weight q| ≤ A)
    (hweightVar : eVariationOn weight s ≤ ENNReal.ofReal V) :
    (∀ q, |s.indicator (fun r => weight r * value r) q| ≤ A * B) ∧
      eVariationOn (s.indicator (fun r => weight r * value r)) univ ≤
        ENNReal.ofReal ((3 * A + V) * B) := by
  obtain ⟨amplitude, variation⟩ :=
    singleForkWeightedCell_variation hA hV hB hvalue hvalueVar hweight hweightVar
  simpa only [show (A + V) * B + 2 * (A * B) = (3 * A + V) * B by ring] using
    singleForkOrderedCell_indicator_variation ordered _ (mul_nonneg hA hB)
      (mul_nonneg (add_nonneg hA hV) hB) amplitude variation

def singleForkDistinctRankMass (D : Trial) : ℝ :=
  (∫ w, Real.sqrt (singleForkReplicaDefectV4 D (freeQuantile D w)) ∂freeRanks D.s) ^ 2

def singleForkNamedRankPrice (D : Trial) {n : ℕ} (first second : Fin n)
    (w : Fin n → ℝ) : ℝ :=
  Real.sqrt (singleForkReplicaDefectV4 D (freeQuantile D (w first))) *
    Real.sqrt (singleForkReplicaDefectV4 D (freeQuantile D (w second)))

theorem singleForkNamedRankPrice_nonneg (D : Trial) {n : ℕ} (first second : Fin n)
    (w : Fin n → ℝ) : 0 ≤ singleForkNamedRankPrice D first second w :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem singleForkNamedRankPrice_integral (D : Trial) (hρ : 0 < D.ρ) {n : ℕ}
    (first second : Fin n) (mask : Set (Fin n → ℝ)) :
    let law := (reservedRankLawV4 D n).restrict mask
    let price := singleForkNamedRankPrice D first second
    Integrable price law ∧
      (∫ w, price w ∂law) ≤ if first = second then defect D else singleForkDistinctRankMass D := by
  classical
  let ν := freeRanks D.s
  let μ := reservedRankLawV4 D n
  let law := μ.restrict mask
  let _ := Marked.freeRanks_finite D
  let d := singleForkReplicaDefectV4 D
  let root (w : ℝ) := Real.sqrt (d (freeQuantile D w))
  have hd : Measurable d := measurable_vectorConditionalReplicaDefect D.positiveSize
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' (sub_lt_self _ hρ)
  have hdNonneg (q : Level) : 0 ≤ d q :=
    (vectorConditionalReplicaDefect_bounds D.positiveSize _ _ _ _ _ _).1
  have hν : ν.real univ ≤ 1 := by
    rw [Measure.real_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (freeRanks_mass_le_one D)
  by_cases hsame : first = second
  · subst second
    simp only [ite_true]
    let eval (w : Fin n → ℝ) := freeQuantile D (w first)
    have hm : Measurable eval :=
      (parisiFreeQuantile_measurable D.profile.val D.s).comp (measurable_pi_apply first)
    have hmap : law.map eval ≤ freeMeasure D := rankTuple_marginal_le D mask first
    have hdi : Integrable d (freeMeasure D) := integrable_vectorInterpolationDefect
      D.positiveSize D.profile.val D.s D.β _ D.positiveBeta.ne' (sub_lt_self _ hρ)
    have heq : singleForkNamedRankPrice D first first = d ∘ eval :=
      funext fun w => Real.mul_self_sqrt (hdNonneg (eval w))
    rw [heq]
    refine ⟨(hdi.mono_measure hmap).comp_measurable hm, ?_⟩
    calc
      _ = ∫ q, d q ∂law.map eval :=
        (integral_map hm.aemeasurable hd.aestronglyMeasurable).symm
      _ ≤ ∫ q, d q ∂freeMeasure D :=
        integral_mono_measure hmap (.of_forall hdNonneg) hdi
      _ = defect D := rfl
  · simp only [ite_eq_right hsame]
    let I : Finset (Fin n) := {first, second}
    let f (i : Fin n) (w : ℝ) := if i ∈ I then root w else 1
    have hroot : Integrable root ν := by
      apply (integrable_const (2 : ℝ)).mono' ((hd.comp
        (parisiFreeQuantile_measurable D.profile.val D.s)).sqrt).aestronglyMeasurable
      refine .of_forall fun w => ?_
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact (Real.sqrt_le_iff).2 ⟨by norm_num, by
        norm_num
        exact (vectorConditionalReplicaDefect_bounds D.positiveSize _ _ _ _ _ _).2⟩
    have hfactor (u : Fin n → ℝ) :
        (∏ i, (if i ∈ I then u i else 1)) = u first * u second := by
      rw [← Finset.prod_subset (Finset.subset_univ I) (fun i _ hi => ite_eq_right hi),
        Finset.prod_congr rfl (fun i hi => ite_eq_left hi)]
      exact Finset.prod_pair hsame
    have hEq (w : Fin n → ℝ) :
        singleForkNamedRankPrice D first second w = ∏ i, f i (w i) :=
      (hfactor (fun i => root (w i))).symm
    have hf (i : Fin n) : Integrable (f i) ν := by
      by_cases hi : i ∈ I
      · simpa [f, hi] using hroot
      · simp [f, hi]
    have hFull : Integrable (singleForkNamedRankPrice D first second) μ := by
      rw [funext hEq]
      exact Integrable.fintype_prod hf
    refine ⟨hFull.mono_measure Measure.restrict_le_self, ?_⟩
    calc
      _ ≤ ∫ w, singleForkNamedRankPrice D first second w ∂μ :=
        integral_mono_measure Measure.restrict_le_self
          (.of_forall (singleForkNamedRankPrice_nonneg D first second)) hFull
      _ = ∏ i, ∫ w, f i w ∂ν := by
        rw [funext hEq]
        exact integral_fintype_prod_eq_prod (μ := fun _ => ν) f
      _ ≤ ∏ i : Fin n, if i ∈ I then (∫ w, root w ∂ν) else 1 := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact integral_nonneg fun w => by
            dsimp only [f]
            split
            · exact Real.sqrt_nonneg _
            · exact zero_le_one
        · intro i _
          by_cases hi : i ∈ I
          · simp [f, hi]
          · simpa [f, hi] using hν
      _ = singleForkDistinctRankMass D := by
        rw [hfactor, singleForkDistinctRankMass, pow_two]

private theorem integral_variation_le {ι X : Type*} [LinearOrder ι] [MeasurableSpace X]
    (law : Measure X) (s : Set ι) (row : ι → X → ℝ) (budget : X → ℝ)
    (budgetInt : Integrable budget law) {B : ℝ} (budgetCap : (∫ w, budget w ∂law) ≤ B)
    (sectionMeas : ∀ q ∈ s, AEStronglyMeasurable (row q) law)
    (rowBound : ∀ᵐ w ∂law, 0 ≤ budget w ∧ (∀ q ∈ s, |row q w| ≤ budget w) ∧
      eVariationOn (fun q => row q w) s ≤ ENNReal.ofReal (budget w)) :
    let value (q : ι) := ∫ w, row q w ∂law
    (∀ q ∈ s, |value q| ≤ B) ∧ eVariationOn value s ≤ ENNReal.ofReal B := by
  dsimp only
  have rowInt (q : ι) (hq : q ∈ s) : Integrable (row q) law :=
    budgetInt.mono' (sectionMeas q hq) <| rowBound.mono fun _ hw => by
      rw [Real.norm_eq_abs]
      exact hw.2.1 q hq
  refine ⟨fun q hq => abs_integral_le_integral_abs.trans
    ((integral_mono_ae (rowInt q hq).abs budgetInt
      (rowBound.mono fun _ hw => hw.2.1 q hq)).trans budgetCap), ?_⟩
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, ⟨p, hp, hs⟩⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  let diff (j : ℕ) (w : X) := |row (p (j + 1)) w - row (p j) w|
  have hdiff (j : ℕ) : Integrable (diff j) law :=
    ((rowInt _ (hs (j + 1))).sub (rowInt _ (hs j))).abs
  have hpart : ∀ᵐ w ∂law, (∑ j ∈ Finset.range n, diff j w) ≤ budget w := by
    filter_upwards [rowBound] with w hw
    apply (ENNReal.ofReal_le_ofReal_iff hw.1).mp
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
    simpa only [diff, edist_dist, Real.dist_eq] using
      (eVariationOn.sum_le (f := fun q => row q w) (n := n) hp hs).trans hw.2.2
  calc
    _ ≤ ∑ j ∈ Finset.range n, ∫ w, diff j w ∂law := by
      apply Finset.sum_le_sum
      intro j _
      rw [← integral_sub (rowInt _ (hs (j + 1))) (rowInt _ (hs j))]
      exact abs_integral_le_integral_abs
    _ = ∫ w, ∑ j ∈ Finset.range n, diff j w ∂law :=
      (integral_finsetSum _ fun j _ => hdiff j).symm
    _ ≤ _ :=
      (integral_mono_ae (integrable_finsetSum _ fun j _ => hdiff j) budgetInt hpart).trans budgetCap

theorem singleForkNamedRankVariation {D : Trial} (hρ : 0 < D.ρ) {n : ℕ}
    (first second : Fin n) (mask : Set (Fin n → ℝ)) {s : Set Level}
    (row : Level → (Fin n → ℝ) → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (jointMeas : Measurable (Function.uncurry row))
    (rowBound : ∀ᵐ w ∂((reservedRankLawV4 D n).restrict mask),
      (∀ q ∈ s, |row q w| ≤ C * singleForkNamedRankPrice D first second w) ∧
      eVariationOn (fun q => row q w) s ≤
        ENNReal.ofReal (C * singleForkNamedRankPrice D first second w)) :
    let value (q : Level) := ∫ w, row q w ∂((reservedRankLawV4 D n).restrict mask)
    let B := C * (if first = second then defect D else singleForkDistinctRankMass D)
    Measurable value ∧ (∀ q ∈ s, |value q| ≤ B) ∧
      eVariationOn value s ≤ ENNReal.ofReal B := by
  let law := (reservedRankLawV4 D n).restrict mask
  let price := singleForkNamedRankPrice D first second
  let _ := Marked.freeRanks_finite D
  let _ : IsFiniteMeasure law := by
    dsimp [law, reservedRankLawV4]
    infer_instance
  refine ⟨(jointMeas.stronglyMeasurable.integral_prod_right (ν := law)).measurable, ?_⟩
  obtain ⟨priceInt, priceCap⟩ := singleForkNamedRankPrice_integral D hρ first second mask
  exact integral_variation_le law s row (fun w => C * price w) (priceInt.const_mul C)
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left priceCap hC)
    (fun q _ => (jointMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (rowBound.mono fun w hw =>
      ⟨mul_nonneg hC (singleForkNamedRankPrice_nonneg D first second w), hw⟩)

def addressCreationRoster {v : ℕ} (name : ℕ) : AddressChoice v → List (ℕ × ℝ)
  | .inl _ => []
  | .inr (_, w) => [(name, w)]

def withinMoveCreationRoster {v k : ℕ} (name : ℕ) : WithinMove v k → List (ℕ × ℝ)
  | .oldPair .. => []
  | .oldFresh _ a | .same a => addressCreationRoster name a
  | .separate a b => addressCreationRoster name a ++ addressCreationRoster (name + 1) b
  | .branch a w => addressCreationRoster name a ++ [(name + 1, w)]

private theorem addressCreationRoster_ranks {v : ℕ} (name : ℕ) (a : AddressChoice v) :
    (addressCreationRoster name a).map Prod.snd = choiceRanks a := by
  rcases a with a | ⟨a,w⟩ <;> rfl

private theorem withinMoveCreationRoster_ranks {v k : ℕ} (name : ℕ) (u : WithinMove v k) :
    (withinMoveCreationRoster name u).map Prod.snd = u.creationRanks := by
  cases u <;> simp [withinMoveCreationRoster, WithinMove.creationRanks, addressCreationRoster_ranks]

private theorem newChoiceMark_creation {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {name : ℕ} {i : Fin (B.after.vertices+1)} {a : AddressChoice H.vertices}
    (hLoc : Located B (choiceAddress D H.skeleton a) i) (ha : legalChoice D H.skeleton a)
    {m : HistoryMark B.after.vertices} {w : ℝ}
    (hm : m ∈ newChoiceMark name i a) (hw : m.rank = some w) :
    (m.name,w) ∈ addressCreationRoster name a ∧ B.after.skeleton.level m.vertex = freeQuantile D w := by
  rcases a with j | ⟨j,r⟩
  · simp [newChoiceMark] at hm
  · simp only [newChoiceMark, List.mem_singleton] at hm
    subst m
    change some r = some w at hw
    cases Option.some.inj hw
    have ht := B.keep.same_time _ ha.2
    rw [show B.keep.point (j, freeQuantile D w) = (i, B.after.skeleton.level i) from hLoc] at ht
    exact ⟨by simp [addressCreationRoster], ht⟩

private theorem identifyAppendRank {D : Trial} {k : ℕ} {H : HistoryTree k}
    {B : AddressedAppend H} {extra : List (HistoryMark B.after.vertices)} {L : List (ℕ × ℝ)}
    (hB : AppendMarks B extra) (hExtra : ∀ m ∈ extra, ∀ w, m.rank = some w →
      (m.name,w) ∈ L ∧ B.after.skeleton.level m.vertex = freeQuantile D w)
    {m : HistoryMark B.after.vertices} {w : ℝ} (hm : m ∈ B.after.marks) (hw : m.rank = some w) :
    (∃ n ∈ H.marks, n.name = m.name ∧ n.rank = some w ∧
      B.after.skeleton.level m.vertex = H.skeleton.level n.vertex) ∨
    ((m.name,w) ∈ L ∧ B.after.skeleton.level m.vertex = freeQuantile D w) := by
  rw [hB.2, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
    exact Or.inl ⟨n, hn, rfl, hw, by
      have h := B.keep.same_time (n.vertex, H.skeleton.level n.vertex) (Or.inl rfl)
      rwa [B.keep.keep_vertex] at h⟩
  · exact Or.inr (hExtra m hm w hw)

private theorem appendRank_creation {D : Trial} {k : ℕ} {H : HistoryTree k}
    {A : AddressedSource D H} (hA : CanonicalAppendGeometry A) (u : WithinMove H.vertices k)
    (hu : legalMove D H.skeleton u)
    {m : HistoryMark (u.apply A).after.vertices} {w : ℝ}
    (hm : m ∈ (u.apply A).after.marks) (hw : m.rank = some w) :
    (∃ n ∈ H.marks, n.name = m.name ∧ n.rank = some w ∧
      (u.apply A).after.skeleton.level m.vertex = H.skeleton.level n.vertex) ∨
    ((m.name,w) ∈ withinMoveCreationRoster H.nextMark u ∧
      (u.apply A).after.skeleton.level m.vertex = freeQuantile D w) := by
  cases u with
  | oldPair a b hab =>
    exact identifyAppendRank (hA.1 a b hab).2.2.2 (by simp) hm hw
  | oldFresh a b =>
    obtain ⟨i, hi, _, _, _, h⟩ := hA.2.1 a b hu
    exact identifyAppendRank h (fun _ hb _ hr => newChoiceMark_creation hi hu hb hr) hm hw
  | separate b c =>
    obtain ⟨i, j, hi, hj, _, _, _, _, h⟩ := hA.2.2.1 b c hu.1 hu.2
    refine identifyAppendRank h (fun n hn r hr => ?_) hm hw
    rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨hx, ht⟩ := newChoiceMark_creation hi hu.1 hn hr
      exact ⟨List.mem_append.2 (Or.inl hx), ht⟩
    · obtain ⟨hx, ht⟩ := newChoiceMark_creation hj hu.2 hn hr
      exact ⟨List.mem_append.2 (Or.inr hx), ht⟩
  | same b =>
    obtain ⟨i, hi, _, _, _, _, h⟩ := hA.2.2.2.1 b hu
    exact identifyAppendRank h (fun _ hb _ hr => newChoiceMark_creation hi hu hb hr) hm hw
  | branch b r =>
    obtain ⟨i, j, hi, _, hj, _, _, _, _, _, _, h⟩ := hA.2.2.2.2.1 b r hu.1 hu.2.1 hu.2.2
    refine identifyAppendRank h (fun n hn x hx => ?_) hm hw
    rcases List.mem_append.1 hn with hn | hn
    · obtain ⟨hw, ht⟩ := newChoiceMark_creation hi hu.1 hn hx
      exact ⟨List.mem_append.2 (Or.inl hw), ht⟩
    · simp only [List.mem_singleton] at hn
      subst n
      change some r = some x at hx
      cases Option.some.inj hx
      exact ⟨List.mem_append.2 (Or.inr (by simp)), hj⟩

def singleForkAppendCreationRoster {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (u : A.FirstChoice) (v : A.SecondChoice u) : List (ℕ × ℝ) :=
  withinMoveCreationRoster A.base.nextMark u ++ withinMoveCreationRoster (u.apply A.first).after.nextMark v

theorem singleForkAppendCreationRoster_ranks {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (u : A.FirstChoice) (v : A.SecondChoice u) :
    (singleForkAppendCreationRoster A u v).map Prod.snd = u.creationRanks ++ v.creationRanks := by
  simp [singleForkAppendCreationRoster, withinMoveCreationRoster_ranks]

private theorem drawnOrigin_creation {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (hBase : ∀ m ∈ A.base.marks, m.rank = none) (u : A.FirstChoice) (v : A.SecondChoice u)
    (hu : legalMove D A.base.skeleton u) (hv : legalMove D (u.apply A.first).after.skeleton v)
    (ab : Fin (A.summand u v).arity × Fin (A.summand u v).arity)
    {name : ℕ} {w : ℝ} (h : (A.summand u v).history.testedOrigin ab = .drawn name w) :
    (name, w) ∈ singleForkAppendCreationRoster A u v ∧
    pairMeet (A.summand u v).history.original ab = freeQuantile D w := by
  let X := A.summand u v
  obtain ⟨m, hm, hName, hRank, hVertex⟩ := testedOrigin_mark h
  have hMeet : pairMeet X.history.original ab = X.history.skeleton.level m.vertex := by
    rw [hVertex, testedVertex_level]
  unfold singleForkAppendCreationRoster
  rcases appendRank_creation (A.secondGeometry u) v hv hm hRank with
    ⟨n, hn, hnm, hnRank, hLevel⟩ | ⟨hNew, hLevel⟩
  · rcases appendRank_creation A.firstGeometry u hu hn hnRank with
      ⟨o, ho, _, hoRank, _⟩ | ⟨hNew, hLevel'⟩
    · rw [hBase o ho] at hoRank
      cases hoRank
    · exact ⟨List.mem_append.2 (Or.inl (hnm.trans hName ▸ hNew)),
        hMeet.trans (hLevel.trans hLevel')⟩
  · exact ⟨List.mem_append.2 (Or.inr (hName ▸ hNew)), hMeet.trans hLevel⟩

theorem singleForkTestedCreationCoordinates {D : Trial} {k : ℕ} (A : ConnectedAppends D k)
    (hBase : ∀ m ∈ A.base.marks, m.rank = none) (u : A.FirstChoice) (v : A.SecondChoice u)
    (hu : legalMove D A.base.skeleton u) (hv : legalMove D (u.apply A.first).after.skeleton v)
    {name₁ name₂ : ℕ} {w₁ w₂ : ℝ}
    (hFirst : (A.summand u v).history.testedOrigin (A.summand u v).first = .drawn name₁ w₁)
    (hSecond : (A.summand u v).history.testedOrigin (A.summand u v).second = .drawn name₂ w₂) :
    let X := A.summand u v
    let roster := singleForkAppendCreationRoster A u v
    ∃ i j : Fin roster.length, (i = j ↔ name₁ = name₂) ∧
      roster.get i = (name₁, w₁) ∧ roster.get j = (name₂, w₂) ∧
      pairMeet X.history.original X.first = freeQuantile D w₁ ∧
      pairMeet X.history.original X.second = freeQuantile D w₂ := by
  dsimp only
  obtain ⟨h₁, meet₁⟩ := drawnOrigin_creation A hBase u v hu hv (A.summand u v).first hFirst
  obtain ⟨h₂, meet₂⟩ := drawnOrigin_creation A hBase u v hu hv (A.summand u v).second hSecond
  obtain ⟨i, hi⟩ := List.get_of_mem h₁
  by_cases same : name₁ = name₂
  · let X := A.summand u v
    obtain ⟨m, hm, nameM, rankM, _⟩ := testedOrigin_mark hFirst
    obtain ⟨n, hn, nameN, rankN, _⟩ := testedOrigin_mark hSecond
    have markSame := X.history.marksNamed m hm n hn (nameM.trans (same.trans nameN.symm))
    have rankSame : w₁ = w₂ := Option.some.inj (rankM.symm.trans (markSame ▸ rankN))
    exact ⟨i, i, iff_of_true rfl same, hi, by rw [hi, same, rankSame], meet₁, meet₂⟩
  · obtain ⟨j, hj⟩ := List.get_of_mem h₂
    have coordNe : i ≠ j := fun h => same (congrArg Prod.fst (hi.symm.trans (h ▸ hj)))
    exact ⟨i, j, iff_of_false coordNe same, hi, hj, meet₁, meet₂⟩

theorem singleForkBase_marks_unpaid {D : Trial} {q : Level} (A : singleForkAppendsChoice D q) :
    ∀ m ∈ A.val.base.marks, m.rank = none := by
  intro m hm
  obtain ⟨n, hn, hName, hRank, _⟩ := A.property.2.1
  have hm₀ := A.val.base.marksBelow m hm
  rw [A.property.2.2] at hm₀
  have hmName : m.name = 0 := by omega
  rw [A.val.base.marksNamed m hm n hn (hmName.trans hName.symm), hRank]

theorem singleForkRankMask_pos (D : Trial) {n : ℕ} {mask : Set (Fin n → ℝ)}
    (left right : Fin n → ℝ)
    (inside : ∀ i, 0 ≤ left i ∧ left i < right i ∧ right i ≤ 1 - D.s)
    (contained : Set.pi univ (fun i => Ioo (left i) (right i)) ⊆ mask) :
    0 < (reservedRankLawV4 D n).restrict mask univ := by
  let _ := Marked.freeRanks_finite D
  rw [Measure.restrict_apply_univ]
  refine lt_of_lt_of_le ?_ (measure_mono contained)
  rw [reservedRankLawV4, Measure.pi_pi]
  apply CanonicallyOrderedAdd.prod_pos.mpr
  intro i _
  have sub : Ioo (left i) (right i) ⊆ Ioo 0 (1 - D.s) :=
    Ioo_subset_Ioo (inside i).1 (inside i).2.2
  rw [freeRanks, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr sub,
    Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (inside i).2.1)

theorem singleForkDistinctRankMass_le_defect (D : Trial) (hρ : 0 < D.ρ) :
    singleForkDistinctRankMass D ≤ defect D := by
  let ν := freeRanks D.s
  let _ := Marked.freeRanks_finite D
  let d := singleForkReplicaDefectV4 D
  let root (w : ℝ) := Real.sqrt (d (freeQuantile D w))
  have hd : Measurable d := measurable_vectorConditionalReplicaDefect D.positiveSize
    D.profile.val D.β (oldTime D) D.s D.positiveBeta.ne' (sub_lt_self _ hρ)
  have hdNonneg (q : Level) : 0 ≤ d q :=
    (vectorConditionalReplicaDefect_bounds D.positiveSize _ _ _ _ _ _).1
  have hdInt : Integrable d (freeMeasure D) := integrable_vectorInterpolationDefect
    D.positiveSize D.profile.val D.s D.β _ D.positiveBeta.ne' (sub_lt_self _ hρ)
  have hm : Measurable (freeQuantile D) :=
    parisiFreeQuantile_measurable D.profile.val D.s
  have hmap : ν.map (freeQuantile D) = freeMeasure D :=
    parisiFreeQuantile_printed_open_map D.profile.val D.s
  have hsquare : (fun w => (root w)^2) = d ∘ freeQuantile D :=
    funext fun w => Real.sq_sqrt (hdNonneg (freeQuantile D w))
  have hLp : MemLp root 2 ν :=
    (memLp_two_iff_integrable_sq ((hd.comp hm).sqrt.aestronglyMeasurable)).2
      (hsquare.symm ▸ (hmap.symm ▸ hdInt).comp_measurable hm)
  have hD : (∫ w, (root w)^2 ∂ν) = defect D := by
    rw [hsquare]
    change (∫ w, d (freeQuantile D w) ∂ν) = defect D
    rw [← integral_map hm.aemeasurable hd.aestronglyMeasurable, hmap]
    rfl
  have hν : ν.real univ ≤ 1 := by
    rw [Measure.real_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (freeRanks_mass_le_one D)
  have hA : 0 ≤ ∫ w, root w ∂ν := integral_nonneg fun _ => Real.sqrt_nonneg _
  have hCauchy := l2_product_integral_abs_le hLp (memLp_const (μ := ν) (1 : ℝ))
  simp only [mul_one, one_pow, hD, integral_const, smul_eq_mul, abs_of_nonneg hA] at hCauchy
  have hI : (∫ w, root w ∂ν) ≤ Real.sqrt (defect D) :=
    hCauchy.trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hν))
  exact (pow_le_pow_left₀ hA hI 2).trans_eq
    (Real.sq_sqrt (vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _))

theorem singleForkSelectedPrimitivePrice {D : Trial} (clock : VarianceClockGeometry D)
    (S : SingleForkRealizedSourceV4 D) {B₀ B₁ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁)
    (h₀ : (∀ q ∈ physicalInterior, |S.freshComponent false q| ≤ B₀) ∧
      eVariationOn (S.freshComponent false) physicalInterior ≤ ENNReal.ofReal B₀)
    (h₁ : (∀ q ∈ physicalInterior, |S.freshComponent true q| ≤ B₁) ∧
      eVariationOn (S.freshComponent true) physicalInterior ≤ ENNReal.ofReal B₁)
    (sections : ∀ q ∈ physicalInterior, ∀ reuse : Bool,
      Marked.singleForkMaskIntegrableV4 D (S.appends q) reuse) :
    ∃ P : Level → ℝ, Measurable P ∧
      (∀ q ∈ physicalInterior, P (varianceMap D q) = -S.bothFresh q) ∧
      ∀ w, ENNReal.ofReal |P w| + eVariationOn P univ ≤ ENNReal.ofReal (4 * (B₀ + B₁)) := by
  let f (q : Level) := -(S.freshComponent false q + S.freshComponent true q)
  let B := B₀ + B₁
  have hB : 0 ≤ B := add_nonneg hB₀ hB₁
  have hamp (q : Level) (hq : q ∈ physicalInterior) : |f q| ≤ B := by
    dsimp only [f, B]
    rw [abs_neg]
    exact (abs_add_le _ _).trans (add_le_add (h₀.1 q hq) (h₁.1 q hq))
  have hVar : eVariationOn f physicalInterior ≤ ENNReal.ofReal B := by
    change eVariationOn (fun q => -(S.freshComponent false q + S.freshComponent true q))
      physicalInterior ≤ _
    have negVar {g : Level → ℝ} : eVariationOn (fun q => -g q) physicalInterior =
        eVariationOn g physicalInterior := by simp only [eVariationOn, edist_neg_neg]
    rw [negVar, show ENNReal.ofReal B = ENNReal.ofReal B₀ + ENNReal.ofReal B₁ from
      ENNReal.ofReal_add hB₀ hB₁]
    exact (variation_add_le _ _).trans (add_le_add h₀.2 h₁.2)
  have connected : physicalInterior.OrdConnected := by
    change (Ioo (0 : Level) 1).OrdConnected
    infer_instance
  obtain ⟨ampExtended, varExtended⟩ :=
    singleForkOrderedCell_indicator_variation connected f hB hB hamp hVar
  obtain ⟨_, _, _, ⟨e, he⟩, monotoneClock, _⟩ := clock
  have monotoneInverse : Monotone e.symm := by
    intro a b hab
    apply monotoneClock.le_iff_le.mp
    simpa only [← he, e.apply_symm_apply] using hab
  let P : Level → ℝ := physicalInterior.indicator f ∘ e.symm
  have hPvar : eVariationOn P univ ≤ ENNReal.ofReal (B + 2 * B) :=
    (eVariationOn.comp_le_of_monotoneOn _ _ (monotoneInverse.monotoneOn univ)
      (fun _ _ => mem_univ _)).trans varExtended
  have hMeas : Measurable P := by
    have hBV : BoundedVariationOn P univ := ne_of_lt (hPvar.trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨a, b, ha, hb, heq⟩ :=
      hBV.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
    rw [heq]
    exact (monotoneOn_univ.mp ha).measurable.sub (monotoneOn_univ.mp hb).measurable
  refine ⟨P, hMeas, ?_, ?_⟩
  · intro q hq
    have hexact : S.bothFresh q = S.freshComponent false q + S.freshComponent true q :=
      Marked.singleForkBothFresh_eq_add_onV4 (S.appends q)
        (sections q hq false) (sections q hq true)
    simp only [P, Function.comp_apply, ← he, e.symm_apply_apply, indicator_of_mem hq,
      f, hexact]
  · intro w
    calc
      _ ≤ ENNReal.ofReal B + ENNReal.ofReal (B + 2 * B) :=
        add_le_add (ENNReal.ofReal_le_ofReal (ampExtended (e.symm w))) hPvar
      _ = _ := by
        rw [← ENNReal.ofReal_add hB (by positivity)]
        congr 1
        change B + (B + 2 * B) = 4 * B
        ring

theorem singleForkFreshComponentPrice_of_rankRows {D : Trial} (hρ : 0 < D.ρ)
    (S : SingleForkRealizedSourceV4 D) (reuse : Bool) {m : ℕ}
    (ranks : Fin m → ℕ) (first second : (i : Fin m) → Fin (ranks i))
    (names : ∀ i, first i = second i ↔ reuse = true)
    (mask : (i : Fin m) → Set (Fin (ranks i) → ℝ))
    (row : (i : Fin m) → Level → (Fin (ranks i) → ℝ) → ℝ)
    (C : Fin m → ℝ) (hC : ∀ i, 0 ≤ C i) {C₀ : ℝ} (cap : (∑ i, C i) ≤ C₀)
    (joint : ∀ i, Measurable (Function.uncurry (row i)))
    (priced : ∀ i, ∀ᵐ w ∂((reservedRankLawV4 D (ranks i)).restrict (mask i)),
      (∀ q ∈ physicalInterior, |row i q w| ≤ C i * singleForkNamedRankPrice D (first i) (second i) w) ∧
      eVariationOn (fun q => row i q w) physicalInterior ≤
        ENNReal.ofReal (C i * singleForkNamedRankPrice D (first i) (second i) w))
    (expand : ∀ q ∈ physicalInterior,
      S.freshComponent reuse q =
        ∑ i, ∫ w, row i q w ∂((reservedRankLawV4 D (ranks i)).restrict (mask i))) :
    let B := C₀ * (if reuse then defect D else singleForkDistinctRankMass D)
    (∀ q ∈ physicalInterior, |S.freshComponent reuse q| ≤ B) ∧
      eVariationOn (S.freshComponent reuse) physicalInterior ≤ ENNReal.ofReal B := by
  classical
  let price := if reuse then defect D else singleForkDistinctRankMass D
  let value (i : Fin m) (q : Level) :=
    ∫ w, row i q w ∂((reservedRankLawV4 D (ranks i)).restrict (mask i))
  have hprice : 0 ≤ price := by
    dsimp only [price]
    split
    · exact vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _
    · exact sq_nonneg _
  have hrow (i : Fin m) : (∀ q ∈ physicalInterior, |value i q| ≤ C i * price) ∧
      eVariationOn (value i) physicalInterior ≤ ENNReal.ofReal (C i * price) := by
    simpa only [names i, value, price] using
      (singleForkNamedRankVariation hρ (first i) (second i) (mask i) (row i)
        (hC i) (joint i) (priced i)).2
  have hsum : (∑ i, C i * price) ≤ C₀ * price := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right cap hprice
  refine ⟨?_, ?_⟩
  · intro q hq
    rw [expand q hq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ => (hrow i).1 q hq).trans hsum)
  · rw [eVariationOn.congr expand]
    calc
      _ ≤ ∑ i, eVariationOn (value i) physicalInterior :=
        variation_sum_le _ Finset.univ value
      _ ≤ ∑ i, ENNReal.ofReal (C i * price) :=
        Finset.sum_le_sum fun i _ => (hrow i).2
      _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hC i) hprice]
        exact ENNReal.ofReal_le_ofReal hsum

theorem singleForkSelectedPrimitiveDefectPrice {D : Trial} (clock : VarianceClockGeometry D)
    (S : SingleForkRealizedSourceV4 D) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (h₀ : (∀ q ∈ physicalInterior,
        |S.freshComponent false q| ≤ C₀ * singleForkDistinctRankMass D) ∧
      eVariationOn (S.freshComponent false) physicalInterior ≤
        ENNReal.ofReal (C₀ * singleForkDistinctRankMass D))
    (h₁ : (∀ q ∈ physicalInterior, |S.freshComponent true q| ≤ C₁ * defect D) ∧
      eVariationOn (S.freshComponent true) physicalInterior ≤ ENNReal.ofReal (C₁ * defect D))
    (sections : ∀ q ∈ physicalInterior, ∀ reuse : Bool,
      Marked.singleForkMaskIntegrableV4 D (S.appends q) reuse) :
    ∃ P : Level → ℝ, Measurable P ∧
      (∀ q ∈ physicalInterior, P (varianceMap D q) = -S.bothFresh q) ∧
      ∀ w, ENNReal.ofReal |P w| + eVariationOn P univ ≤
        ENNReal.ofReal (4 * (C₀ + C₁) * paddedDefect D) := by
  have hρ : 0 < D.ρ := clock.1.1
  have hD : 0 ≤ defect D := vectorInterpolationDefect_nonneg D.positiveSize _ _ _ _ _
  have hB₀ : 0 ≤ C₀ * singleForkDistinctRankMass D := mul_nonneg hC₀ (sq_nonneg _)
  have hB₁ : 0 ≤ C₁ * defect D := mul_nonneg hC₁ hD
  obtain ⟨P, hP, hEq, hCap⟩ :=
    singleForkSelectedPrimitivePrice clock S hB₀ hB₁ h₀ h₁ sections
  refine ⟨P, hP, hEq, fun w => (hCap w).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ C₀ * defect D + C₁ * defect D :=
      add_le_add (mul_le_mul_of_nonneg_left (singleForkDistinctRankMass_le_defect D hρ) hC₀) le_rfl
    _ = (C₀ + C₁) * defect D := (add_mul _ _ _).symm
    _ ≤ (C₀ + C₁) * paddedDefect D :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (add_nonneg hC₀ hC₁)

end SKUpper.Route
