module
public import SX.Short.Statements.GrowthPartition

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter
open SKSharp

private theorem clip_lipschitz (H : ℝ) :
    LipschitzWith 1 (fun u : ℝ => SKUpper.clip H u) := by
  have h1 : LipschitzWith 0 (fun _ : ℝ => -H) := LipschitzWith.const _
  have h2 : LipschitzWith 0 (fun _ : ℝ => H) := LipschitzWith.const _
  have h3 : LipschitzWith 1 (fun u : ℝ => u) := LipschitzWith.id
  exact (h1.max (h2.min h3)).weaken (by norm_num)

private theorem clip_zero {H : ℝ} (hH : 0 ≤ H) : SKUpper.clip H 0 = 0 := by
  unfold SKUpper.clip
  rw [min_eq_right hH, max_eq_right (by linarith)]

private theorem abs_phi_le {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0) (u : ℝ) :
    |φ u| ≤ |u| := by
  have h := hφ.dist_le_mul u 0
  simpa [hφ0, Real.dist_eq] using h

private theorem planted_form (D : SKUpper.Trial) (ht : 0 < D.ρ) {h : ℕ} (hh : h = 1)
    {seed : ℕ} (hs : seed = 1) (x : JointTimes h) (n : ℕ) (clipped centered : Bool)
    (H W L : ℝ) :
    ∃ c : ℝ, ∀ p : SKUpper.Sample D,
      (SKSharp.shortGrowthViews D ht x n seed clipped centered H W L).2.2 p =
        (1 - 0) * SKSharp.shortGrowthSlot D H W (clipped && decide (0 = 0))
          (x.1 ⟨0, by omega⟩) (UpperFlank.rawPlanted D (x.1 ⟨0, by omega⟩) p) - c := by
  subst hh
  subst hs
  exact ⟨_, fun p => rfl⟩

set_option maxHeartbeats 1000000 in

private theorem partition_core {T : Type} [MeasurableSpace T] (D : SKUpper.Trial)
    (hD : SKUpper.MomentTrial D) {v : ℝ} (hv : 0 < v) (χ : Measure T) [IsFiniteMeasure χ]
    (hMass : χ.real univ ≤ 2 * v) {q : T → SKUpper.Level} (hq : Measurable q)
    (hν : χ.map q ≤ SKUpper.freeMeasure D) (hCar : ∀ᵐ x ∂χ, v ≤ SKUpper.cdf D (q x))
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hφ0 : φ 0 = 0)
    {F : T → SKUpper.Sample D → ℝ} {sc : ℝ} {S : Set T} (hS : MeasurableSet S)
    (hrep : ∀ z, ∃ e : ℝ, ∀ p : SKUpper.Sample D,
      (z ∈ S → sc * F z p = φ (UpperFlank.rawPlanted D (q z) p) - e) ∧
      (z ∉ S → sc * F z p = 0))
    (hslice : ∀ (η : Measure T) [IsFiniteMeasure η] (f : T → ℝ), Measurable f →
      (∀ z, |f z| ≤ 1) → ∀ a : ℝ,
      (∀ t, Integrable (fun z => f z * (a * F z t)) η) ∧
      MemLp (fun t => ∫ z, f z * (a * F z t) ∂η) 2 (SKUpper.physicalLaw D))
    {I : Type} [Fintype I] (η : I → Measure T) [∀ i, IsFiniteMeasure (η i)]
    (hDom : ∑ i, η i ≤ χ) (a : I → T → ℝ) (ha : ∀ i, Measurable (a i))
    (ha1 : ∀ i z, |a i z| ≤ 1) :
    (∀ i p, Integrable (fun z => a i z * (sc * F z p)) (η i)) ∧
    (∀ i, MemLp (fun p => ∫ z, a i z * (sc * F z p) ∂(η i)) 2 (SKUpper.physicalLaw D)) ∧
    (∑ i, variance (fun p => ∫ z, a i z * (sc * F z p) ∂(η i)) (SKUpper.physicalLaw D)) ≤
      64 / SKUpper.clockMass D.N D.β D.ρ := by
  have : IsProbabilityMeasure (SKUpper.physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β
      (SKUpper.oldTime D) D.s (SKUpper.oldTimeBound D)
  obtain ⟨p0⟩ := nonempty_of_isProbabilityMeasure (SKUpper.physicalLaw D)
  choose E hE using hrep
  have hw1 : ∀ i z, |S.indicator (a i) z| ≤ 1 := by
    intro i z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact ha1 i z
    · rw [Set.indicator_of_notMem hz]; simp
  have hbd : ∀ p z, |φ (UpperFlank.rawPlanted D (q z) p)| ≤ 4 := fun p z =>
    (abs_phi_le hφ hφ0 _).trans (UpperFlank.rawPlanted_bound D (q z) p)
  have hmeas : ∀ p, Measurable (fun z => φ (UpperFlank.rawPlanted D (q z) p)) := by
    intro p
    have hm2 : Measurable (fun z => (q z, p)) := hq.prodMk measurable_const
    have hr : Measurable (fun z => UpperFlank.rawPlanted D (q z) p) := by
      have h := (UpperFlank.rawPlanted_joint D).comp hm2
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using h
    exact hφ.continuous.measurable.comp hr
  have hA : ∀ i p, Integrable
      (fun z => S.indicator (a i) z * φ (UpperFlank.rawPlanted D (q z) p)) (η i) := by
    intro i p
    have hmf : Measurable (fun z => S.indicator (a i) z * φ (UpperFlank.rawPlanted D (q z) p)) :=
      ((ha i).indicator hS).mul (hmeas p)
    refine Integrable.mono' (integrable_const (4:ℝ)) hmf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (hw1 i z) (hbd p z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hid : ∀ i p z, a i z * (sc * F z p) =
      S.indicator (a i) z * φ (UpperFlank.rawPlanted D (q z) p) - S.indicator (a i) z * E z := by
    intro i p z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, (hE z p).1 hz]; ring
    · rw [Set.indicator_of_notMem hz, (hE z p).2 hz]; ring
  have hK : ∀ i, Integrable (fun z => S.indicator (a i) z * E z) (η i) := by
    intro i
    have hsub := (hA i p0).sub ((hslice (η i) (a i) (ha i) (ha1 i) sc).1 p0)
    refine Integrable.congr hsub (Filter.Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply]
    rw [hid i p0 z]
    ring
  have hsplit : ∀ i p, ∫ z, a i z * (sc * F z p) ∂(η i) =
      (∫ z, S.indicator (a i) z * φ (UpperFlank.rawPlanted D (q z) p) ∂(η i)) -
        ∫ z, S.indicator (a i) z * E z ∂(η i) := by
    intro i p
    have hfn : (fun z => a i z * (sc * F z p)) =
        fun z => S.indicator (a i) z * φ (UpperFlank.rawPlanted D (q z) p) -
          S.indicator (a i) z * E z :=
      funext fun z => hid i p z
    rw [hfn]
    exact integral_sub (hA i p) (hK i)
  have hvar : ∀ i, variance (fun p => ∫ z, a i z * (sc * F z p) ∂(η i))
      (SKUpper.physicalLaw D) =
      variance (fun p => ∫ z, S.indicator (a i) z * φ (UpperFlank.rawPlanted D (q z) p) ∂(η i))
        (SKUpper.physicalLaw D) := by
    intro i
    have hfun : (fun p => ∫ z, S.indicator (a i) z * φ (UpperFlank.rawPlanted D (q z) p) ∂(η i)) =
        fun p => (∫ z, a i z * (sc * F z p) ∂(η i)) + ∫ z, S.indicator (a i) z * E z ∂(η i) := by
      funext p
      rw [hsplit i p]
      ring
    rw [hfun]
    exact (variance_add_const (hslice (η i) (a i) (ha i) (ha1 i) sc).2.aestronglyMeasurable _).symm
  refine ⟨fun i p => (hslice (η i) (a i) (ha i) (ha1 i) sc).1 p,
    fun i => (hslice (η i) (a i) (ha i) (ha1 i) sc).2, ?_⟩
  rw [Finset.sum_congr rfl (fun i _ => hvar i)]
  exact UpperFlank.unary_partition_seed D hD hv χ hMass η hDom hq hν hCar hφ hφ0
    (fun i => (ha i).indicator hS) hw1

private theorem first_unary_clip {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N) (k : ℕ)
    (hk : 6 ≤ k) (hD : SKUpper.MomentTrial R.D) (hv : 0 < R.v) (hH : 0 < R.H)
    (hMass : R.χ.real univ ≤ 2 * R.v)
    (hζ : R.ζ ≤ SKUpper.freeMeasure R.D) (hpin : ∀ᵐ y ∂ R.ζ, y ∈ UpperFlank.pinCarrier R.D R.v)
    (hM : 0 < R.M) [IsFiniteMeasure R.χ] (hm : R.m = 0) (w : GrowthInput R)
    (hseed : w.seed = 1) (hc : w.clipped = true)
    (htimes : Measurable w.times) (hweak : MeasurableSet w.weak)
    (hmeasF : Measurable (Function.uncurry w.zero))
    (hsl : ∀ (η : Measure p.T) [IsFiniteMeasure η] (f : p.T → ℝ), Measurable f →
      (∀ z, |f z| ≤ 1) → ∀ a : ℝ,
      (∀ t, Integrable (fun z => f z * (a * w.zero z t)) η) ∧
      MemLp (fun t => ∫ z, f z * (a * w.zero z t) ∂η) 2 (SKUpper.physicalLaw R.D))
    (hq : Measurable R.q) (hdom : R.χ.map R.q ≤ R.ζ) :
    ShortGrowthPartitionAt R.D R.χ w.zero R.m w.seed k w.clipped := by
  have hS : MeasurableSet (w.times ⁻¹' w.weak) := hweak.preimage htimes
  have hdom' : R.χ.map R.q ≤ SKUpper.freeMeasure R.D := hdom.trans hζ
  have hCar : ∀ᵐ x ∂ R.χ, R.v ≤ SKUpper.cdf R.D (R.q x) :=
    (ae_of_ae_map hq.aemeasurable ((MeasureTheory.ae_mono hdom) hpin)).mono
      fun x hx => hx.2.2
  have hpos : 0 < w.h := show 0 < R.m + w.seed by omega
  have hx0 : ∀ z, (w.times z).1 ⟨0, hpos⟩ = R.q z := by
    intro z
    have hu0 : w.u ⟨0, hpos⟩ = none := w.start _ rfl
    show R.mark (w.u ⟨0, hpos⟩) z = R.q z
    rw [hu0]
    rfl
  have hzp : ∀ z p, w.times z ∈ w.weak → w.zero z p =
      (SKSharp.shortGrowthViews R.D w.ht.1 (w.times z) w.n w.seed w.clipped w.centered
        R.H R.W R.L).2.2 p := fun z p hz => by
    simp only [GrowthInput.zero, GrowthInput.planted, GrowthInput.view, hz, ↓reduceIte]
  have hz0 : ∀ z p, w.times z ∉ w.weak → w.zero z p = 0 := fun z p hz => by
    simp only [GrowthInput.zero, hz, ↓reduceIte]
  have hH' : R.H ≠ 0 := hH.ne'
  have hrep : ∀ z, ∃ e : ℝ, ∀ p : SKUpper.Sample R.D,
      (z ∈ w.times ⁻¹' w.weak →
        R.H * w.zero z p = SKUpper.clip R.H (UpperFlank.rawPlanted R.D (R.q z) p) - e) ∧
      (z ∉ w.times ⁻¹' w.weak → R.H * w.zero z p = 0) := by
    intro z
    by_cases hz : w.times z ∈ w.weak
    · obtain ⟨c, hcp⟩ := planted_form R.D w.ht.1 (show w.h = 1 by show R.m + w.seed = 1; omega)
        hseed (w.times z) w.n w.clipped w.centered R.H R.W R.L
      rw [hx0 z] at hcp
      refine ⟨UpperFlank.clipMeanAt R.D R.H (R.q z) + R.H * c, fun p => ⟨fun _ => ?_,
        fun hn => absurd hz hn⟩⟩
      rw [hzp z p hz, hcp p, hc]
      simp [SKSharp.shortGrowthSlot]
      field_simp
      ring
    · refine ⟨0, fun p => ⟨fun hn => absurd hn hz, fun _ => ?_⟩⟩
      rw [hz0 z p hz, mul_zero]
  unfold SKSharp.ShortGrowthPartitionAt
  have h12 : ((1:ℕ) = 2) = False := by norm_num
  simp only [hm, hseed, hc, h12, ↓reduceIte, one_pow, mul_one]
  have hM0 : 0 < SKUpper.clockMass R.D.N R.D.β R.D.ρ := hM
  have hprice : (64:ℝ) ≤ SKSharp.Sides.price 0 k := by
    unfold SKSharp.Sides.price
    calc (64:ℝ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (k * (0 + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) (by simpa using hk)
  refine ⟨hmeasF, fun I _ η hfin hDom a ha ha1 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := partition_core R.D hD hv R.χ hMass hq hdom' hCar
    (clip_lipschitz R.H) (clip_zero hH.le) hS hrep hsl η hDom a ha ha1
  exact ⟨h1, h2, le_trans h3 (div_le_div_of_nonneg_right hprice hM0.le)⟩

private theorem first_unary_plain {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N) (k : ℕ)
    (hk : 6 ≤ k) (hD : SKUpper.MomentTrial R.D) (hv : 0 < R.v) (hH : 0 < R.H)
    (hHW : R.H ≤ R.W) (hMass : R.χ.real univ ≤ 2 * R.v)
    (hζ : R.ζ ≤ SKUpper.freeMeasure R.D) (hpin : ∀ᵐ y ∂ R.ζ, y ∈ UpperFlank.pinCarrier R.D R.v)
    (hM : 0 < R.M) [IsFiniteMeasure R.χ] (hm : R.m = 0) (w : GrowthInput R)
    (hseed : w.seed = 1) (hc : w.clipped = false)
    (htimes : Measurable w.times) (hweak : MeasurableSet w.weak)
    (hmeasF : Measurable (Function.uncurry w.zero))
    (hsl : ∀ (η : Measure p.T) [IsFiniteMeasure η] (f : p.T → ℝ), Measurable f →
      (∀ z, |f z| ≤ 1) → ∀ a : ℝ,
      (∀ t, Integrable (fun z => f z * (a * w.zero z t)) η) ∧
      MemLp (fun t => ∫ z, f z * (a * w.zero z t) ∂η) 2 (SKUpper.physicalLaw R.D))
    (hq : Measurable R.q) (hdom : R.χ.map R.q ≤ R.ζ) :
    ShortGrowthPartitionAt R.D R.χ w.zero R.m w.seed k w.clipped := by
  have hS : MeasurableSet (w.times ⁻¹' w.weak) := hweak.preimage htimes
  have hdom' : R.χ.map R.q ≤ SKUpper.freeMeasure R.D := hdom.trans hζ
  have hCar : ∀ᵐ x ∂ R.χ, R.v ≤ SKUpper.cdf R.D (R.q x) :=
    (ae_of_ae_map hq.aemeasurable ((MeasureTheory.ae_mono hdom) hpin)).mono
      fun x hx => hx.2.2
  have hpos : 0 < w.h := show 0 < R.m + w.seed by omega
  have hx0 : ∀ z, (w.times z).1 ⟨0, hpos⟩ = R.q z := by
    intro z
    have hu0 : w.u ⟨0, hpos⟩ = none := w.start _ rfl
    show R.mark (w.u ⟨0, hpos⟩) z = R.q z
    rw [hu0]
    rfl
  have hzp : ∀ z p, w.times z ∈ w.weak → w.zero z p =
      (SKSharp.shortGrowthViews R.D w.ht.1 (w.times z) w.n w.seed w.clipped w.centered
        R.H R.W R.L).2.2 p := fun z p hz => by
    simp only [GrowthInput.zero, GrowthInput.planted, GrowthInput.view, hz, ↓reduceIte]
  have hz0 : ∀ z p, w.times z ∉ w.weak → w.zero z p = 0 := fun z p hz => by
    simp only [GrowthInput.zero, hz, ↓reduceIte]
  have hW' : R.W ≠ 0 := (lt_of_lt_of_le hH hHW).ne'
  have hrep : ∀ z, ∃ e : ℝ, ∀ p : SKUpper.Sample R.D,
      (z ∈ w.times ⁻¹' w.weak →
        R.W * w.zero z p = id (UpperFlank.rawPlanted R.D (R.q z) p) - e) ∧
      (z ∉ w.times ⁻¹' w.weak → R.W * w.zero z p = 0) := by
    intro z
    by_cases hz : w.times z ∈ w.weak
    · obtain ⟨c, hcp⟩ := planted_form R.D w.ht.1 (show w.h = 1 by show R.m + w.seed = 1; omega)
        hseed (w.times z) w.n w.clipped w.centered R.H R.W R.L
      rw [hx0 z] at hcp
      refine ⟨R.W * c, fun p => ⟨fun _ => ?_, fun hn => absurd hz hn⟩⟩
      rw [hzp z p hz, hcp p, hc]
      simp only [SKSharp.shortGrowthSlot, Bool.false_and, Bool.false_eq_true, ↓reduceIte, id]
      field_simp
      ring
    · refine ⟨0, fun p => ⟨fun hn => absurd hn hz, fun _ => ?_⟩⟩
      rw [hz0 z p hz, mul_zero]
  unfold SKSharp.ShortGrowthPartitionAt
  have h12 : ((1:ℕ) = 2) = False := by norm_num
  simp only [hm, hseed, hc, h12, ↓reduceIte, one_pow, mul_one]
  have hM0 : 0 < SKUpper.clockMass R.D.N R.D.β R.D.ρ := hM
  have hprice : (64:ℝ) ≤ SKSharp.Sides.price 0 k := by
    unfold SKSharp.Sides.price
    calc (64:ℝ) = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ (k * (0 + 1) ^ 2) := pow_le_pow_right₀ (by norm_num) (by simpa using hk)
  refine ⟨hmeasF, fun I _ η hfin hDom a ha ha1 => ?_⟩
  obtain ⟨h1, h2, h3⟩ := partition_core R.D hD hv R.χ hMass hq hdom' hCar
    LipschitzWith.id rfl hS hrep hsl η hDom a ha ha1
  exact ⟨h1, h2, le_trans h3 (div_le_div_of_nonneg_right hprice hM0.le)⟩

public theorem GrowthFirstUnary : SKSharp.GrowthFirstUnaryStatement := by
  unfold SKSharp.GrowthFirstUnaryStatement SKSharp.GrowthNext
  intro p j
  filter_upwards [eventually_ge_atTop 6] with k hk
  refine Filter.Eventually.of_forall (fun N R hR => ?_)
  obtain ⟨hdat, hsl⟩ := hR
  obtain ⟨hbase, hblk⟩ := hdat
  obtain ⟨hsb, -⟩ := hbase
  obtain ⟨hsc, hrk⟩ := hsb
  obtain ⟨hex, -⟩ := hblk
  obtain ⟨-, hch⟩ := hex
  obtain ⟨-, -, -, -, hD, -, -, -, hv, hH, hHW, hM, -⟩ := hsc
  obtain ⟨-, -, -, -, hζ, hpin, -, hmass, -⟩ := hrk
  intro hm w hseed
  obtain ⟨htimes, hweak, -, -, hmeasF⟩ := hch w
  have := R.χfin
  obtain hc | hc : w.clipped = true ∨ w.clipped = false := by
    cases w.clipped <;> simp
  · exact first_unary_clip R k hk hD hv hH hmass hζ hpin hM hm w hseed hc htimes hweak
      hmeasF (hsl w) R.list.markMeas R.list.markDom
  · exact first_unary_plain R k hk hD hv hH hHW hmass hζ hpin hM hm w hseed hc htimes hweak
      hmeasF (hsl w) R.list.markMeas R.list.markDom

end SKSharp.Short.Proofs
