module
public import SX.Short.Statements.GrowthPartition

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper
open scoped ENNReal Topology

private lemma later_var_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J G : Ω → ℝ) (κ : ℝ) (hJ : AEStronglyMeasurable J P)
    (h : ∀ p, J p = G p + κ) : variance J P = variance G P := by
  have hJeq : J = fun p => G p + κ := funext h
  have hG : G = fun p => J p - κ := funext fun p => by rw [h p]; ring
  have hGm : AEStronglyMeasurable G P := by
    rw [hG]
    exact hJ.sub aestronglyMeasurable_const
  rw [hJeq, variance_add_const hGm κ]

private lemma later_drop_det {T Ω : Type*} [MeasurableSpace T] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {I : Type*} (η : I → Measure T)
    (χ : Measure T) (hle : ∀ i, η i ≤ χ) (F : T → Ω → ℝ) (c : T → ℝ) (Sg : T → Ω → ℝ)
    (a : I → T → ℝ) (hz : ∀ᵐ z ∂χ, ∀ p, F z p = c z + Sg z p)
    (hcint : ∀ i, Integrable (fun z => a i z * c z) (η i))
    (hF : ∀ i, (∀ p, Integrable (fun z => a i z * F z p) (η i)) ∧
      MemLp (fun p => ∫ z, a i z * F z p ∂(η i)) 2 P) (i : I) :
    variance (fun p => ∫ z, a i z * F z p ∂(η i)) P =
      variance (fun p => ∫ z, a i z * Sg z p ∂(η i)) P := by
  have hae : ∀ᵐ z ∂(η i), ∀ p, F z p = c z + Sg z p := ae_mono (hle i) hz
  have hsg : ∀ p, Integrable (fun z => a i z * Sg z p) (η i) := by
    intro p
    refine ((hF i).1 p |>.sub (hcint i)).congr ?_
    filter_upwards [hae] with z hz'
    simp only [Pi.sub_apply]
    rw [hz' p]
    ring
  have hpt : ∀ p, ∫ z, a i z * F z p ∂(η i) =
      (∫ z, a i z * Sg z p ∂(η i)) + ∫ z, a i z * c z ∂(η i) := by
    intro p
    rw [← integral_add (hsg p) (hcint i)]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz'
    rw [hz' p]
    ring
  exact later_var_shift P (fun p => ∫ z, a i z * F z p ∂(η i))
    (fun p => ∫ z, a i z * Sg z p ∂(η i)) (∫ z, a i z * c z ∂(η i))
    (hF i).2.aestronglyMeasurable hpt

private lemma later_ae_pin {T : Type*} [MeasurableSpace T] {χ : Measure T}
    {ζ : Measure Level} {f : T → Level} {S : Set Level} (hf : Measurable f)
    (hfζ : χ.map f ≤ ζ) (hS : ∀ᵐ y ∂ζ, y ∈ S) : ∀ᵐ z ∂χ, f z ∈ S :=
  ae_of_ae_map hf.aemeasurable (ae_mono hfζ hS)

private lemma later_exp_absorb (m j k K : ℕ) (hk : j + 9 * K ≤ k) :
    (2:ℝ) ^ (j * (m + 1) ^ 2) * (2:ℝ) ^ (K * (m + 2 + 1) ^ 2) ≤
      (2:ℝ) ^ (k * (m + 1) ^ 2) := by
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
  have h9 : (m + 2 + 1) ^ 2 ≤ 9 * (m + 1) ^ 2 := by
    nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le m]
  have h1 : (j + 9 * K) * (m + 1) ^ 2 ≤ k * (m + 1) ^ 2 := Nat.mul_le_mul_right _ hk
  have h2 : K * (m + 2 + 1) ^ 2 ≤ K * (9 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ h9
  nlinarith

private lemma later_nat_ineq (e m T : ℕ) :
    8 * (m + 2) ≤ 20 * (2 * (e + 1) * (m + 2)) + 2 * T + 16384 := by
  nlinarith [Nat.zero_le (e * m), Nat.zero_le e, Nat.zero_le m, Nat.zero_le T]

private lemma later_arith (X E A W M T : ℝ) (hXE : X * E ≤ T) (hM : 0 ≤ M) :
    X * (E * A ^ 8 / (M * W ^ 2)) ≤ T * (A ^ 4 / W) ^ 2 / M := by
  have hd : 0 ≤ A ^ 8 / (M * W ^ 2) := div_nonneg (by positivity) (mul_nonneg hM (sq_nonneg _))
  calc X * (E * A ^ 8 / (M * W ^ 2)) = (X * E) * (A ^ 8 / (M * W ^ 2)) := by ring
    _ ≤ T * (A ^ 8 / (M * W ^ 2)) := mul_le_mul_of_nonneg_right hXE hd
    _ = T * (A ^ 4 / W) ^ 2 / M := by ring

set_option maxHeartbeats 1000000 in
public theorem GrowthLater : SKSharp.GrowthLaterStatement := by
  unfold SKSharp.GrowthLaterStatement SKSharp.GrowthNext
  intro p j
  obtain ⟨K, hK⟩ :=
    SKSharp.UpperFlank.trial_rank_weighted_history_square (T := p.T) p.hβ p.hC p.hQ p.htop
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hK
  filter_upwards [eventually_ge_atTop (j + 9 * K)] with k hk
  filter_upwards [eventually_ge_atTop n0] with N hN
  intro R
  rcases R with ⟨ρ, hρ, half, O, node, ordinary, μ, pen, cdf, small, floor, early, short,
    i, high, low, U, geom, ζ, ζfin, sub, χ, χfin, x, q, list, m, depth⟩
  have hnode := node
  obtain ⟨hON, -, hρO, -⟩ := node
  have hL := hn0 O.N (hON ▸ hN)
  subst hON
  subst hρO
  intro hF
  obtain ⟨⟨hD, hSl⟩, hSuf⟩ := hF
  obtain ⟨hBase, hBlk⟩ := hD
  obtain ⟨⟨hScal, hRk⟩, hOM⟩ := hBase
  obtain ⟨hOrd, -⟩ := hOM
  obtain ⟨⟨-, hChart⟩, -⟩ := hBlk
  obtain ⟨hνfin, hνle, hνband, hζle, -, hpin, -, hχv, hmark⟩ := hRk
  obtain ⟨-, -, -, -, hMom, -, -, -, -, -, -, hM0, -⟩ := hScal
  obtain ⟨-, -, -, -, -, -, hroot⟩ := hOrd
  have hm8 := le_trans (Nat.cast_le.mpr (later_nat_ineq p.e m _)) hroot
  have := hνfin
  have := ζfin
  have := χfin
  have : IsProbabilityMeasure (physicalLaw (atProfile O μ)) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability ..
  intro hm w
  have hm1 : 0 < m := hm
  have hm0 : m ≠ 0 := by omega
  have hseed : w.seed ≤ 2 := by
    rcases w.kind with h | ⟨h, -⟩ <;> omega
  obtain ⟨B, hBf, len, u, fl, a, P, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hSuf w
  have hlen : ∀ b, 1 ≤ len b ∧ len b ≤ m + 2 := fun b =>
    ⟨(h1 b).1, (h1 b).2.trans (by show m + w.seed ≤ m + 2; omega)⟩
  refine ⟨(hChart w).2.2.2.2, ?_⟩
  intro I hI η hη hsum aa haa hbd
  dsimp only
  simp only [hm0, ↓reduceIte, one_mul]
  have hle : ∀ i, η i ≤ χ := fun i =>
    (Finset.single_le_sum (fun j _ => Measure.zero_le (η j)) (Finset.mem_univ i)).trans hsum
  have hsl : ∀ i, (∀ t, Integrable (fun z => aa i z * w.zero z t) (η i)) ∧
      MemLp (fun t => ∫ z, aa i z * w.zero z t ∂(η i)) 2 (physicalLaw (atProfile O μ)) := by
    intro i
    have := hη i
    have := hSl w (η i) (aa i) (haa i) (hbd i) 1
    simpa only [one_mul] using this
  have hcint : ∀ i, Integrable (fun z => aa i z * c z) (η i) := by
    intro i
    have := hη i
    refine Integrable.mono' (integrable_const (SKSharp.Sides.price m j : ℝ))
      ((haa i).mul h7).aestronglyMeasurable ?_
    filter_upwards [ae_mono (hle i) h8] with z hz'
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hbd i z)).trans hz'
  have hB := hL O.ρ hρ half O hnode ordinary μ pen _ cdf small early
    (bandValue (atProfile O μ).s i) high low hMom (m + 2) hm8 hνle hνband hζle
    list.rankMeas list.markMeas list.rankDom list.markDom list.good list.linked hχv
    len hlen u fl
    (fun b j' => h2 b j')
    (fun b j' => later_ae_pin (hmark _ (h2 b j')).1 (hmark _ (h2 b j')).2 hpin)
    a P h3 h4 h5 η hη hsum aa haa hbd
  refine ⟨fun i p => (hsl i).1 p, fun i => (hsl i).2, ?_⟩
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ =>
    later_drop_det _ η χ hle _ _ _ aa h9 hcint hsl i)) (le_trans hB ?_)
  have hpk : SKSharp.Sides.price m k = (2:ℝ) ^ (k * (m + 1) ^ 2) := rfl
  rw [hpk]
  exact later_arith _ _ _ _ _ _
    ((mul_le_mul_of_nonneg_right h6 (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)).trans
      (later_exp_absorb m j k K hk)) hM0.le

end SKSharp.Short.Proofs
