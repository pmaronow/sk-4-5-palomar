module
public import SX.EarlyLong.Statements.Variation

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set
open scoped Classical ENNReal

private theorem eVar_add_le {α : Type*} [LinearOrder α] (S : Set α) (f g : α → ℝ) :
    eVariationOn (fun x => f x + g x) S ≤ eVariationOn f S + eVariationOn g S := by
  unfold eVariationOn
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

private theorem edist_const_mul {k : ℝ} (hk : 0 ≤ k) (a b : ℝ) :
    edist (k * a) (k * b) = ENNReal.ofReal k * edist a b := by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← ENNReal.ofReal_mul hk,
    show k * a - k * b = k * (a - b) by ring, abs_mul, abs_of_nonneg hk]

private theorem eVar_const_mul_le {α : Type*} [LinearOrder α] (S : Set α) {k : ℝ}
    (hk : 0 ≤ k) (g : α → ℝ) :
    eVariationOn (fun x => k * g x) S ≤ ENNReal.ofReal k * eVariationOn g S := by
  unfold eVariationOn
  rw [ENNReal.mul_iSup]
  refine iSup_mono fun p => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => le_of_eq (edist_const_mul hk _ _)

private theorem list_bound {ι α : Type*} [LinearOrder α] (S : Set α) (K : ℝ)
    (F : ι → α → ℝ) (L : List ι)
    (h : ∀ i ∈ L, (∀ x ∈ S, |F i x| ≤ K) ∧ eVariationOn (F i) S ≤ ENNReal.ofReal K) :
    (∀ x ∈ S, |(L.map fun i => F i x).sum| ≤ (L.length : ℝ) * K) ∧
      eVariationOn (fun x => (L.map fun i => F i x).sum) S ≤
        (L.length : ENNReal) * ENNReal.ofReal K := by
  induction L with
  | nil =>
    have h0 : eVariationOn (fun _ : α => (0 : ℝ)) S ≤ 0 := by
      unfold eVariationOn
      exact iSup_le fun p => by simp
    refine ⟨fun x _ => by simp, ?_⟩
    simpa using h0
  | cons j L ih =>
    obtain ⟨hsup, hvar⟩ := ih (fun i hi => h i (List.mem_cons.mpr (Or.inr hi)))
    obtain ⟨hj1, hj2⟩ := h j (List.mem_cons.mpr (Or.inl rfl))
    refine ⟨fun x hx => ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      calc |F j x + (L.map fun i => F i x).sum|
          ≤ |F j x| + |(L.map fun i => F i x).sum| := abs_add_le _ _
        _ ≤ K + (L.length : ℝ) * K := add_le_add (hj1 x hx) (hsup x hx)
        _ = ((L.length : ℝ) + 1) * K := by ring
    · have hfun : (fun x => ((j :: L).map fun i => F i x).sum) =
          fun x => F j x + (L.map fun i => F i x).sum := by
        funext x
        simp
      rw [hfun, List.length_cons]
      refine (eVar_add_le S (F j) (fun x => (L.map fun i => F i x).sum)).trans ?_
      calc _ ≤ ENNReal.ofReal K + (L.length : ENNReal) * ENNReal.ofReal K :=
            add_le_add hj2 hvar
        _ = ((L.length + 1 : ℕ) : ENNReal) * ENNReal.ofReal K := by
            push_cast
            ring

private theorem var_final {α : Type*} [LinearOrder α] (S : Set α) (G : α → ℝ)
    (c R K : ℝ) (n : ℕ) (hc : 0 ≤ c)
    (hvar : eVariationOn G S ≤ (n : ENNReal) * ENNReal.ofReal K)
    (hR : c * 6⁻¹ * ((n : ℝ) * K) ≤ R) :
    eVariationOn (fun x => (c * 6⁻¹) * G x) S ≤ ENNReal.ofReal R := by
  have hp : (0 : ℝ) ≤ c * 6⁻¹ := mul_nonneg hc (by norm_num)
  calc eVariationOn (fun x => (c * 6⁻¹) * G x) S
      ≤ ENNReal.ofReal (c * 6⁻¹) * eVariationOn G S := eVar_const_mul_le S hp G
    _ ≤ ENNReal.ofReal (c * 6⁻¹) * ((n : ENNReal) * ENNReal.ofReal K) :=
        mul_le_mul_of_nonneg_left hvar zero_le
    _ = ENNReal.ofReal (c * 6⁻¹ * ((n : ℝ) * K)) := by
        rw [ENNReal.ofReal_mul hp, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hR

public theorem VariationSum : SKSharp.EL.VariationSumStatement := by
  intro β hβ b hb s hsβ rows hlen hrows
  have hD : 0 ≤ SKUpper.defect s.D :=
    QuantitativePaper.vectorInterpolationDefect_nonneg s.D.positiveSize s.D.profile.val
      s.D.s s.D.β (SKUpper.oldTime s.D) (SKUpper.oldTimeBound s.D)
  have hK : 0 ≤ b * SKUpper.defect s.D := mul_nonneg hb hD
  have htime : 0 ≤ SKUpper.oldTime s.D := sub_nonneg.mpr s.D.timeRange.2
  have hN : (1 : ℝ) ≤ (s.D.N : ℝ) := by exact_mod_cast s.D.positiveSize
  have hv : 0 ≤ s.D.β ^ 2 * SKUpper.oldTime s.D := mul_nonneg (sq_nonneg _) htime
  have hinc0 : 0 ≤ SKUpper.incidentVariance s.D := by
    unfold SKUpper.incidentVariance
    exact div_nonneg (mul_nonneg hv (by linarith)) (by linarith)
  have hinc_le : SKUpper.incidentVariance s.D ≤ s.D.β ^ 2 := by
    have hfrac : ((s.D.N : ℝ) - 1) / (s.D.N : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) (by linarith)
    have hold : SKUpper.oldTime s.D ≤ 1 := SKUpper.oldTimeBound s.D
    unfold SKUpper.incidentVariance
    calc _ = (s.D.β ^ 2 * SKUpper.oldTime s.D) * (((s.D.N : ℝ) - 1) / (s.D.N : ℝ)) := by
          ring
      _ ≤ (s.D.β ^ 2 * SKUpper.oldTime s.D) * 1 := mul_le_mul_of_nonneg_left hfrac hv
      _ ≤ s.D.β ^ 2 := by
          rw [mul_one]
          exact mul_le_of_le_one_right (sq_nonneg _) hold
  have hc0 : 0 ≤ SKUpper.incidentVariance s.D ^ 2 / 8 := by positivity
  have hc1 : SKUpper.incidentVariance s.D ^ 2 / 8 ≤ β ^ 4 := by
    have hinc' : SKUpper.incidentVariance s.D ≤ β ^ 2 := by
      rw [← hsβ]
      exact hinc_le
    have h2 : SKUpper.incidentVariance s.D ^ 2 ≤ (β ^ 2) ^ 2 :=
      pow_le_pow_left₀ hinc0 hinc' 2
    have h3 : SKUpper.incidentVariance s.D ^ 2 / 8 ≤ SKUpper.incidentVariance s.D ^ 2 :=
      div_le_self (sq_nonneg _) (by norm_num)
    calc _ ≤ _ := h3
      _ ≤ (β ^ 2) ^ 2 := h2
      _ = β ^ 4 := by ring
  set c := SKUpper.incidentVariance s.D ^ 2 / 8 with hcdef
  clear_value c
  have hlenR : (rows.length : ℝ) ≤ 6 * 22 ^ 4 := by exact_mod_cast hlen
  have hC : (6 : ℝ)⁻¹ * ((rows.length : ℝ) * (b * SKUpper.defect s.D)) ≤
      22 ^ 4 * (b * SKUpper.defect s.D) := by
    have hnle : (rows.length : ℝ) * (b * SKUpper.defect s.D) ≤
        6 * 22 ^ 4 * (b * SKUpper.defect s.D) :=
      mul_le_mul_of_nonneg_right hlenR hK
    calc (6 : ℝ)⁻¹ * ((rows.length : ℝ) * (b * SKUpper.defect s.D))
        ≤ (6 : ℝ)⁻¹ * (6 * 22 ^ 4 * (b * SKUpper.defect s.D)) :=
          mul_le_mul_of_nonneg_left hnle (by norm_num)
      _ = 22 ^ 4 * (b * SKUpper.defect s.D) := by ring
  obtain ⟨hsup, hvar⟩ := list_bound (Set.univ) (b * SKUpper.defect s.D)
    (fun r : SKSharp.EL.VRoute => r.value s) rows (fun r hr => hrows r hr)
  unfold SKSharp.EL.VBound
  refine ⟨fun q _ => ?_, ?_⟩
  · have hG : |(rows.map fun r => r.value s q).sum| ≤
        (rows.length : ℝ) * (b * SKUpper.defect s.D) :=
      hsup q (Set.mem_univ q)
    have hC' : (6 : ℝ)⁻¹ * |(rows.map fun r => r.value s q).sum| ≤
        22 ^ 4 * (b * SKUpper.defect s.D) :=
      (mul_le_mul_of_nonneg_left hG (by norm_num)).trans hC
    rw [abs_mul, abs_mul, abs_of_nonneg hc0, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6⁻¹)]
    calc _ ≤ β ^ 4 * (22 ^ 4 * (b * SKUpper.defect s.D)) :=
          mul_le_mul hc1 hC' (mul_nonneg (by norm_num) (abs_nonneg _)) (by positivity)
      _ = β ^ 4 * 22 ^ 4 * b * SKUpper.defect s.D := by ring
  · have hfun : (fun q => c * ((6 : ℝ)⁻¹ * (rows.map fun r => r.value s q).sum)) =
        fun x => (c * 6⁻¹) * (rows.map fun r => r.value s x).sum := by
      funext q
      ring
    rw [hfun]
    have hreal : c * 6⁻¹ * ((rows.length : ℝ) * (b * SKUpper.defect s.D)) ≤
        β ^ 4 * 22 ^ 4 * b * SKUpper.defect s.D := by
      calc c * 6⁻¹ * ((rows.length : ℝ) * (b * SKUpper.defect s.D))
          = c * ((6 : ℝ)⁻¹ * ((rows.length : ℝ) * (b * SKUpper.defect s.D))) := by ring
        _ ≤ β ^ 4 * (22 ^ 4 * (b * SKUpper.defect s.D)) :=
          mul_le_mul hc1 hC (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hK))
            (by positivity)
        _ = β ^ 4 * 22 ^ 4 * b * SKUpper.defect s.D := by ring
    exact var_final Set.univ (fun x => (rows.map fun r => r.value s x).sum) c
      (β ^ 4 * 22 ^ 4 * b * SKUpper.defect s.D) (b * SKUpper.defect s.D) rows.length hc0 hvar
      hreal

end SKSharp.EarlyLong.Proofs
