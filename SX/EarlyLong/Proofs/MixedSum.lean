module
public import SX.EarlyLong.Statements.Mixed

namespace SKSharp.EarlyLong.Proofs

open MeasureTheory Set SKUpper SKSharp.EL

private lemma mixedSum_pref (v B S : ℝ) (hv : v ^ 2 ≤ B) :
    |v ^ 2 / 8 * ((6:ℝ)⁻¹ * S)| ≤ B / 48 * |S| := by
  have e : v ^ 2 / 8 * ((6:ℝ)⁻¹ * S) = (v ^ 2 / 48) * S := by ring
  rw [e, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ v ^ 2 / 48)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg S)

private lemma mixedSum_list (η : Measure Level) (B : ℝ) (f : MixRoute → Level → ℝ) :
    ∀ L : List MixRoute, (∀ r ∈ L, Integrable (f r) η ∧ ∫ q, |f r q| ∂η ≤ B) →
      Integrable (fun p => (L.map fun r => f r p).sum) η ∧
        ∫ q, |(L.map fun r => f r q).sum| ∂η ≤ (L.length : ℝ) * B := by
  intro L
  induction L with
  | nil =>
    intro _
    simp
  | cons r L ih =>
    intro hL
    have hr := hL r (by simp)
    obtain ⟨hI, hB⟩ := ih (fun r' hr' => hL r' (by simp [hr']))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ⟨hr.1.add hI, ?_⟩
    have hA : Integrable (fun q => |f r q|) η := hr.1.abs
    have hS : Integrable (fun q => |(L.map fun r => f r q).sum|) η := hI.abs
    calc ∫ q, |f r q + (L.map fun r => f r q).sum| ∂η
        ≤ ∫ q, (|f r q| + |(L.map fun r => f r q).sum|) ∂η :=
          integral_mono (hr.1.add hI).abs (hA.add hS) (fun q => abs_add_le _ _)
      _ = (∫ q, |f r q| ∂η) + ∫ q, |(L.map fun r => f r q).sum| ∂η := integral_add hA hS
      _ ≤ B + (L.length : ℝ) * B := add_le_add hr.2 hB
      _ = ((L.length + 1 : ℕ) : ℝ) * B := by push_cast; ring

public theorem MixedSum : SKSharp.EL.MixedSumStatement := by
  unfold MixedSumStatement
  intro β R far x A d c hA hd hc rows hlen hrow hcell
  have hsum := mixedSum_list x.η (A * mixedCost x.s d c) (fun r => r.value x.s) rows hcell
  obtain ⟨hI, hB⟩ := hsum
  have hlenR : (rows.length : ℝ) ≤ 12 * 22 ^ 4 := by exact_mod_cast hlen
  have hρ0 : 0 < x.s.D.ρ := x.s.time.1
  have hρ1 : x.s.D.ρ < 1 := x.s.time.2
  have hm1 : (1:ℝ) ≤ (x.s.m : ℝ) := Nat.one_le_cast.mpr x.s.hm
  have hN : (x.s.D.N : ℝ) = (x.s.m : ℝ) + 1 := by simp [x.s.size]
  have hβD : x.s.D.β = β := x.temp

  have hvdef : incidentVariance x.s.D =
      x.s.D.β ^ 2 * (1 - x.s.D.ρ) * (((x.s.D.N : ℝ) - 1) / (x.s.D.N : ℝ)) := by
    unfold incidentVariance oldTime; ring
  have hq0 : 0 ≤ ((x.s.D.N : ℝ) - 1) / (x.s.D.N : ℝ) :=
    div_nonneg (by linarith) (by linarith)
  have hq1 : ((x.s.D.N : ℝ) - 1) / (x.s.D.N : ℝ) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  have hv0 : 0 ≤ incidentVariance x.s.D := by
    rw [hvdef]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hq0
  have hvle : incidentVariance x.s.D ≤ β ^ 2 := by
    rw [hvdef, hβD]
    have hP : 0 ≤ β ^ 2 := sq_nonneg _
    nlinarith [mul_nonneg (mul_nonneg hP (show (0:ℝ) ≤ 1 - x.s.D.ρ by linarith)) (sub_nonneg.2 hq1),
      mul_nonneg hP hρ0.le]
  have hv2 : incidentVariance x.s.D ^ 2 ≤ β ^ 4 := by
    have h := mul_le_mul hvle hvle hv0 (sq_nonneg β)
    nlinarith [h]

  have hM : 0 ≤ x.s.M := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hρ0.le)
  have hcost : 0 ≤ mixedCost x.s d c := div_nonneg (by nlinarith [sq_nonneg d]) hM

  have hI0 : ∀ᵐ p ∂x.η, p ∈ physicalInterior := by
    have hmeas : MeasurableSet physicalInterior := by
      change MeasurableSet ((fun q : Level => (q : ℝ)) ⁻¹' Ioo (0 : ℝ) 1)
      exact measurable_subtype_coe measurableSet_Ioo
    exact ae_mono (x.dom.trans (Measure.restrict_mono Set.inter_subset_right le_rfl))
      (ae_restrict_mem hmeas)
  have hae : (fun p => x.s.term 4 p) =ᵐ[x.η] (fun p => incidentVariance x.s.D ^ 2 / 8 *
      ((6:ℝ)⁻¹ * (rows.map fun r => r.value x.s p).sum)) := by
    filter_upwards [hI0] with p hp
    have h := hrow p
    rw [Set.indicator_of_mem hp] at h
    exact h
  have hgI : Integrable (fun p => incidentVariance x.s.D ^ 2 / 8 *
      ((6:ℝ)⁻¹ * (rows.map fun r => r.value x.s p).sum)) x.η :=
    (hI.const_mul ((6:ℝ)⁻¹)).const_mul (incidentVariance x.s.D ^ 2 / 8)
  have htI : Integrable (fun p => x.s.term 4 p) x.η := hgI.congr hae.symm
  have hcongr : (fun p => |x.s.term 4 p|) =ᵐ[x.η] (fun p => |incidentVariance x.s.D ^ 2 / 8 *
      ((6:ℝ)⁻¹ * (rows.map fun r => r.value x.s p).sum)|) := by
    filter_upwards [hae] with p hp
    simp only [hp]
  have hfin : ∫ q, |x.s.term 4 q| ∂x.η ≤
      (β ^ 4 / 48) * ((rows.length : ℝ) * (A * mixedCost x.s d c)) := by
    calc ∫ q, |x.s.term 4 q| ∂x.η
        = ∫ q, |incidentVariance x.s.D ^ 2 / 8 *
            ((6:ℝ)⁻¹ * (rows.map fun r => r.value x.s q).sum)| ∂x.η := integral_congr_ae hcongr
      _ ≤ ∫ q, (β ^ 4 / 48) * |(rows.map fun r => r.value x.s q).sum| ∂x.η :=
          integral_mono hgI.abs (hI.abs.const_mul _)
            (fun q => mixedSum_pref (incidentVariance x.s.D) (β ^ 4) _ hv2)
      _ = (β ^ 4 / 48) * ∫ q, |(rows.map fun r => r.value x.s q).sum| ∂x.η :=
          integral_const_mul _ _
      _ ≤ (β ^ 4 / 48) * ((rows.length : ℝ) * (A * mixedCost x.s d c)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)

  have hQ : 0 ≤ β ^ 4 * A * mixedCost x.s d c :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) hcost
  have hX : 0 ≤ (β ^ 4 * 22 ^ 4 * A) * mixedCost x.s d c :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith)) hcost
  have hmul := mul_le_mul_of_nonneg_right hlenR hQ
  have key : (β ^ 4 / 48) * ((rows.length : ℝ) * (A * mixedCost x.s d c)) ≤
      (β ^ 4 * 22 ^ 4 * A) * mixedCost x.s d c := by
    calc (β ^ 4 / 48) * ((rows.length : ℝ) * (A * mixedCost x.s d c))
        = (1 / 48) * ((rows.length : ℝ) * (β ^ 4 * A * mixedCost x.s d c)) := by ring
      _ ≤ (1 / 48) * ((12 * 22 ^ 4) * (β ^ 4 * A * mixedCost x.s d c)) :=
          mul_le_mul_of_nonneg_left hmul (by norm_num)
      _ = (1 / 4) * ((β ^ 4 * 22 ^ 4 * A) * mixedCost x.s d c) := by ring
      _ ≤ (β ^ 4 * 22 ^ 4 * A) * mixedCost x.s d c := by linarith [hX]
  unfold Paid
  exact ⟨htI, hfin.trans key⟩

end SKSharp.EarlyLong.Proofs
