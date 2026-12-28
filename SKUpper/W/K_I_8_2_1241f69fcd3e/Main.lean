module
public import SKUpper.Statements.I.RankSlopeDensityParts

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology MeasureTheory

namespace SKUpper

private theorem volume_preimage_le_of_rankSlope
    {S : Set ℝ} {f : ℝ → ℝ} {A : Set ℝ} {c : ℝ}
    (hc : 0 < c)
    (hslope : ∀ ⦃u v : ℝ⦄, u ∈ S → v ∈ S → u < v → c * (v - u) ≤ f v - f u) :
    volume (S ∩ f ⁻¹' A) ≤ ENNReal.ofReal c⁻¹ * volume A := by
  classical
  let B : Set ℝ := S ∩ f ⁻¹' A
  let inv : ℝ → ℝ := fun y =>
    if hy : ∃ x, x ∈ S ∧ f x = y then Classical.choose hy else 0
  have hinv (y : ℝ) (hy : y ∈ f '' S) : inv y ∈ S ∧ f (inv y) = y := by
    have hy' : ∃ x, x ∈ S ∧ f x = y := by simpa only [Set.mem_image] using hy
    dsimp [inv]
    rw [dite_eq_left hy']
    exact Classical.choose_spec hy'
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have hs := hslope hx hy h
      have hp : 0 < c * (y - x) := mul_pos hc (sub_pos.mpr h)
      rw [hxy] at hs
      linarith
    · have hs := hslope hy hx h
      have hp : 0 < c * (x - y) := mul_pos hc (sub_pos.mpr h)
      rw [hxy] at hs
      linarith
  let K : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  have hLip : LipschitzOnWith K inv (f '' B) := by
    intro y hy z hz
    rcases hy with ⟨x, hxB, rfl⟩
    rcases hz with ⟨x', hx'B, rfl⟩
    have hxS : x ∈ S := hxB.1
    have hx'S : x' ∈ S := hx'B.1
    have hgx := hinv (f x) ⟨x, hxS, rfl⟩
    have hgx' := hinv (f x') ⟨x', hx'S, rfl⟩
    have hdist : |x - x'| ≤ c⁻¹ * |f x - f x'| := by
      rcases lt_trichotomy x x' with h | h | h
      · have hs := hslope hxS hx'S h
        have hff : f x < f x' := by
          have hp : 0 < c * (x' - x) := mul_pos hc (sub_pos.mpr h)
          linarith
        rw [abs_of_nonpos (sub_nonpos.mpr h.le), abs_of_nonpos (sub_nonpos.mpr hff.le)]
        calc
          -(x - x') = x' - x := by ring
          _ = c⁻¹ * (c * (x' - x)) := by field_simp [ne_of_gt hc]
          _ ≤ c⁻¹ * (f x' - f x) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hc.le)
          _ = c⁻¹ * -(f x - f x') := by ring
      · subst x'
        simp
      · have hs := hslope hx'S hxS h
        have hff : f x' < f x := by
          have hp : 0 < c * (x - x') := mul_pos hc (sub_pos.mpr h)
          linarith
        rw [abs_of_nonneg (sub_nonneg.mpr h.le), abs_of_nonneg (sub_nonneg.mpr hff.le)]
        calc
          x - x' = c⁻¹ * (c * (x - x')) := by field_simp [ne_of_gt hc]
          _ ≤ c⁻¹ * (f x - f x') := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hc.le)
    calc
      edist (inv (f x)) (inv (f x')) = ENNReal.ofReal |x - x'| := by
        have hInvx : inv (f x) = x := hinj hgx.1 hxS hgx.2
        have hInvx' : inv (f x') = x' := hinj hgx'.1 hx'S hgx'.2
        rw [hInvx, hInvx', edist_dist, Real.dist_eq]
      _ ≤ ENNReal.ofReal (c⁻¹ * |f x - f x'|) := ENNReal.ofReal_le_ofReal hdist
      _ = ↑K * edist (f x) (f x') := by
        have hK : (K : ℝ) = c⁻¹ := rfl
        rw [ENNReal.coe_nnreal_eq, hK, edist_dist, Real.dist_eq]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  have himage : inv '' (f '' B) = B := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hzB, rfl⟩, rfl⟩
      have hy := hinv (f z) ⟨z, hzB.1, rfl⟩
      refine ⟨hy.1, ?_⟩
      change f (inv (f z)) ∈ A
      rw [hy.2]
      exact hzB.2
    · intro hxB
      refine ⟨f x, ⟨x, hxB, rfl⟩, ?_⟩
      have hy := hinv (f x) ⟨x, hxB.1, rfl⟩
      exact hinj hy.1 hxB.1 hy.2
  have hHaus := hLip.hausdorffMeasure_image_le (d := 1) (by norm_num)
  have hHaus' : Measure.hausdorffMeasure 1 (inv '' (f '' B)) ≤
      ENNReal.ofReal c⁻¹ * Measure.hausdorffMeasure 1 (f '' B) := by
    have hK : (K : ℝ) = c⁻¹ := rfl
    simpa only [ENNReal.rpow_one, ENNReal.coe_nnreal_eq, hK] using hHaus
  have hsubset : f '' B ⊆ A := by
    rintro y ⟨x, hx, rfl⟩
    exact hx.2
  have hcalc : volume B ≤ ENNReal.ofReal c⁻¹ * volume A := by
    calc
      volume B = Measure.hausdorffMeasure 1 B := by rw [hausdorffMeasure_real]
      _ = Measure.hausdorffMeasure 1 (inv '' (f '' B)) := by rw [himage]
      _ ≤ ENNReal.ofReal c⁻¹ * Measure.hausdorffMeasure 1 (f '' B) := hHaus'
      _ ≤ ENNReal.ofReal c⁻¹ * Measure.hausdorffMeasure 1 A := by
        gcongr
      _ = ENNReal.ofReal c⁻¹ * volume A := by rw [hausdorffMeasure_real]
  simpa [B] using hcalc

theorem rankSlopeDensityCanonicalRankDensity_of_deps :
    RankSlopeDensityCanonicalRankDensityStatement := by
  classical
  intro D E good κ hE hgood hae hκ hslope J hJ hnull
  let I : Set ℝ := Ioo 0 (1 - D.s)
  let S : Set ℝ := (E ∩ good) ∩ I
  have hEg : MeasurableSet (E ∩ good) := hE.inter hgood
  have hae' : ∀ᵐ w ∂(volume.restrict I), w ∈ good := by
    simpa [freeRanks, I] using hae
  have heq : E =ᵐ[volume.restrict I] E ∩ good := by
    filter_upwards [hae'] with w hw
    simp [hw]
  have hrestr : (freeRanks D.s).restrict E = volume.restrict S := by
    change (volume.restrict I).restrict E = volume.restrict S
    rw [Measure.restrict_congr_set heq]
    rw [Measure.restrict_restrict hEg]
  have hq : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  have hglobal : rankImage D E ≤ ENNReal.ofReal (2 / κ) • levelLength := by
    apply Measure.le_iff.2
    intro A hA
    let coeLevel : Level → ℝ := fun q => (q : ℝ)
    have hLevelEmb : MeasurableEmbedding coeLevel :=
      MeasurableEmbedding.subtype_coe (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    have hlen : volume (Subtype.val '' A) = levelLength A := by
      rw [levelLength]
      exact hLevelEmb.comap_apply volume A |>.symm
    have hmass := volume_preimage_le_of_rankSlope (S := S)
      (f := canonicalFreeRank D) (A := Subtype.val '' A) (c := κ / 2)
      (by positivity) hslope
    have hset : freeQuantile D ⁻¹' A ∩ S =
        S ∩ canonicalFreeRank D ⁻¹' (Subtype.val '' A) := by
      ext w
      constructor
      · rintro ⟨hwA, hwS⟩
        refine ⟨hwS, ?_⟩
        exact ⟨freeQuantile D w, hwA, rfl⟩
      · rintro ⟨hwS, q, hqA, hqeq⟩
        have hqeq' : freeQuantile D w = q := Subtype.ext hqeq.symm
        have hwA : freeQuantile D w ∈ A := hqeq'.symm ▸ hqA
        exact ⟨hwA, hwS⟩
    calc
      rankImage D E A = volume (freeQuantile D ⁻¹' A ∩ S) := by
        rw [rankImage, hrestr, Measure.map_apply hq hA, Measure.restrict_apply (hq hA)]
      _ ≤ ENNReal.ofReal ((κ / 2)⁻¹) * volume (Subtype.val '' A) := by
        rw [hset]
        exact hmass
      _ = ENNReal.ofReal (2 / κ) * levelLength A := by
        rw [hlen]
        congr 1
        field_simp [ne_of_gt hκ]
  let ν := rankImage D E
  have hJae : ∀ᵐ q ∂ν, q ∈ J := by
    rw [ae_iff]
    change ν Jᶜ = 0
    exact hnull
  have hJset : (Set.univ : Set Level) =ᵐ[ν] J := by
    filter_upwards [hJae] with q hq
    simp [hq]
  have hrestrictJ : ν = ν.restrict J := by
    simpa using (Measure.restrict_congr_set hJset)
  calc
    rankImage D E = (rankImage D E).restrict J := hrestrictJ
    _ ≤ (ENNReal.ofReal (2 / κ) • levelLength).restrict J :=
      Measure.restrict_mono_measure hglobal J
    _ = ENNReal.ofReal (2 / κ) • levelLength.restrict J := Measure.restrict_smul _ _ _

end SKUpper
