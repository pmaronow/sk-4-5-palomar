module
public import SKPortable.Quantiles
public import Mathlib.Probability.CDF

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SKPortable

private theorem restrictedQuantile_monoOn (η : Measure RankLevel) :
    MonotoneOn (restrictedQuantile η) (Iic (η.real univ)) := by
  intro u hu v hv huv
  unfold restrictedQuantile
  change max 0 (min 1 _) ≤ max 0 (min 1 _)
  apply max_le_max_left
  apply min_le_min_left
  change sInf {x : ℝ | x ∈ Icc 0 1 ∧ u ≤ η.real {q | (q : ℝ) ≤ x}} ≤
    sInf {x : ℝ | x ∈ Icc 0 1 ∧ v ≤ η.real {q | (q : ℝ) ≤ x}}
  apply csInf_le_csInf
    (s := {x : ℝ | x ∈ Icc 0 1 ∧ v ≤ η.real {q | (q : ℝ) ≤ x}})
    (t := {x : ℝ | x ∈ Icc 0 1 ∧ u ≤ η.real {q | (q : ℝ) ≤ x}})
  · exact ⟨0, fun _ hx => hx.1.1⟩
  · refine ⟨1, ⟨right_mem_Icc.mpr zero_le_one, ?_⟩⟩
    have hset : {q : RankLevel | (q : ℝ) ≤ 1} = univ := by
      ext q
      simp [q.property.2]
    rw [hset]
    exact hv.trans le_rfl
  · intro x hx
    exact ⟨hx.1, le_trans huv hx.2⟩

private theorem restrictedQuantile_sublevel (η : Measure RankLevel)
    (hfinite : η univ < ⊤) {w : ℝ} (hw : 0 < w) (hwM : w ≤ η.real univ)
    (q : RankLevel) :
    restrictedQuantile η w ≤ q ↔ w ≤ η.real {z | (z : ℝ) ≤ q} := by
  haveI : IsFiniteMeasure η := ⟨hfinite⟩
  have hM : 0 < η.real univ := lt_of_lt_of_le hw hwM
  have hη0 : η univ ≠ 0 := by
    intro hz
    have : η.real univ = 0 := by simp [Measure.real, hz]
    linarith
  let ν : Measure ℝ := (η univ)⁻¹ • η.map Subtype.val
  have hνprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    change ((η univ)⁻¹ • η.map Subtype.val) univ = 1
    rw [Measure.smul_apply, Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    exact ENNReal.inv_mul_cancel hη0 hfinite.ne
  let c : ℝ := (η univ)⁻¹.toReal
  have hc : 0 < c := by
    dsimp [c]
    apply ENNReal.toReal_pos
    · simpa using hfinite.ne
    · exact ENNReal.inv_ne_top.mpr hη0
  have hcdf (x : ℝ) :
      ProbabilityTheory.cdf ν x = c * η.real {z | (z : ℝ) ≤ x} := by
    rw [ProbabilityTheory.cdf_eq_real]
    change (((η univ)⁻¹ • η.map Subtype.val).real (Iic x)) = _
    rw [measureReal_ennreal_smul_apply,
      map_measureReal_apply measurable_subtype_coe measurableSet_Iic]
    simp only [c, Set.preimage, Set.mem_Iic]
  let F : ℝ → ℝ := fun x => η.real {z | (z : ℝ) ≤ x}
  have hcdfF (x : ℝ) : ProbabilityTheory.cdf ν x = c * F x := by
    simpa [F] using hcdf x
  have hsub :
      restrictedQuantile η w ≤ q ↔ w ≤ η.real {z | (z : ℝ) ≤ q} := by
    constructor
    · intro hQ
      change w ≤ F q
      by_contra hlt
      have hFw : F q < w := lt_of_not_ge hlt
      have hqone : (q : ℝ) ≠ 1 ∨ w ≤ F q := by
        by_cases hq : (q : ℝ) = 1
        · right
          have hset : {z : RankLevel | (z : ℝ) ≤ q} = univ := by
            ext z
            simp [hq, z.property.2]
          change w ≤ η.real {z : RankLevel | (z : ℝ) ≤ (q : ℝ)}
          rw [hset]
          exact hwM
        · exact Or.inl hq
      rcases hqone with hqne | hcontr
      · have hq_lt : (q : ℝ) < 1 := lt_of_le_of_ne q.property.2 hqne
        have hε : 0 < c * w - c * F q := by nlinarith
        obtain ⟨δ, hδpos, hδ⟩ :=
          (Metric.continuousWithinAt_iff.mp ((ProbabilityTheory.cdf ν).right_continuous (q : ℝ)))
            (c * w - c * F q) hε
        let r : ℝ := (q : ℝ) + δ / 2
        have hqr : (q : ℝ) < r := by dsimp [r]; linarith
        have hrIci : r ∈ Ici (q : ℝ) := hqr.le
        have hrdist : dist r (q : ℝ) < δ := by
          dsimp [r]
          rw [Real.dist_eq]
          calc
            |(q : ℝ) + δ / 2 - (q : ℝ)| = |δ / 2| := by congr 1 <;> ring
            _ = δ / 2 := abs_of_pos (by linarith)
            _ < δ := by linarith
        have hclose := hδ hrIci hrdist
        rw [hcdfF r, hcdfF q] at hclose
        have hdist : |c * F r - c * F q| < c * w - c * F q := by
          simpa [Real.dist_eq] using hclose
        have hrF : F r < w := by
          rcases abs_lt.mp hdist with ⟨hlo, hhi⟩
          nlinarith
        have hTne : {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ F x}.Nonempty := by
          refine ⟨1, ⟨right_mem_Icc.mpr zero_le_one, ?_⟩⟩
          have hset : {z : RankLevel | (z : ℝ) ≤ 1} = univ := by
            ext z
            simp [z.property.2]
          simpa [F, hset] using hwM
        have hbound : ∀ x ∈ {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ F x}, r ≤ x := by
          intro x hx
          by_contra hxr
          have hxr' : x ≤ r := (lt_of_not_ge hxr).le
          have hmono : F x ≤ F r := by
            apply measureReal_mono (s₂ := {z : RankLevel | (z : ℝ) ≤ r})
            intro z hz
            exact le_trans hz hxr'
          exact (not_lt_of_ge hx.2) (lt_of_le_of_lt hmono hrF)
        have hrlower : r ≤ sInf {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ F x} :=
          le_csInf hTne hbound
        change max 0 (min 1 (sInf {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ F x})) ≤ (q : ℝ) at hQ
        have hmin : min 1 (sInf {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ F x}) ≤ (q : ℝ) :=
          (max_le_iff.mp hQ).2
        have hInf : sInf {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ F x} ≤ (q : ℝ) :=
          (min_le_iff.mp hmin).resolve_left (not_le_of_gt hq_lt)
        linarith
      · exact (not_lt_of_ge hcontr) hFw
    · intro hwq
      change max 0 (min 1 (sInf {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ F x})) ≤ (q : ℝ)
      have hmem : (q : ℝ) ∈ {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ F x} :=
        ⟨q.property, hwq⟩
      have hInf : sInf {x : ℝ | x ∈ Icc 0 1 ∧ w ≤ F x} ≤ (q : ℝ) :=
        csInf_le (⟨0, fun _ hx => hx.1.1⟩) hmem
      exact max_le q.property.1 (min_le_right 1 _ |>.trans hInf)
  exact hsub

private theorem rankFullPushforward (η : Measure RankLevel) (hfinite : η univ < ⊤)
    (hM : 0 < η.real univ) :
    (volume.restrict (Ioo 0 (η.real univ))).map (restrictedQuantile η) = η := by
  have hmono := restrictedQuantile_monoOn η
  have hQae : AEMeasurable (restrictedQuantile η)
      (volume.restrict (Ioo 0 (η.real univ))) := by
    apply aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    intro x hx y hy hxy
    exact hmono hx.2.le hy.2.le hxy
  have hfiniteL : (volume.restrict (Ioo 0 (η.real univ))) univ < ⊤ := by
    simp [Measure.restrict_apply_univ, Real.volume_Ioo, hM.le]
  haveI : IsFiniteMeasure η := ⟨hfinite⟩
  haveI : IsFiniteMeasure (volume.restrict (Ioo 0 (η.real univ))) := ⟨hfiniteL⟩
  haveI : IsFiniteMeasure ((volume.restrict (Ioo 0 (η.real univ))).map
      (restrictedQuantile η)) := Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_Iic
  intro q
  have hFleM : rankCDF η q ≤ η.real univ := by
    exact measureReal_mono (subset_univ _) hfinite.ne
  have hpre : (restrictedQuantile η ⁻¹' Iic q) ∩ Ioo 0 (η.real univ) =
      Ioc 0 (rankCDF η q) ∩ Ioo 0 (η.real univ) := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨hQ, hw⟩
      exact ⟨⟨hw.1, (restrictedQuantile_sublevel η hfinite hw.1 hw.2.le q).mp hQ⟩, hw⟩
    · rintro ⟨⟨hwpos, hwF⟩, hw⟩
      exact ⟨(restrictedQuantile_sublevel η hfinite hwpos hw.2.le q).mpr hwF, hw⟩
  have hvol : volume (Ioc 0 (rankCDF η q) ∩ Ioo 0 (η.real univ)) =
      ENNReal.ofReal (rankCDF η q) := by
    by_cases hEq : rankCDF η q = η.real univ
    · have hs : Ioc 0 (rankCDF η q) ∩ Ioo 0 (η.real univ) = Ioo 0 (η.real univ) := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨⟨h0, hxF⟩, hxM⟩
          exact ⟨h0, hxM.2⟩
        · rintro ⟨h0, hxM⟩
          exact ⟨⟨h0, hEq ▸ hxM.le⟩, ⟨h0, hxM⟩⟩
      rw [hs, Real.volume_Ioo, hEq]
      simp
    · have hlt : rankCDF η q < η.real univ := lt_of_le_of_ne hFleM hEq
      have hs : Ioc 0 (rankCDF η q) ∩ Ioo 0 (η.real univ) = Ioc 0 (rankCDF η q) := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
        constructor
        · rintro ⟨hx, _⟩
          exact hx
        · rintro ⟨h0, hxF⟩
          exact ⟨⟨h0, hxF⟩, ⟨h0, lt_of_le_of_lt hxF hlt⟩⟩
      rw [hs, Real.volume_Ioc]
      simp
  rw [Measure.map_apply_of_aemeasurable hQae measurableSet_Iic,
    Measure.restrict_apply₀ (hQae.nullMeasurableSet_preimage measurableSet_Iic), hpre, hvol]
  simpa [rankCDF] using (ofReal_measureReal (μ := η) (s := Iic q)).symm

end SKPortable

public theorem SKPortable.W.K_rank_window_law_20897b69327e.main :
    SKPortable.RankWindowLawStatement := by
  intro η hfinite a b ha hab hb
  have hmono := restrictedQuantile_monoOn η
  have hQaeSlice : ∀ (hgap : a < b),
      AEMeasurable (restrictedQuantile η) (volume.restrict (Ioo a b)) := by
    intro hgap
    apply aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    intro x hx y hy hxy
    exact hmono (le_of_lt (lt_of_lt_of_le hx.2 hb))
      (le_of_lt (lt_of_lt_of_le hy.2 hb)) hxy
  have hQaeFull : ∀ (hgap : a < b),
      AEMeasurable (restrictedQuantile η)
        (volume.restrict (Ioo 0 (η.real univ))) := by
    intro _
    apply aemeasurable_restrict_of_monotoneOn measurableSet_Ioo
    intro x hx y hy hxy
    exact hmono hx.2.le hy.2.le hxy
  have hmass : (rankSlice η a b) univ = ENNReal.ofReal (b - a) := by
    by_cases hgap : a < b
    · rw [rankSlice, Measure.map_apply_of_aemeasurable (hQaeSlice hgap) MeasurableSet.univ]
      simp [Real.volume_Ioo]
    · have hba : b ≤ a := le_of_not_gt hgap
      have heq : a = b := le_antisymm hab hba
      subst b
      simp [rankSlice, Real.volume_Ioo]
  have hdom : rankSlice η a b ≤ η := by
    by_cases hgap : a < b
    · have hMpos : 0 < η.real univ :=
        lt_of_lt_of_le (lt_of_le_of_lt ha hgap) hb
      have hsubset : Ioo a b ⊆ Ioo 0 (η.real univ) := by
        intro x hx
        exact ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
      have hrestr : volume.restrict (Ioo a b) ≤
          volume.restrict (Ioo 0 (η.real univ)) :=
        Measure.restrict_mono_set volume hsubset
      have hmap := Measure.map_mono_of_aemeasurable hrestr (hQaeFull hgap)
      calc
        rankSlice η a b = (volume.restrict (Ioo a b)).map (restrictedQuantile η) := rfl
        _ ≤ (volume.restrict (Ioo 0 (η.real univ))).map (restrictedQuantile η) := hmap
        _ = η := rankFullPushforward η hfinite hMpos
    · have hba : b ≤ a := le_of_not_gt hgap
      have heq : a = b := le_antisymm hab hba
      subst b
      simpa [rankSlice] using Measure.zero_le η
  refine ⟨hmass, hdom, ?_⟩
  intro hgap
  have hlen : 0 < b - a := sub_pos.mpr hgap
  have hlen0 : ENNReal.ofReal (b - a) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hlen
  have hlenTop : ENNReal.ofReal (b - a) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hscaled : windowLaw η a b ≤ (ENNReal.ofReal (b - a))⁻¹ • η := by
    change (ENNReal.ofReal (b - a))⁻¹ • rankSlice η a b ≤
      (ENNReal.ofReal (b - a))⁻¹ • η
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.smul_apply, Measure.smul_apply]
    gcongr
  refine ⟨?_, hscaled, ?_⟩
  · refine ⟨?_⟩
    simp only [windowLaw, Measure.smul_apply, hmass]
    exact ENNReal.inv_mul_cancel hlen0 hlenTop
  · have hac : ((ENNReal.ofReal (b - a))⁻¹ • η) ≪ η := by
      intro s hs
      simp [Measure.smul_apply, hs]
    exact (Measure.support_mono hscaled).trans hac.support_mono
