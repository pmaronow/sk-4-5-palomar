module
public import SX.Long.Statements.Spine

namespace SKSharp.Long.Proofs

open MeasureTheory

private lemma abs_sub_le_abs_add_spine (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  calc |a - b| = |a + -b| := by rw [sub_eq_add_neg]
    _ ≤ |a| + |-b| := abs_add_le _ _
    _ = |a| + |b| := by rw [abs_neg]

private lemma diag_measurable_spine : Measurable SKSharp.Long.diag := by
  show Measurable (fun z : SKSharp.LongList => (z.2, z.2))
  exact measurable_snd.prodMk measurable_snd

private lemma scale_true_spine (d : SKSharp.Long.Row) :
    SKSharp.Long.Spine.scale d true = d.restScale := by
  simp [SKSharp.Long.Spine.scale]

private lemma law_false_spine (d : SKSharp.Long.Row) :
    SKSharp.Long.Spine.law d false = d.π := by
  simp [SKSharp.Long.Spine.law]

private lemma law_true_spine (d : SKSharp.Long.Row) :
    SKSharp.Long.Spine.law d true = d.π.map SKSharp.Long.diag := by
  simp [SKSharp.Long.Spine.law]

public theorem SpineSubtract : SKSharp.Long.Spine.SubtractStatement := by
  intro d t hd hb hW hT4
  have ht16 : (16:ℝ) ≤ t := by
    unfold SKSharp.Long.Spine.Band at hb
    exact hb.2.1
  obtain ⟨hH, -, -, hM, -, -⟩ := hd.pos
  have hr0 : 0 ≤ d.restScale := le_trans (div_nonneg hH.le hM.le) hd.rest
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  unfold SKSharp.Long.Spine.WholePrice at hW
  have hGF := hW true 0 h0 false
  have hGT := hW true 0 h0 true
  rw [law_false_spine, scale_true_spine] at hGF
  rw [law_true_spine, scale_true_spine] at hGT
  unfold SKSharp.Long.Paid at hGF hGT
  obtain ⟨-, -, -, -, -, hgF⟩ := hd.bounds false
  obtain ⟨-, -, -, -, -, hgT⟩ := hd.bounds true
  rw [law_false_spine] at hgF
  rw [law_true_spine] at hgT

  have hFπ : d.term 4 =ᵐ[d.π] SKSharp.Long.Spine.total d true 0 .actual := by
    filter_upwards [hgF] with z hz
    exact hT4 z hz
  have hFν : d.term 4 =ᵐ[d.π.map SKSharp.Long.diag]
      SKSharp.Long.Spine.total d true 0 .actual := by
    filter_upwards [hgT] with z hz
    exact hT4 z hz

  have hFπI : Integrable (d.term 4) d.π := hGF.1.congr hFπ.symm
  have hFνI : Integrable (d.term 4) (d.π.map SKSharp.Long.diag) :=
    hGT.1.congr hFν.symm
  have hFdiag : Integrable (fun z => d.term 4 (SKSharp.Long.diag z)) d.π :=
    (integrable_map_measure hFνI.aestronglyMeasurable
      diag_measurable_spine.aemeasurable).1 hFνI

  have hFπA : ∫ z, |d.term 4 z| ∂d.π ≤ t^10 * d.restScale := by
    have e : ∫ z, |d.term 4 z| ∂d.π
        = ∫ z, |SKSharp.Long.Spine.total d true 0 .actual z| ∂d.π := by
      apply integral_congr_ae
      filter_upwards [hFπ] with z hz
      simp only [hz]
    rw [e]
    exact hGF.2

  have hA : ∫ z, |d.term 4 (SKSharp.Long.diag z)| ∂d.π ≤ t^10 * d.restScale := by
    have hFνA : Integrable (fun w => |d.term 4 w|) (d.π.map SKSharp.Long.diag) :=
      hFνI.abs
    have e : ∫ z, |d.term 4 (SKSharp.Long.diag z)| ∂d.π
        = ∫ w, |d.term 4 w| ∂(d.π.map SKSharp.Long.diag) :=
      (integral_map diag_measurable_spine.aemeasurable
        hFνA.aestronglyMeasurable).symm
    have e2 : ∫ w, |d.term 4 w| ∂(d.π.map SKSharp.Long.diag)
        = ∫ w, |SKSharp.Long.Spine.total d true 0 .actual w|
            ∂(d.π.map SKSharp.Long.diag) := by
      apply integral_congr_ae
      filter_upwards [hFν] with w hw
      simp only [hw]
    rw [e, e2]
    exact hGT.2

  have hmixI : Integrable d.mixed d.π := hFdiag.sub hFπI
  unfold SKSharp.Long.Paid
  refine ⟨hmixI, ?_⟩
  have hpt : ∀ z, |d.mixed z| ≤ |d.term 4 (SKSharp.Long.diag z)| + |d.term 4 z| := by
    intro z
    show |d.term 4 (SKSharp.Long.diag z) - d.term 4 z| ≤ _
    exact abs_sub_le_abs_add_spine _ _
  have hsum : ∫ z, |d.mixed z| ∂d.π
      ≤ ∫ z, (|d.term 4 (SKSharp.Long.diag z)| + |d.term 4 z|) ∂d.π :=
    integral_mono hmixI.abs (hFdiag.abs.add hFπI.abs) (fun z => hpt z)
  have hadd : ∫ z, (|d.term 4 (SKSharp.Long.diag z)| + |d.term 4 z|) ∂d.π
      = ∫ z, |d.term 4 (SKSharp.Long.diag z)| ∂d.π + ∫ z, |d.term 4 z| ∂d.π :=
    integral_add hFdiag.abs hFπI.abs
  have hkey : 2 * (t^10 * d.restScale) ≤ t^11 * d.restScale := by
    have ht0 : (0:ℝ) ≤ t := by linarith
    have hp : 0 ≤ t^10 * d.restScale := mul_nonneg (pow_nonneg ht0 _) hr0
    nlinarith [mul_nonneg hp (by linarith : (0:ℝ) ≤ t - 2)]
  linarith [hsum, hadd, hA, hFπA, hkey]

end SKSharp.Long.Proofs
