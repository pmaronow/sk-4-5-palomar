module
public import SX.Long.Statements.Fresh

namespace SKSharp.Long.Proofs

open Filter MeasureTheory

private theorem clip_eq_self_of_abs_le {c x : ℝ} (h : |x| ≤ c) :
    max (-c) (min c x) = x := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [min_eq_right h2, max_eq_right h1]

private theorem abs_clip_le {c x : ℝ} (hc : 0 ≤ c) :
    |max (-c) (min c x)| ≤ c :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

public theorem Clamp : SKSharp.Long.ClampStatement := by
  unfold SKSharp.Long.ClampStatement SKSharp.Long.Local
  intro D i t _hB χ hχ L f hf w _hw P hP hbd
  have : IsFiniteMeasure χ := hχ.finite
  have hL : 0 ≤ L := hf.pos
  obtain ⟨hPm, _hPi, hPae⟩ := hP
  obtain ⟨_hbdm, _hbdi, hbdae⟩ := hbd
  refine ⟨fun z ω => max (-(4*L)) (min (4*L) (P z ω)), ?_, ?_⟩
  · unfold SKSharp.Long.PricedVersion SKSharp.LongVersion
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show Measurable (fun p => max (-(4*L)) (min (4*L) (Function.uncurry P p)))
      exact measurable_const.max (measurable_const.min hPm)
    · have hm : Measurable (fun p => max (-(4*L)) (min (4*L) (Function.uncurry P p))) :=
        measurable_const.max (measurable_const.min hPm)
      refine (integrable_const (4*L)).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs]
      exact abs_clip_le (by linarith)
    · filter_upwards [hPae, hbdae] with z hz1 hz2
      refine EventuallyEq.trans ?_ hz1
      filter_upwards [hz2] with ω hω
      exact clip_eq_self_of_abs_le hω
    · intro z ω
      exact abs_clip_le (by linarith)
  · intro b
    filter_upwards [hbdae] with z hz
    intro y
    unfold SKSharp.Long.Hfun
    apply integral_congr_ae
    filter_upwards [hz] with ω hω
    simp only [clip_eq_self_of_abs_le hω]

end SKSharp.Long.Proofs
