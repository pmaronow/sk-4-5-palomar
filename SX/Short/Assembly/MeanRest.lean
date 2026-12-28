module

public import SX.Short.Statements.MeanRest
public import SX.Short.Assembly.GrowthBase

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

namespace Mean

theorem slice_le {s n} {x : ShortCase s n} (y : Slice x) : y.μ ≤ x.η₀ :=
  (shortMeanSelected_dom _ _ _ _ _).trans y.caps.sub

theorem rest (lists : ShortMeanListStatement) (base : GrowthBaseStatement)
    (cut : GrowthTruncationStatement) (core : CoreStatement) (growth : GrowthStatement)
    (frame : FrameStatement) (fifth : FifthStatement) (site : SiteStatement)
    (restore : RestoreStatement) (rate : RestoreRateStatement) : RestStatement := by
  intro u s
  obtain ⟨a,ha⟩ := restore site u.norm.1 u.err.1 s
  obtain ⟨d,hd⟩ := (growth_both base (growth_next base cut) (setup s)).exists
  filter_upwards [rate s a] with k hk
  filter_upwards [hd] with n hn
  intro x _ f y
  have valid := lists x y.ζ y.j y.b y.caps
  obtain ⟨gb,gt⟩ := hn (row y valid)
  have hcore := core u f
  have dom := slice_le y
  have h : ∀ᵐ p ∂y.μ, |f.meanRest p| ≤ restoreCap x a := by
    filter_upwards [ae_mono dom hcore.1.2.2, growth y valid d gb] with p hp he
    have hs := (hcore.2.1 p hp.1).2
    exact ha f p hp.1 hs (fifth f gt p (frame f p hp.1 hs he))
  let : IsFiniteMeasure y.μ := valid.listFinite
  let : IsFiniteMeasure x.η₀ := x.finiteBase
  have hm : y.μ.real univ ≤ 1 :=
    (ENNReal.toReal_mono (measure_ne_top _ _) (dom univ)).trans hcore.1.1
  have hc := integrable_const (μ := y.μ) (restoreCap x a)
  have hi := hc.mono' (hcore.2.2.2.1.mono_measure dom)
    (h.mono fun _ hl => by rwa [Real.norm_eq_abs])
  refine ⟨hi,(integral_mono_ae hi.abs hc h).trans ?_⟩
  rw [integral_const,smul_eq_mul]
  exact (mul_le_of_le_one_left (hk n x).1 hm).trans (hk n x).2

end Mean

end
end SKSharp
