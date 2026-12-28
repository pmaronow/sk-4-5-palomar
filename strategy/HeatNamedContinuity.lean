module
public import HeatSpineThreeSlots
public import HeatThreeTwigNames
public import HeatL6FirstPrice

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open CompactShape SKSharp.Thermal SKSharp.Path

variable {X : Type} (D : Trial)
variable {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]

theorem namedTrialEndpoint_continuous (hρ : 0<D.ρ) (M : Finset X) (s : CompactShape X)
    (q : Y → clocks s) (hq : Continuous q) (F : Y → Assignment (Configuration D.N) M → ℝ)
    (hF : ∀ v, Continuous (fun y => F y v)) :
    Continuous (fun y => namedTrialEndpoint D hρ M (F y) (CompactShape.realize s (q y))) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  exact endpointValue_tendsto (trialCompleted D hρ) D.s tendsto_const_nhds monotone_id rfl continuous_id
    (fun y t _ z => F y (readNames M t z)) (fun t _ z => F y (readNames M t z)) s
    ((clockTendsto_iff s q (q y)).mpr hq.continuousAt.tendsto)
    (fun σ => (hF (readNames M s σ)).continuousAt.tendsto)

set_option backward.isDefEq.respectTransparency false in
theorem namedTwoSlots_continuous (hρ : 0<D.ρ) (M : Finset X) (A : Multiset X) (s t : CompactShape X)
    (p q : Y → Level) (hp : Continuous p) (hq : Continuous q) (u : Y → clocks s) (v : Y → clocks t)
    (hu : Continuous u) (hv : Continuous v) (F : Y → Assignment (Configuration D.N) M → ℝ)
    (hF : ∀ z, Continuous (fun y => F y z)) :
    Continuous (fun y => namedTrialEndpoint D hρ M (F y)
      ((twoSlots (p y) (q y) (CompactShape.realize s (u y)) (CompactShape.realize t (v y))).plug (.leaf A))) := by
  let S : CompactShape X := .fork (.cons (.fork (.cons (.leaf A) (.cons t .nil))) (.cons s .nil))
  let Q (y : Y) : clocks S := (p y,((q y,((),(v y,()))),(u y,())))
  have hQ : Continuous Q := hp.prodMk ((hq.prodMk (continuous_const.prodMk (hv.prodMk continuous_const))).prodMk
    (hu.prodMk continuous_const))
  exact namedTrialEndpoint_continuous D hρ M S Q hQ F hF

set_option backward.isDefEq.respectTransparency false in
theorem namedThreeTwigs_continuous (hρ : 0<D.ρ) (M : Finset X) (a b c x : X)
    (p q u : Y → Level) (hp : Continuous p) (hq : Continuous q) (hu : Continuous u)
    (F : Y → Assignment (Configuration D.N) M → ℝ) (hF : ∀ z, Continuous (fun y => F y z)) :
    Continuous (fun y => namedTrialEndpoint D hρ M (F y) ((threeTwigs (p y) (q y) (u y) a b c).plug (CompactTree.twig x))) := by
  let s : CompactShape X := .leaf {x}
  let X₃ : CompactShape X := .fork (.cons s (.cons (.leaf {c}) .nil))
  let X₂ : CompactShape X := .fork (.cons X₃ (.cons (.leaf {b}) .nil))
  let X₁ : CompactShape X := .fork (.cons X₂ (.cons (.leaf {a}) .nil))
  let Q (y : Y) : clocks X₁ := (p y,((q y,((u y,((),((),()))),((),()))),((),())))
  have hQ : Continuous Q := hp.prodMk ((hq.prodMk ((hu.prodMk continuous_const).prodMk continuous_const)).prodMk continuous_const)
  exact namedTrialEndpoint_continuous D hρ M X₁ Q hQ F hF

theorem localPower_continuous (w : ℝ) (m : ℕ) (σ : PairSpin D) : Continuous (fun q : Level => localPower D q w m σ) := by
  unfold localPower
  exact ((continuous_const.sub (continuous_vectorMeanOverlap D.profile.val D.β (oldTime D) D.s (oldTimeBound D))).div_const w).abs.pow m

end
end SKSharp.Heat.Spine
