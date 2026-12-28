module
public import LowerChainPrice

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper QuantitativePaper
open scoped ENNReal

namespace SKSharp.LowerChain
noncomputable section
open SKSharp.Path

theorem Geometry.nested {D : Trial} {u W G C K : ℝ} {d : Flank.Chain D W G}
    (F : Geometry d u C K) (hu₀ : 0 ≤ u-2*W) (hu₁ : u+2*W ≤ 1) (i : ℕ) :
    d.l (i+1) ≤ d.l i ∧ d.r i ≤ d.r (i+1) := by
  have hp := halfWidth_step W i
  have hg := gap_pos d.active i
  refine ⟨?_,?_⟩
  · change (d.l (i+1):ℝ) ≤ d.l i
    rw [F.left_eq,leftLevel_real d.active.le hu₀ hu₁,leftLevel_real d.active.le hu₀ hu₁]
    linarith only [hp,hg]
  · change (d.r i:ℝ) ≤ d.r (i+1)
    rw [F.right_eq,rightLevel_real d.active.le hu₀ hu₁,rightLevel_real d.active.le hu₀ hu₁]
    linarith only [hp,hg]

theorem disp_left_le (D : Trial) {a b t : Level} (hab : a ≤ b) (hbt : b ≤ t)
    (ω : Point D) : disp D b t ω ≤ 4*disp D a t ω := by
  let _ : Nonempty (Icc b t) := ⟨⟨b,le_rfl,hbt⟩⟩
  apply ciSup_le
  intro q
  have h₁ := leDisp D ω (⟨q,hab.trans q.prop.1,q.prop.2⟩ : Icc a t)
  have h₂ := leDisp D ω (⟨b,hab,hbt⟩ : Icc a t)
  change ‖x D q ω-x D b ω‖^2 ≤ _
  have he : x D q ω-x D b ω = (x D q ω-x D a ω)-(x D b ω-x D a ω) := by abel
  rw [he]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖x D q ω-x D a ω‖-‖x D b ω-x D a ω‖),h₁,h₂]

theorem radius_left_le (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ)
    {W : ℝ} (hW : 0 ≤ W) {a b t : Level} (hab : a ≤ b) (hbt : b ≤ t) {p : ℕ}
    (hp : 0 < p) : Flank.radius D W p b t ≤ 4*Flank.radius D W p a t := by
  have : IsProbabilityMeasure (physicalLaw D) := vectorMeasureSpinPathLaw_probability
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have : IsProbabilityMeasure (law D) := by unfold law; infer_instance
  have hat : a ≤ t := hab.trans hbt
  have hM := Flank.trivial_disp hN hρ hat p
  have hB : MomentBound (law D) p (disp D a t) (lpNorm (disp D a t) (p:ENNReal) (law D)) :=
    (MomentBound.iff_norm hp hM.bounded lpNorm_nonneg).mpr le_rfl
  have hD : MomentBound (law D) p (disp D b t)
      (4*lpNorm (disp D a t) (p:ENNReal) (law D)) := by
    have h := hB.scale 4
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] at h
    refine h.mono (dispMeas hN hρ hbt).aestronglyMeasurable (.of_forall fun ω => ?_)
    have hp₀ : 0 ≤ disp D b t ω := (sq_nonneg _).trans (leDisp D ω (⟨b,le_rfl,hbt⟩ : Icc b t))
    exact (abs_of_nonneg hp₀).trans_le ((disp_left_le D hab hbt ω).trans (le_abs_self _))
  have hV := Flank.trivial_dev hN hρ hat p
  have hV' : MemLp (Flank.devPeak D a t) (p:ENNReal) (law D) := hV.bounded.mono_exponent le_top
  have hv (ω : Point D) : Flank.devPeak D b t ω ≤ Flank.devPeak D a t ω := by
    let _ : Nonempty (Icc b t) := ⟨⟨b,le_rfl,hbt⟩⟩
    exact ciSup_le fun q => Flank.le_devPeak D ω (⟨q,hab.trans q.prop.1,q.prop.2⟩ : Icc a t)
  have hVol := lpNorm_mono_real (f := Flank.devPeak D b t) hV' fun ω => by
    have h₀ : 0 ≤ Flank.devPeak D b t ω :=
      (abs_nonneg _).trans (Flank.le_devPeak D ω (⟨b,le_rfl,hbt⟩ : Icc b t))
    exact (Real.norm_of_nonneg h₀).trans_le (hv ω)
  unfold Flank.radius
  have hV₀ : 0 ≤ lpNorm (Flank.devPeak D a t) (p:ENNReal) (law D) := lpNorm_nonneg
  linarith only [hD.norm hp,hVol,hW,hV₀]

end
end SKSharp.LowerChain
