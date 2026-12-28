module
public import SX.Short.Statements.TiesPair

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

private theorem proj_clip_meas (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (q : Level) :
    Measurable (fun z : Sample D => SKSharp.UpperFlank.projectedClipAt D H q z) :=
  SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.mfix
    (SKSharp.UpperFlank.projectedClipAt_joint D hρ H) q

private theorem centered_self_meas (D : Trial) (u : Level) :
    Measurable (fun z : Sample D => centeredSelf D u z) :=
  SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.mcq D u

private theorem path_integral_eq (D : Trial) (f : Sample D → ℝ) (hf : Measurable f) :
    ∫ ω : SKSharp.Path.Point D, f (show Sample D from ω) ∂SKSharp.Path.law D
      = ∫ z, f z ∂physicalLaw D :=
  SKSharp.Thermal.integralCompletion (physicalLaw D) hf

private theorem proj_clip_integral_zero (D : Trial) (hρ : 0 < D.ρ) (H : ℝ) (hH : 0 < H)
    (q : Level) :
    ∫ z, SKSharp.UpperFlank.projectedClipAt D H q z ∂physicalLaw D = 0 := by
  have hP : IsProbabilityMeasure (physicalLaw D) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.P_prob D
  have hmeas : Measurable (fun z : Sample D => SKSharp.UpperFlank.pairClipAt D H q z) :=
    SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c.mfix
      (SKSharp.UpperFlank.pairClipAt_joint D hρ H) q
  have hint : Integrable (fun z : Sample D => SKSharp.UpperFlank.pairClipAt D H q z)
      (physicalLaw D) :=
    Integrable.of_bound hmeas.aestronglyMeasurable H
      (ae_of_all _ fun z => by
        simpa only [Real.norm_eq_abs] using
          SKSharp.UpperFlank.pairClipAt_abs_le D hH.le q z)
  have hsplit : ∫ z, SKSharp.UpperFlank.projectedClipAt D H q z ∂physicalLaw D
      = (∫ z, SKSharp.UpperFlank.pairClipAt D H q z ∂physicalLaw D)
        - SKSharp.UpperFlank.clipMeanAt D H q := by
    unfold SKSharp.UpperFlank.projectedClipAt
    rw [integral_sub hint (integrable_const _), integral_const]
    simp
  rw [hsplit]
  unfold SKSharp.UpperFlank.clipMeanAt
  exact sub_self _

private theorem proj_clip_cov_eq (D : Trial) (H : ℝ) (q u : Level) :
    ∫ z, SKSharp.UpperFlank.projectedClipAt D H q z * centeredSelf D u z ∂physicalLaw D
      = SKSharp.UpperFlank.clippedCovarianceAt D H u q := by
  unfold SKSharp.UpperFlank.clippedCovarianceAt
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

public theorem ShortTieMoments : SKSharp.ShortTieMomentsStatement := by
  unfold SKSharp.ShortTieMomentsStatement
  intro hS d H W hH hW q u hu1 hu2 hg1 hg2 hav
  obtain ⟨hav1, hav2⟩ := hav
  unfold SKSharp.ShortTieMoments
  dsimp only
  have hρ : 0 < d.D.ρ := d.ht.1
  have h2 : 2 ≤ d.D.N := by
    rw [d.hN]
    have := d.hm
    omega

  have s1 := hS d.D d.ht h2 d.hc d.mass 1 (![q], u) hu1 (SKSharp.shortTieClip d.D H q) hg1
  have s2 := hS d.D d.ht h2 d.hc d.mass 2 (![q, u], u) hu2
    (SKSharp.shortTieMixed d.D H W q u) hg2
  obtain ⟨_, hY1, hX1⟩ := s1
  obtain ⟨_, hY2, _⟩ := s2

  have hY0 : SKSharp.jointExpect d.D d.ht.1 (SKSharp.jointTree (![q], u))
      (SKSharp.shortTieClip d.D H q) = 0 := by
    rw [hY1, integral_congr_ae hav1]
    exact (path_integral_eq d.D _ (proj_clip_meas d.D hρ H q)).trans
      (proj_clip_integral_zero d.D hρ H hH q)

  have hae1 : (fun ω : SKSharp.Path.Point d.D =>
      SKSharp.jointSideAverage d.D (![q], u) (SKSharp.shortTieClip d.D H q) ω
        * centeredSelf d.D u ω)
      =ᵐ[SKSharp.Path.law d.D]
      (fun ω : SKSharp.Path.Point d.D =>
        SKSharp.UpperFlank.projectedClipAt d.D H q ω * centeredSelf d.D u ω) := by
    filter_upwards [hav1] with ω hω
    rw [hω]
  have hX0 : SKSharp.jointExpect d.D d.ht.1 (SKSharp.jointTree (![q], u))
      (SKSharp.Heat.Sites.timesOverlap (SKSharp.shortTieClip d.D H q) (none, false) (none, true))
      = SKSharp.UpperFlank.clippedCovarianceAt d.D H u q := by
    rw [hY0, mul_zero, sub_zero] at hX1
    rw [hX1, integral_congr_ae hae1]
    exact (path_integral_eq d.D _
      ((proj_clip_meas d.D hρ H q).mul (centered_self_meas d.D u))).trans
      (proj_clip_cov_eq d.D H q u)

  have hY2' : SKSharp.jointExpect d.D d.ht.1 (SKSharp.jointTree (![q, u], u))
      (SKSharp.shortTieMixed d.D H W q u)
      = SKSharp.UpperFlank.clippedCovarianceAt d.D H u q / (H * W) := by
    have hdiv : ∫ z, SKSharp.UpperFlank.projectedClipAt d.D H q z * centeredSelf d.D u z / (H * W)
        ∂physicalLaw d.D
        = SKSharp.UpperFlank.clippedCovarianceAt d.D H u q / (H * W) := by
      rw [integral_div, proj_clip_cov_eq]
    have hm : Measurable (fun z : Sample d.D =>
        SKSharp.UpperFlank.projectedClipAt d.D H q z * centeredSelf d.D u z / (H * W)) :=
      ((proj_clip_meas d.D hρ H q).mul (centered_self_meas d.D u)).div_const (H * W)
    rw [hY2, integral_congr_ae hav2]
    exact (path_integral_eq d.D _ hm).trans hdiv
  exact ⟨hY0, hX0, hY2'⟩

end SKSharp.Short.Proofs
