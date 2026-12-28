module
public import SX.Short.Statements.MovingKernel

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal
open Heat Heat.Placement Heat.Sites Scalar UpperFlank

private theorem cut_ofFn_last {X : Type} : ∀ (m : ℕ) (u : Fin (m + 1) → Level)
    (c d : Fin (m + 1) → X) (a : Level),
    SKSharp.Heat.Spine.cut a (comb (List.ofFn fun i => (u i, c i, d i))) = u (Fin.last m)
  | 0, u, c, d, a => by
      simp [comb, SKSharp.Heat.Spine.cut]
  | m + 1, u, c, d, a => by
      rw [List.ofFn_succ]
      simp only [comb, SKSharp.Heat.Spine.cut]
      rw [cut_ofFn_last m (fun i => u i.succ) (fun i => c i.succ) (fun i => d i.succ) (u 0)]
      simp [Fin.succ_last]

private theorem spine_cut_jointPast {m : ℕ} (u : Fin (m + 1) → Level) (a : Level) :
    SKSharp.Heat.Spine.cut a (comb (SKSharp.jointPast u)) = u (Fin.last m) := by
  unfold SKSharp.jointPast
  exact cut_ofFn_last m u _ _ a

private theorem spine_cut_eq {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) (hs : d.strict) :
    SKSharp.Heat.Spine.cut 0 d.spine = varianceMap x.D d.t := by
  obtain ⟨i, hi⟩ := d.last
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by have := i.isLt; omega⟩
  have hch := d.chart
  simp only [SKSharp.jointDomain, Set.mem_ofPred_eq] at hch
  have hrel : ∀ a ∈ List.ofFn d.v, a ≤ d.t := fun a ha =>
    (List.pairwise_append.1 hch.1).2.2 a ha d.t (List.mem_singleton_self _)
  have hmono : StrictMono d.v := List.pairwise_ofFn.1 hs
  have hlast : d.v (Fin.last m) ∈ List.ofFn d.v := by
    rw [List.mem_ofFn]
    exact ⟨Fin.last m, rfl⟩
  have h1 : d.v (Fin.last m) ≤ d.t := hrel _ hlast
  have h2 : d.t ≤ d.v (Fin.last m) := by
    rw [← hi]
    exact hmono.monotone (Fin.le_last i)
  have hlt : d.v (Fin.last m) = d.t := le_antisymm h1 h2
  unfold SKSharp.MovingProbe.spine
  rw [spine_cut_jointPast]
  simp only [hlt]

private theorem setIntegral_map_Ioi (μ : Measure Level) {φ : Level → Level}
    (hφ : Continuous φ) (hm : StrictMono φ) (t : Level) {g : Level → ℝ} (hg : Measurable g) :
    ∫ z in Ioi (φ t), g z ∂(μ.map φ) = ∫ y in Ioi t, g (φ y) ∂μ := by
  have hpre : φ ⁻¹' Ioi (φ t) = Ioi t := by
    ext y
    simp [hm.lt_iff_lt]
  rw [Measure.restrict_map hφ.measurable measurableSet_Ioi, hpre]
  exact integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable

private theorem kernel_transfer (D : SKUpper.Trial) (hc : SKSharp.WeakClock D) (t q : Level)
    (P W : Level → ℝ) (hβ : siteScalarBeta D ≠ 0) (hW : Continuous W)
    (hae : ∀ᵐ y ∂(freeMeasure D), y ∈ Ioi t → P y = W (varianceMap D y)) :
    (∫ y in Ioi t, movingKernelSlope (siteScalarBeta D) (imageProfile D)
        ((varianceMap D q : Level) : ℝ) ((varianceMap D y : Level) : ℝ) * P y ∂freeMeasure D) =
      movingKernelRowSlope (siteScalarBeta D) (imageProfile D) (varianceMap D t)
        (parisiFreeMeasure (imageProfile D) D.s) W (varianceMap D q : ℝ) := by
  have hgm : Measurable (fun z : Level =>
      movingKernelSlope (siteScalarBeta D) (imageProfile D) ((varianceMap D q : Level) : ℝ)
        (z : ℝ) * W z) :=
    ((measurable_movingKernelSlope_old _ hβ (imageProfile D)
      ((varianceMap D q : Level) : ℝ)).comp measurable_subtype_coe).mul hW.measurable
  have hmap : (freeMeasure D).map (varianceMap D) = parisiFreeMeasure (imageProfile D) D.s :=
    SKSharp.WeakClock.free hc
  calc (∫ y in Ioi t, movingKernelSlope (siteScalarBeta D) (imageProfile D)
          ((varianceMap D q : Level) : ℝ) ((varianceMap D y : Level) : ℝ) * P y ∂freeMeasure D)
      = ∫ y in Ioi t, (fun z : Level =>
          movingKernelSlope (siteScalarBeta D) (imageProfile D) ((varianceMap D q : Level) : ℝ)
            (z : ℝ) * W z) (varianceMap D y) ∂freeMeasure D := by
        apply setIntegral_congr_ae measurableSet_Ioi
        filter_upwards [hae] with y hy hyI
        rw [hy hyI]
    _ = ∫ z in Ioi (varianceMap D t), (fun z : Level =>
          movingKernelSlope (siteScalarBeta D) (imageProfile D) ((varianceMap D q : Level) : ℝ)
            (z : ℝ) * W z) z ∂((freeMeasure D).map (varianceMap D)) :=
        (setIntegral_map_Ioi _ hc.continuous hc.monotone t hgm).symm
    _ = ∫ z in Ioi (varianceMap D t), (fun z : Level =>
          movingKernelSlope (siteScalarBeta D) (imageProfile D) ((varianceMap D q : Level) : ℝ)
            (z : ℝ) * W z) z ∂(parisiFreeMeasure (imageProfile D) D.s) := by
        rw [hmap]
    _ = movingKernelRowSlope (siteScalarBeta D) (imageProfile D) (varianceMap D t)
          (parisiFreeMeasure (imageProfile D) D.s) W (varianceMap D q : ℝ) := by
        unfold movingKernelRowSlope
        congr 1
        funext z
        exact mul_comm _ _

private theorem split_step {s : ShortScope} {n : ℕ} {x : ShortCase s n} {f : ShortFrame x}
    {h : ℕ} (d : MovingProbe f h) (j k : ℕ) (hcol : movingColumn d j)
    (hsc : movingScalar d j) : movingSplit d k := by
  obtain ⟨-, -, -, -, -, hdesc⟩ := hcol
  unfold movingSplit
  intro hstrict q hq
  have hc : SKSharp.WeakClock x.D := f.hc
  have hβ : siteScalarBeta x.D ≠ 0 := (Real.sqrt_pos.mpr hc.2.2.1).ne'
  have hsq : siteScalarBeta x.D ^ 2 = scalarSpeed x.D := Real.sq_sqrt hc.2.2.1.le
  have hbl : blend x.D = incidentVariance x.D / scalarSpeed x.D := rfl
  have hcut : SKSharp.Heat.Spine.cut 0 d.spine = varianceMap x.D d.t :=
    spine_cut_eq d hstrict
  have hsc' := hsc hstrict q hq
  have hone : (1 : Level) ∉ freeSupport x.D := hc.1.2
  have hae : ∀ᵐ y ∂(freeMeasure x.D), y ∈ Ioi d.t → d.pair y = d.desc (varianceMap x.D y) := by
    filter_upwards [Measure.support_mem_ae (μ := freeMeasure x.D)] with y hy hyI
    have hy1 : y ≠ 1 := fun h1 => hone (by rw [← h1]; exact hy)
    have hyle : y ≤ 1 := Subtype.coe_le_coe.mp y.2.2
    exact (hdesc hstrict y hyI hy (lt_of_le_of_ne hyle hy1)).symm
  have hK : d.kernel q = movingKernelRowSlope (siteScalarBeta x.D) (imageProfile x.D)
      (varianceMap x.D d.t) (parisiFreeMeasure (imageProfile x.D) x.D.s) d.desc
      (varianceMap x.D q : ℝ) :=
    kernel_transfer x.D hc d.t q d.pair d.desc hβ
      (continuous_descendantPairWeight x.D f.hc f.ht.1 d.G 0 d.spine) hae
  have hT : d.twig q = commonTwigCorrectionSlope (siteScalarBeta x.D) (imageProfile x.D)
      (varianceMap x.D d.t) (parisiFreeMeasure (imageProfile x.D) x.D.s) d.desc
      (varianceMap x.D q : ℝ) := rfl
  have hE : d.exterior q = scalarOffExteriorSlope x.D f.hc f.ht.1 d.G (none, false)
      (none, true) 0 (imageProfile x.D) d.spine (varianceMap x.D q : ℝ) := rfl
  unfold scalarLinearKernelSlope at hsc'
  dsimp only at hsc'
  rw [hcut] at hsc'
  rw [hsc', hK, hT, hE, hsq, hbl]
  unfold MovingProbe.desc
  ring

public theorem MovingSplit : SKSharp.MovingSplitStatement := by
  unfold SKSharp.MovingSplitStatement SKSharp.MovingAfter
  intro s j
  refine Filter.Eventually.of_forall fun k => Filter.Eventually.of_forall fun n => ?_
  intro x f h d hF
  obtain ⟨hcol, hsc⟩ := hF
  exact split_step d j k hcol hsc

end SKSharp.Short.Proofs
