module
public import KTransition

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup FourPapersCommon ProbabilityTheory
open scoped NNReal

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem scalarRestartFlow_shift (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b : Paper.Overlap) (hab : a ≤ b) (x : ℝ) (ω : Paper.BrownianSample)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1-(b:ℝ))) :
    scalarRestartFlow β μ a a.property.1 x (canonicalBrownianPath ω) ((b:ℝ)-a+s) =
      scalarRestartFlow β μ b b.property.1
        (scalarRestartFlow β μ a a.property.1 x (canonicalBrownianPath ω) ((b:ℝ)-a))
        (canonicalFutureBrownianPath ((b:ℝ)-a).toNNReal ω) s := by
  let q := (b:ℝ)-a
  have hq : q ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (show (a:ℝ) ≤ b from hab),by linarith only [a.property.1,b.property.2]⟩
  have hb : 0 ≤ 1-(b:ℝ) := sub_nonneg.mpr b.property.2
  let U := scalarRestartFlow β μ a a.property.1 x (canonicalBrownianPath ω)
  let W := canonicalFutureBrownianPath q.toNNReal ω
  let V := scalarRestartFlow β μ b b.property.1 (U q) W
  let N := parisiNoiseExtension zero_le_one W
  have hU := continuous_scalarRestartFlow β μ a a.property.1 x (canonicalBrownianPath ω)
  have hV := continuous_scalarRestartFlow β μ b b.property.1 (U q) W
  have hN := continuous_parisiNoiseExtension zero_le_one W
  let f (t : ℝ) := β^2*parisiCDF (parisiRestartMeasure μ a a.property.1) t * parisiGradient β μ (a+t,U t)
  have hfi (u v : ℝ) : IntervalIntegrable f volume u v :=
    ((parisiCDF_intervalIntegrable _ _ _).const_mul (β^2)).mul_continuousOn
      ((continuous_parisiGradient β μ).comp ((continuous_const.add continuous_id).prodMk hU)).continuousOn
  have hshift (t : ℝ) (ht : t ∈ Icc (0:ℝ) (1-(b:ℝ))) :
      U (q+t) = U q+β*N t + ∫ r in (0:ℝ)..t,
        β^2*parisiCDF (parisiRestartMeasure μ b b.property.1) r *
          parisiRestartGradient β μ b r (U (q+r)) := by
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,by linarith only [ht.2,b.property.1]⟩
    have hqt : q+t ∈ Icc (0:ℝ) 1 :=
      ⟨add_nonneg hq.1 ht.1,by dsimp only [q]; linarith only [ht.2,a.property.1]⟩
    have hnoise : N t = canonicalBrownian (q+t).toNNReal ω-canonicalBrownian q.toNNReal ω := by
      dsimp only [N,W,parisiNoiseExtension]
      rw [projIcc_of_mem zero_le_one ht']
      change canonicalBrownian (q.toNNReal+t.toNNReal) ω-canonicalBrownian q.toNNReal ω = _
      rw [Real.toNNReal_add hq.1 ht.1]
    have hW (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
        parisiNoiseExtension zero_le_one (canonicalBrownianPath ω) r = canonicalBrownian r.toNNReal ω := by
      rw [parisiNoiseExtension,projIcc_of_mem zero_le_one hr]
      rfl
    have h₁ := scalarRestartFlow_equation β μ a a.property.1 x (canonicalBrownianPath ω) (q+t) hqt
    have h₂ := scalarRestartFlow_equation β μ a a.property.1 x (canonicalBrownianPath ω) q hq
    rw [hW _ hqt] at h₁
    rw [hW _ hq] at h₂
    change U (q+t) = x+β*canonicalBrownian (q+t).toNNReal ω + ∫ r in (0:ℝ)..(q+t), f r at h₁
    change U q = x+β*canonicalBrownian q.toNNReal ω + ∫ r in (0:ℝ)..q, f r at h₂
    have hs' : (∫ r in (0:ℝ)..t, β^2*parisiCDF (parisiRestartMeasure μ b b.property.1) r *
        parisiRestartGradient β μ b r (U (q+r))) = ∫ r in q..(q+t), f r := by
      rw [←show (∫ r in (0:ℝ)..t, f (q+r)) = ∫ r in q..(q+t), f r by
        simpa only [add_zero] using intervalIntegral.integral_comp_add_left (a := (0:ℝ)) (b := t) f q]
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le ht.1] at hr
      dsimp only [f,parisiRestartGradient]
      rw [parisiCDF_restart μ b b.property.1 r hr.1,
        parisiCDF_restart μ a a.property.1 (q+r) (add_nonneg hq.1 hr.1),
        show (a:ℝ)+(q+r)=(b:ℝ)+r by unfold q; ring]
    rw [hs',hnoise]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hfi 0 q) (hfi q (q+t))
    linarith only [h₁,h₂,hadj]
  have h₁ := parisiStateReal_unique β (U q) (parisiRestartMeasure μ b b.property.1)
    (parisiRestartGradient β μ b) (continuous_parisiRestartGradient β μ b)
    (norm_parisiRestartGradient_le_one β μ b) (lipschitzWith_parisiRestartGradient β μ b)
    (1-(b:ℝ)) hb N hN (fun t => U (q+t)) (hU.comp (continuous_const.add continuous_id)) hshift
  have h₂ := parisiStateReal_unique β (U q) (parisiRestartMeasure μ b b.property.1)
    (parisiRestartGradient β μ b) (continuous_parisiRestartGradient β μ b)
    (norm_parisiRestartGradient_le_one β μ b) (lipschitzWith_parisiRestartGradient β μ b)
    (1-(b:ℝ)) hb N hN V hV (by
      intro t ht
      exact scalarRestartFlow_equation β μ b b.property.1 (U q) W t
        ⟨ht.1,by linarith only [ht.2,b.property.1]⟩)
  exact (h₁ hs).trans (h₂ hs).symm

theorem canonicalRestart_split (β : ℝ) (μ : Paper.ParisiMeasure)
    (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) (ω : Paper.BrownianSample) :
    canonicalParisiRestartState β x μ a a.property.1 ((c:ℝ)-a).toNNReal ω =
      parisiPhysicalRestartEndpoint β μ b c hbc
        (canonicalParisiRestartState β x μ a a.property.1 ((b:ℝ)-a).toNNReal ω,
          canonicalFutureBrownianPath ((b:ℝ)-a).toNNReal ω) := by
  rw [←scalarRestartEndpoint_canonical β μ a b hab x ω,
    ←scalarRestartEndpoint_canonical β μ a c (hab.trans hbc) x ω,
    scalarPhysicalRestartEndpoint_eq_flow,scalarPhysicalRestartEndpoint_eq_flow,
    scalarPhysicalRestartEndpoint_eq_flow]
  rw [show (c:ℝ)-a=(b:ℝ)-a+((c:ℝ)-b) by ring]
  exact scalarRestartFlow_shift β μ a b hab x ω
    ⟨sub_nonneg.mpr (show (b:ℝ) ≤ c from hbc),sub_le_sub_right c.property.2 _⟩

theorem scalarTransition_semigroup (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a b c : Paper.Overlap) (hab : a ≤ b) (hbc : b ≤ c)
    (F : ℝ → ℝ) (hF : Measurable F) (C : ℝ) (hbF : ∀ x, ‖F x‖ ≤ C) (x : ℝ) :
    scalarTransitionExpectation β μ a c (hab.trans hbc) F x =
      scalarTransitionExpectation β μ a b hab (scalarTransitionExpectation β μ b c hbc F) x := by
  let q := ((b:ℝ)-a).toNNReal
  let Y := canonicalParisiRestartState β x μ a a.property.1 q
  let H (z : ℝ × C(Paper.Overlap,ℝ)) := F (parisiPhysicalRestartEndpoint β μ b c hbc z)
  have hY : Measurable[canonicalBrownianFiltration q] Y :=
    (stronglyAdapted_canonicalParisiRestartState β x μ a a.property.1 q).measurable
  have hYm : Measurable Y := hY.mono (canonicalBrownianFiltration.le _) le_rfl
  have hH : Measurable H := hF.comp (measurable_parisiPhysicalRestartEndpoint β hβ μ b c hbc)
  have hHi : Integrable H ((canonicalBrownianMeasure.map Y).prod canonicalWienerMeasure) := by
    have : IsFiniteMeasure (canonicalBrownianMeasure.map Y) := Measure.isFiniteMeasure_map _ _
    exact (integrable_const C).mono' hH.aestronglyMeasurable (.of_forall fun z => hbF _)
  have hpair : Measurable (fun ω => (Y ω,canonicalFutureBrownianPath q ω)) :=
    hYm.prodMk (measurable_canonicalFutureBrownianPath q)
  rw [scalarTransition_eq_canonical β hβ μ a c (hab.trans hbc) F hF x,
    scalarTransition_eq_canonical β hβ μ a b hab _ (measurable_scalarTransitionExpectation β hβ μ b c hbc F hF) x]
  simp_rw [canonicalRestart_split β μ a b c hab hbc x]
  have h := integral_map (μ := canonicalBrownianMeasure) hpair.aemeasurable hH.aestronglyMeasurable
  rw [canonicalFutureBrownianPath_joint_law q Y hY] at h
  change (∫ ω, H (Y ω,canonicalFutureBrownianPath q ω) ∂canonicalBrownianMeasure) = _
  rw [←h,integral_prod _ hHi]
  exact integral_map hYm.aemeasurable
    (measurable_scalarTransitionExpectation β hβ μ b c hbc F hF).aestronglyMeasurable

end
end SKSharp.Scalar
