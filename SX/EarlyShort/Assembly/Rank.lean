module
public import SX.EarlyShort.Statements.Rank

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

theorem esPreparedOfParts (band : ESBandStatement) (sub : ESSubmeasureStatement)
    (origin : ESOriginStatement) (schedule : ESScheduleStatement) : ESPreparedStatement := by
  intro β _ K B top C Cw Q Cv hTop hC _ hQ hCv
  unfold ShortBandFamily
  filter_upwards [schedule B top C Q Cv hTop hC hQ hCv] with n ready
  intro ρ hρ ht O hO _ μ hp D A H Δ _ hΔ hA hCap hPoly i hv hv₁ hNear U G hCoarse
  have hN : D.N = n := hO.1
  have hTime : D.ρ = ρ := hO.2.2.1
  have hStart : hardStart D.N ≤ D.ρ := by rwa [hN,hTime]
  have b := band n β ρ ready.1 hρ ht O hO μ hp hCap top i K.far U hv
  have hPoly' : A ≤ (ell D.N)^B := by rw [hN]; exact hPoly
  have atD := hN.symm ▸ ready
  obtain ⟨bound,scales⟩ := atD.2 A (bandValue D.s i) hA hCap hPoly' hv hv₁
  have hΔ' : Δ ≤ bandValue D.s i := hΔ.trans (by rw [← hN]; exact bound)
  have data := sub O D top i K.far U b
  have hr := radius_pos D.positiveSize
  have hOne : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 16).trans hA
  refine ⟨⟨b,hStart,hA,hv₁,hNear,hCoarse,data,?_,scales,?_⟩,hΔ'⟩
  · intro ζ hζ j
    exact origin D top (radius D.N) A i K.far U ζ b.clock hr hA hv₁ hCoarse
      (data ζ hζ) (shortResponseDepth D.N) j
  · intro r A' d v C' Δ' F hSmall j hj ζ hζ
    have h := data ζ hζ
    let _ : IsFiniteMeasure ζ := h.finite
    exact scheduled_rank_discard F hr hOne (Geometry.bandValue_pos D i)
      hSmall h.closed (scales j hj).1

theorem ESPrepared.geometry {O D : Trial} {top : ℝ} {i : ℕ} {far Cv : ℝ}
    {U : Finset (ℝ × ℝ)} (h : ESPrepared O D top i far Cv U) :
    ShortBandGeometry O D top i far Cv U := by
  refine ⟨h.large,h.band.clock,h.band.transport,h.band.trim,h.band.density,
    h.band.interior,h.band.retained,?_⟩
  intro j hj
  obtain ⟨endBound,span⟩ := h.schedule j hj
  exact ⟨endBound,fun m hm => ⟨span m hm,fun ζ hζ => (h.origin ζ hζ j).stage m hm⟩⟩

theorem esGeometryOfPrepared (prepared : ESPreparedStatement) : ShortGeometryStatement := by
  intro β hβ K B top C Cw Q Cv hTop hC hCw hQ hCv
  have h := prepared hβ K B top C Cw Q Cv hTop hC hCw hQ hCv
  unfold ShortBandFamily at h ⊢
  filter_upwards [h] with n hn
  intro ρ hρ ht O hO ho μ hp D A H Δ F hΔ hA hCap hPoly i hv hv₁ hNear U G hCoarse
  exact (hn ρ hρ ht O hO ho μ hp F hΔ hA hCap hPoly i hv hv₁ hNear U hCoarse).1.geometry

end
end SKSharp
