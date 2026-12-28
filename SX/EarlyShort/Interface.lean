module
public import SX.Short.Interface

@[expose] public section

open MeasureTheory Set Filter SKUpper

namespace SKSharp
noncomputable section

open UpperFlank

def ShortGeometryStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ShortBandFamily K B top C Cw Q Cv 16 (fun O D i U => ShortBandGeometry O D top i K.far Cv U)

def EarlyShortSelectedStatement : Prop :=
  ∀ {β : ℝ}, 1 < β → ∀ (K : Constants β) (B : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ (L₀ Cm km Cr : ℝ) (p : ℕ), 1 ≤ L₀ ∧ 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
      EarlyShortSelectedRowsOn K B p top C Cw Q Cv L₀ Cm km Cr

theorem ShortBandReadout.selected {O D : Trial} {top C : ℝ} {i : ℕ}
    {far Cv Cm km G₀ C₀ : ℝ} {k p : ℕ} {U : Finset (ℝ × ℝ)}
    (h : ShortBandReadout O D top C i far Cv Cm km G₀ C₀ k p U)
    (hA : 1 ≤ D.ρ/hardStart D.N) (hρ : 0 < D.ρ) (hG₀ : 0 ≤ G₀) (hC₀ : 0 ≤ C₀) :
    EarlyShortSelectedBandRows O D top C i far Cv Cm km (shortOrderedConstant G₀ C₀ k) p U := by
  constructor
  · obtain ⟨P,hP,hB,hV,hPrim,hMean⟩ := h.mean
    exact ⟨P,hP,hB,hV,hPrim,fun j E b hTest hE hM hb hCap hCurv =>
      (hMean j E b hTest hE hM hb hCap hCurv).rows hA hC₀⟩
  · exact fun j hj hGeom hHist => (h.covariance j hj hGeom hHist).response hA hρ hG₀ hC₀

theorem earlyShortSelectedOfPrices (prices : ShortResponseStatement) (geometry : ShortGeometryStatement) :
    EarlyShortSelectedStatement := by
  intro β hβ K B top C Cw Q Cv hTop hC hCw hQ hCv
  obtain ⟨L₀,Cm,km,G₀,C₀,k,p,hL,hCm,hkm,hG₀,hC₀,rows⟩ :=
    prices hβ K B top C Cw Q Cv hTop hC hCw hQ hCv
  have geo := geometry hβ K B top C Cw Q Cv hTop hC hCw hQ hCv
  have hL₁ : 1 ≤ L₀ := (by norm_num : (1:ℝ) ≤ 16).trans hL
  have hCr : 0 ≤ shortOrderedConstant G₀ C₀ k := by
    unfold shortOrderedConstant shortSeedConstant
    positivity
  refine ⟨L₀,Cm,km,shortOrderedConstant G₀ C₀ k,p,hL₁,hCm,hkm,hCr,?_⟩
  unfold ShortBandFamily at rows geo
  unfold EarlyShortSelectedRowsOn
  filter_upwards [rows,geo] with n getRows getGeo
  intro ρ hρ ht O hO ho μ hp D A H Δ F hΔ hA hCap hPoly i hv hv₁ hNear U K₀ hCoarse
  have hg := getGeo ρ hρ ht O hO ho μ hp F hΔ (hL.trans hA) hCap hPoly i hv hv₁ hNear U hCoarse
  have hr := getRows ρ hρ ht O hO ho μ hp F hΔ hA hCap hPoly i hv hv₁ hNear U hCoarse hg
  exact hr.selected (hL₁.trans hA) hp.1 hG₀ hC₀

theorem earlyShortSummableOfSelected (h : EarlyShortSelectedStatement) {β : ℝ}
    (hβ : 1 < β) (K : Constants β) :
    ∀ B : ℕ, ∀ (top C Cw Q Cv : ℝ), top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
      ∃ (L₀ Cm km Cr : ℝ) (p : ℕ), 1 ≤ L₀ ∧ 1 ≤ Cm ∧ 0 ≤ km ∧ 0 ≤ Cr ∧
        EarlyShortSummableRowsOn K B p top C Cw Q Cv L₀ Cm km Cr := by
  intro B top C Cw Q Cv hTop hC hCw hQ hCv
  obtain ⟨L₀,Cm,km,Cr,p,hL,hCm,hkm,hCr,rows⟩ := h hβ K B top C Cw Q Cv hTop hC hCw hQ hCv
  have h₂ : 1 ≤ 2*Cm := by linarith only [hCm]
  have hTotal : 2*Cm ≤ shortMeanResponseConstant top C (2*Cm) := by
    unfold shortMeanResponseConstant
    exact le_add_of_nonneg_right (by positivity)
  exact ⟨L₀,shortMeanResponseConstant top C (2*Cm),km,Cr,p,hL,h₂.trans hTotal,hkm,hCr,
    rows.to_summable K B p hβ hC hQ hTop hCv (zero_le_one.trans hCm)⟩

end
end SKSharp
