module
public import SX.Short.Statements.Mask

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

theorem shortMaskConversion
    (geometry : ShortMaskGeometryStatement) (rank : ShortMaskRankStatement)
    (tail : ShortMaskTailStatement) (cap : ShortMaskCapStatement)
    (partition : ShortMaskPartitionStatement) (height : ShortMaskHeightStatement)
    (cut : ShortMaskCutStatement) (clip : ShortMaskClipStatement)
    (scales : ShortMaskScalesStatement) (budget : ShortMaskBudgetStatement)
    (series : ShortMaskSeriesStatement) (disjoint : ShortMaskDisjointStatement)
    (parity : ShortMaskParityStatement) (omission : ShortMaskOmissionStatement)
    (pack : ShortMaskPackageStatement) : ShortMaskConversionStatement := by
  intro s C k hC hk
  obtain ⟨V,hV,near⟩ := geometry s
  obtain ⟨B,hB,pay⟩ := budget s V hV
  obtain ⟨J,hJ,hs⟩ := series B C k hB hC hk
  obtain ⟨T,hT,hr,ht⟩ := ((eventually_ge_atTop (0:ℝ)).and ((rank s).and (tail s))).exists
  refine ⟨C+(14*T+3*J),hC.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  filter_upwards [near,hr,ht,cap s,pay] with n hv hR hTail hCap hPay
  intro x P hP
  have part := partition x (hCap x)
  have piece : ∀ m ∈ x.shells, x.Paid B C k m := by
    intro m hm
    have e := cut x P C k hC hk hP m (part.caps m hm)
    exact hPay x P C k hC hk m hm e
      (clip x P V C k hV (hv x) hP.primitive m hm (height x V hV (hv x) m hm) e)
      (scales x P V C k hV hC hk m hm e)
  have rem := disjoint x T J B C k hT part (hR x) (hTail x) piece (hs x)
  exact ⟨_,pack x T J P C k hT hJ hC hk hP part
    (parity x T J hT part rem) (omission x T hT part (hR x))⟩

theorem shortMaskReceiver : ShortMaskReceiverStatement := by
  intro rows convert prices geometry β hβ K B top C Cw Q Cv ht hc hw hq hv
  let s : ShortScope := ⟨β,K,B,top,C,Cw,Q,Cv,hβ,ht,hc,hw,hq,hv⟩
  obtain ⟨L,F,k,G,C₀,a,p,hL,hF,hk,hG,hC₀,readout⟩ := prices s
  obtain ⟨J,hJ,summed⟩ := convert s (2*F) k (by linarith only [hF]) hk
  have geo := geometry hβ K B top C Cw Q Cv ht hc hw hq hv
  have hCr : 0 ≤ shortOrderedConstant G C₀ a := by
    unfold shortOrderedConstant shortSeedConstant
    positivity
  refine ⟨L,J,k,shortOrderedConstant G C₀ a,p,(by norm_num : (1:ℝ) ≤ 16).trans hL,hJ,hk,hCr,?_⟩
  unfold ShortBandFamily at geo
  unfold EarlyShortSummableRowsOn
  filter_upwards [readout,summed,geo,eventually_ge_atTop 2] with n hprice hsum hgeo hn
  intro ρ hρ ht' O hO ho μ hp D A H Δ F' hΔ hA hCap hPoly i hHigh hBand hNear U K₀ hCoarse
  have h := hgeo ρ hρ ht' O hO ho μ hp F' hΔ (hL.trans hA) hCap hPoly i hHigh hBand hNear U hCoarse
  let x : ShortCase s n :=
    ⟨ρ,hρ,ht',O,hO,ho,μ,hp,i,U,hn,F',hΔ,by rw [← hO.1]; exact hCap,
      hPoly,hHigh,hBand,hNear,hCoarse,h⟩
  have pr := hprice x hA
  obtain ⟨P,hs⟩ := rows x F k G C₀ a p hF hC₀ pr
  refine ⟨⟨P,hsum x P hs⟩,?_⟩
  exact fun j hj ha hh => (pr.covariance _ ⟨⟨j,hj,rfl⟩,ha,hh⟩).response x.one hp.1 hG hC₀

theorem shortEarlyForConstants (long : EarlyLongStatement) (short : ShortSummableStatement)
    {β : ℝ} (hβ : 1 < β) (K : Constants β) : EarlyHighNearVariance β K.far :=
  early_high_near_of_response_rows hβ K (long β hβ K) (short hβ K)

end
end SKSharp
