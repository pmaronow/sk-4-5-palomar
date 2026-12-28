module
public import SX.Lower.Statements.MeanOff
public import SX.Lower.Assembly.Costs

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKSharp.Low
noncomputable section
open Heat.Placement

private theorem mean_occupation {P : Parameters} {X : Sample P} {w i j : ℕ}
    {B : MeanPanel i j} {R : MeanRoute} (sq : X.Square) (win : MeanWindow X w)
    (hN : 2 ≤ X.D.N) (energy : MeanEnergy X.D hN X.ht.1)
    (step : ∀ z σ, meanLo z ≤ meanHi z →
      |B.motion X R z σ| ≤ meanTotal X hN i j R σ (meanHi z) - meanTotal X hN i j R σ (meanLo z))
    (σ : Times) : (∫ z, |B.motion X R z σ| ∂X.square) ≤ 2*X.L * meanCharge X i j R σ := by
  let _ : IsFiniteMeasure X.square := sq.finite
  let F := meanTotal X hN i j R σ
  have hmono : Monotone F := fun _ _ h => add_le_add (energy.mono _ h) (energy.mono _ h)
  have hlo (p : Level) : 0 ≤ F p :=
    add_nonneg (energy.range _ p).1 (energy.range _ p).1
  have hhi (p : Level) : F p ≤ meanCharge X i j R σ :=
    add_le_add (energy.range _ p).2 (energy.range _ p).2
  have hint : Integrable (fun z => F (meanHi z) - F (meanLo z)) X.square := by
    refine Integrable.of_bound
      (((hmono.measurable.comp win.high).sub (hmono.measurable.comp win.low)).aestronglyMeasurable)
      (meanCharge X i j R σ) (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmono (win.sorted z)))]
    exact (sub_le_self _ (hlo _)).trans (hhi _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hint
    (.of_forall fun z => step z σ (win.sorted z))).trans ?_
  exact occupied_monotone_increment X.square meanLo meanHi meanLo meanHi win.low win.high
    (.of_forall fun z => ⟨le_rfl, win.sorted z, le_rfl⟩) win.cross F hmono hlo hhi

theorem meanOff_of_parts (h : Inputs) (sq : SquareStatement)
    (window : MeanWindowStatement) (panels : MeanPanelStatement) (stamp : MeanStampStatement)
    (energy : MeanEnergyStatement) (physical : MeanPhysicalStatement)
    (coefficient : MeanCoefficientStatement) (slots : MeanSlotsStatement)
    (total : MeanSumStatement) : MeanOffStatement := by
  intro P
  obtain ⟨g,hg⟩ := h.geo P
  obtain ⟨w,hw⟩ := window h.shared.norm P g
  obtain ⟨k,hk⟩ := panels
  obtain ⟨c,hc⟩ := coefficient h.shared.norm P w
  obtain ⟨a,ha⟩ := slots h.shared.norm P w c
  obtain ⟨C,hC⟩ := total h.shared.norm P g k a
  refine ⟨C,?_⟩
  filter_upwards [hg,h.charts P,hw] with z hG hY hW
  filter_upwards [hG,hY,hW] with n g₀ y₀ w₀
  intro X hz hn
  have geo := g₀ X hz hn
  have charts := y₀ X hz hn
  have square := sq P X geo.tiling
  have win := w₀ X hz hn geo charts square
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  have pay := energy X.D hN X.ht.1
  apply hC X geo charts square
  intro i j hij
  obtain ⟨B,hlen⟩ := hk i j hij
  have hs := stamp h.shared.norm P g X geo charts square i j hij B
  refine ⟨B,hlen,hs,?_⟩
  intro R hR
  exact ha X square win i j hij B hs R hR (hc X win i j hij B hs R hR)
    (mean_occupation square win hN pay (physical P X hN pay i j hij B hs R hR))

end
end SKSharp.Low
