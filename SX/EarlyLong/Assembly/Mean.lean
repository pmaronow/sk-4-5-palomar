module
public import SX.EarlyLong.Statements.Mean
public import SX.EarlyLong.Assembly.Mixed

@[expose] public section
open Filter MeasureTheory Set SKUpper
namespace SKSharp.EL
noncomputable section
open UpperFlank

theorem additive_of_prices : AdditiveStatement := by
  intro s η a b d ha hb hd
  have h := (ha.add hb).add hd
  have he : s.error = fun q => -(s.term 4 q + s.thermal q + (s.term 6 q + s.rest q)) := by
    funext q
    rw [Site.error,add_assoc]
  rw [he]
  exact ⟨h.1.neg,by simp only [abs_neg]; exact h.2⟩

theorem mean_of_parts (norm : NormalizeStatement) (expand : ExpandStatement)
    (primitive : PrimitiveStatement) (seed : SeedStatement) (mixed : MixedStatement)
    (cubic : CubicStatement) (budget : MeanBudgetStatement) : MeanStatement := by
  intro β hβ R far c e hR hf hc
  obtain ⟨u,hu,hprim⟩ := primitive β hβ
  obtain ⟨a,ha,hmix⟩ := mixed c e hc β hβ R far hR hf
  obtain ⟨b,hb,htherm⟩ := seed.2.2 β hβ R far hR hf
  obtain ⟨d,hd,hcube⟩ := cubic β hβ R far hR hf
  obtain ⟨C,k,hC,hk,hprices⟩ := budget β R far u a b d hβ hR hu ha hb hd
  refine ⟨C,k,hC,hk,?_⟩
  filter_upwards [hmix,htherm,hcube] with n hm ht hj
  intro x hn fresh
  obtain ⟨P,hP,hU,hV,hprice,hp⟩ := hprim x.s x.temp
  obtain ⟨hPr,hE⟩ := hprices x
  refine ⟨P,x.dom,hP,hU,hV,hprice.trans hPr,?_⟩
  have hfree := x.dom.trans Measure.restrict_le_self
  have hi : x.η ≤ (freeMeasure x.s.D).restrict physicalInterior :=
    x.dom.trans (Measure.restrict_mono (fun _ h => h.2) le_rfl)
  have hmeas : MeasurableSet physicalInterior :=
    measurableSet_Ioo.preimage (measurable_subtype_coe (p := fun t : ℝ => t ∈ Icc (0:ℝ) 1))
  have hsign : ∀ᵐ q ∂x.η, earlyCorrectedMean x.s.D P q = x.s.error q - x.s.predictor q := by
    filter_upwards [ae_mono hi (ae_restrict_mem hmeas),ae_mono hfree Measure.support_mem_ae]
      with q hq hs
    exact seed.1 norm expand x.s q ⟨hq,hs⟩ P (hp q ⟨hq,hs⟩)
  obtain ⟨thermal,pred⟩ := ht x hn
  have paid := additive_of_prices x.s x.η _ _ _ (hm x hn fresh) thermal (hj x hn)
  intro j E l hjE hl _ hcurv
  obtain ⟨hz,hI,hbound⟩ := seed.2.1 x.s x.η P C k hfree hC hk hsign pred paid.1
    (paid.2.trans hE) j E l hjE hl hcurv
  refine ⟨x.η.restrict E,le_rfl,?_,hI,hbound⟩
  rw [hz]
  have hL := upperLogSize_ge_one x.s.D.N
  have hr := x.s.time.1
  have hB : 0 ≤ pressureBudget x.s.D.N := by unfold pressureBudget; positivity
  have hA : 0 < x.s.D.ρ/hardStart x.s.D.N :=
    div_pos hr (sq_pos_of_pos (radius_pos x.s.D.positiveSize))
  change 0 ≤ C * logSize x.s.D.N ^ k * _
  positivity

end
end SKSharp.EL
