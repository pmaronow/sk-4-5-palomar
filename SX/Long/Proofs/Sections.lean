module
public import SX.Long.Statements.Projection
public import ShortThermalEarlyRead
public import SKUpper.W.K_II_11_1_bdf8531ddb41.Main

namespace SKSharp.Long.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper

noncomputable section

private theorem sel_meas {w : SKSharp.Long.When} (hw : SKSharp.Long.Allowed w) :
    Measurable (SKSharp.Long.atList w) := by
  rcases hw with rfl | rfl | rfl | ⟨s, rfl⟩
  · exact measurable_const
  · exact measurable_fst
  · exact measurable_snd
  · exact measurable_const

private theorem le_one_level (a : SKUpper.Level) : a ≤ 1 := by
  show (a : ℝ) ≤ ((1 : SKUpper.Level) : ℝ)
  exact a.2.2

private theorem path_law_prob (D : Trial) : IsProbabilityMeasure (SKSharp.Path.law D) := by
  have : IsProbabilityMeasure (physicalLaw D) :=
    QuantitativePaper.vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)
  unfold SKSharp.Path.law
  infer_instance

private theorem none_section {D : Trial} {L : ℝ} {f : SKSharp.LongTest}
    [IsProbabilityMeasure (SKSharp.Path.law D)]
    (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (hT : SKSharp.Long.Test L f)
    (hb : ∀ z, ∀ᵐ ω ∂SKSharp.Path.law D, |SKSharp.longCenteredTest D f z ω| ≤ 4 * L)
    (z : SKSharp.LongList) :
    SKSharp.longCenteredTest D f z =ᵐ[SKSharp.Path.law D]
      (SKSharp.Path.law D)[SKSharp.longCenteredTest D f z | SKSharp.Path.past D 1] := by
  have h1 : StronglyMeasurable[SKSharp.Path.past D 1]
      (fun ω : SKSharp.Path.Point D => centeredSelf D z.1 ω) :=
    (SKSharp.Thermal.centeredSelf_adapted hN ht z.1).mono
      (SKSharp.Path.pastMono D (le_one_level z.1))
  have h2 : StronglyMeasurable[SKSharp.Path.past D 1]
      (fun ω : SKSharp.Path.Point D => centeredSelf D z.2 ω) :=
    (SKSharp.Thermal.centeredSelf_adapted hN ht z.2).mono
      (SKSharp.Path.pastMono D (le_one_level z.2))
  have hg : Measurable (fun p : ℝ × ℝ => f z p.1 p.2) :=
    hT.meas.comp ((measurable_const : Measurable fun _ : ℝ × ℝ => z).prodMk measurable_id)
  have hF : StronglyMeasurable[SKSharp.Path.past D 1] (SKSharp.longCenteredTest D f z) := by
    have hm : Measurable[SKSharp.Path.past D 1]
        (fun ω : SKSharp.Path.Point D => f z (centeredSelf D z.2 ω) (centeredSelf D z.1 ω)) :=
      hg.comp (h2.measurable.prodMk h1.measurable)
    exact (hm.sub measurable_const).stronglyMeasurable
  have hI : Integrable (SKSharp.longCenteredTest D f z) (SKSharp.Path.law D) :=
    Integrable.of_bound
      (hF.measurable.mono (SKSharp.Path.pastLe hN ht 1) le_rfl).aestronglyMeasurable (4 * L)
      (by
        filter_upwards [hb z] with ω hω
        simpa [Real.norm_eq_abs] using hω)
  have hc := condExp_of_stronglyMeasurable (SKSharp.Path.pastLe hN ht 1) hF hI
  rw [hc]

private theorem long_bound {D : Trial} {χ : Measure SKSharp.LongList} {L : ℝ}
    {f : SKSharp.LongTest} {w : SKSharp.Long.When} {P : SKSharp.LongList → SKSharp.Path.Point D → ℝ}
    [IsProbabilityMeasure (SKSharp.Path.law D)]
    (hb : ∀ z, ∀ᵐ ω ∂SKSharp.Path.law D, |SKSharp.longCenteredTest D f z ω| ≤ 4 * L)
    (hP : SKSharp.LongVersion D χ f w P) :
    ∀ᵐ z ∂χ, ∀ᵐ ω ∂SKSharp.Path.law D, |P z ω| ≤ 4 * L := by
  obtain ⟨-, -, hae⟩ := hP
  filter_upwards [hae] with z hz
  cases w with
  | none =>
    filter_upwards [hz, hb z] with ω h1 h2
    rw [h1]
    exact h2
  | some t =>
    have hc : ∀ᵐ ω ∂SKSharp.Path.law D,
        |(SKSharp.Path.law D)[SKSharp.longCenteredTest D f z | SKSharp.Path.past D (t z)] ω|
          ≤ 4 * L :=
      ae_bdd_abs_condExp_of_ae_bdd_abs (hb z)
    filter_upwards [hz, hc] with ω h1 h2
    rw [h1]
    exact h2

public theorem Sections : SKSharp.Long.SectionsStatement := by
  intro hTBS D i t hB χ hL L f hT F hU w hw
  obtain ⟨hb, -, hb3⟩ := hTBS D i t hB χ hL L f hT
  obtain ⟨hbm, hbi, -⟩ := hb
  obtain ⟨hN, -, ht, -⟩ := hB.moment
  have := hL.finite
  have := path_law_prob D
  obtain ⟨hUF, hFq⟩ := hU
  have hmeas := sel_meas hw
  have hex : ∃ P, SKSharp.LongVersion D χ f w P := by
    cases w with
    | none =>
      refine ⟨SKSharp.longCenteredTest D f, ?_⟩
      unfold SKSharp.LongVersion
      exact ⟨hbm, hbi, ae_of_all _ fun z => EventuallyEq.rfl⟩
    | some g =>
      have hg : Measurable g := hmeas
      obtain ⟨V, hV⟩ := departureProjectionJointTerminalVersion_of_deps SKSharp.LongList
        (SKSharp.Path.Point D) χ (SKSharp.Path.law D) F hUF (SKSharp.longCenteredTest D f)
        (4 * L) (by linarith [hT.pos]) hbm hb3
      obtain ⟨hVm, hVb, hVae⟩ := hV
      have hmeasP : Measurable (Function.uncurry fun (z : SKSharp.LongList)
          (ω : SKSharp.Path.Point D) => V z (g z) ω) :=
        hVm.comp (measurable_fst.prodMk ((hg.comp measurable_fst).prodMk measurable_snd))
      refine ⟨fun z ω => V z (g z) ω, ?_⟩
      unfold SKSharp.LongVersion
      refine ⟨hmeasP, ?_, ?_⟩
      · exact Integrable.of_bound hmeasP.aestronglyMeasurable (4 * L)
          (ae_of_all _ fun p => by
            rw [Real.norm_eq_abs]
            exact hVb p.1 (g p.1) p.2)
      · filter_upwards [hVae] with z hz
        have h := hz.1 (g z)
        rw [hFq (g z)] at h
        exact h
  refine ⟨hex, ?_⟩
  intro P hP
  have hlb := long_bound hb3 hP
  have hPv := hP
  obtain ⟨hPm, hPi, hPae⟩ := hPv
  have hbnd : SKSharp.Long.Bounded D χ L P := by
    unfold SKSharp.Long.Bounded
    exact ⟨hPm, hPi, hlb⟩
  unfold SKSharp.Long.SectionData
  refine ⟨hbnd, sel_meas hw, ?_⟩
  cases w with
  | none =>
    filter_upwards [hPae] with z hz
    exact hz.trans (none_section hN ht hT hb3 z)
  | some g =>
    filter_upwards [hPae] with z hz
    exact hz

end

end SKSharp.Long.Proofs
