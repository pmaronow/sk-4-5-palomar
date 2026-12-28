module
public import SKUpper.MarkedAdapters.FiniteClockEntryScores
public import FourPapersCommon.FiniteStateCascadeGibbs
import all SKUpper.MarkedAdapters.FiniteClockEntryScores
import all SKUpper.MarkedAdapters.FiniteProfileSpinLawV3
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace SKUpper.Marked
open QuantitativePaper FourPapersCommon OverlapPaper SpinGlass.AT
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open private finiteProfile_prefixIntegral from SKUpper.MarkedAdapters.FiniteClockEntryScores
open private measurable_finiteProfileField rowGibbs_finiteProfileV3 from SKUpper.MarkedAdapters.FiniteProfileSpinLawV3

theorem finiteProfile_sharedPrefixLawV4 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (p k : ℕ) (hMass : ∀ j < p+k, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin m → ℝ) :
    (edgeEndpoint R g (q (p+k)) (q p) x).map finiteProfileField =
      sourceKernelLaw (fun j => finiteStateGaussianCascadeKernel
        (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun l => rowGaussianInput R (q (l+1)) (q l))
        (gtStateLogPartition (rowEnergy R g 0)) (p+j)) k (finiteProfileField x) := by
  let Q := fun j => finiteStateGaussianCascadeKernel
    (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun l => rowGaussianInput R (q (l+1)) (q l))
    (gtStateLogPartition (rowEnergy R g 0)) (p+j)
  have hQ (j) : IsMarkovKernel (Q j) := isMarkovKernel_finiteStateGaussianTerminalCascadeKernel
    _ _ (fun l => Paper.parisiCDF_nonneg _ _) _ _
  let _ := isMarkovKernel_sourceKernelLaw Q hQ k
  let a := q (p+k)
  let b := q p
  have hab : a ≤ b := hq (Nat.le_add_right p k)
  let _ : IsProbabilityMeasure (freshEdge R g a b x) :=
    (normalizedRowLawsV3.1 _ _ hr).2.2.2.2.1 _ _ _ _ hab
  let E := fun w => finiteProfileField (edgeField R a x w b)
  have hY : Measurable (fun w => edgeField R a x w b) :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  have hm : Measurable E := (measurable_finiteProfileField _).comp hY
  change ((freshEdge R g a b x).map (fun w => edgeField R a x w b)).map finiteProfileField =
    sourceKernelLaw Q k (finiteProfileField x)
  rw [Measure.map_map (measurable_finiteProfileField _) hY]
  change (freshEdge R g a b x).map E = _
  let _ : IsProbabilityMeasure ((freshEdge R g a b x).map E) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  ext s hs
  let f := s.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  have hb (y) : |f y| ≤ 1 := by by_cases h : y ∈ s <;> simp [f,h]
  have h := finiteProfile_prefixIntegral R hr g q h0 hq p k hMass x f hf (fun y => hb _)
  change (∫ w, f (E w) ∂freshEdge R g a b x) = sourceKernelExpectation Q k f (finiteProfileField x) at h
  rw [sourceKernelExpectation_eq_integral Q hQ f hf 1 hb, ← integral_map hm.aemeasurable hf.aestronglyMeasurable] at h
  simp only [f,integral_indicator hs,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ] at h
  exact ((ofReal_measureReal (measure_ne_top _ _)).symm.trans (congrArg ENNReal.ofReal h)).trans
    (ofReal_measureReal (measure_ne_top _ _))

theorem finiteProfile_terminalLawV4 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (p : ℕ) (hMass : ∀ j < p, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin m → ℝ) :
    rowTerminalFromV3 R (q p) (g,x) = finiteStateCascadeGibbsKernel (rowEnergy R g 0)
      (fun l => Paper.parisiCDF R.μ (q (l+1))) (fun l => rowGaussianInput R (q (l+1)) (q l))
      p (finiteProfileField x) := by
  have h := finiteProfile_sharedPrefixLawV4 R hr g q h0 hq 0 p (by simpa using hMass) x
  simp only [Nat.zero_add,h0] at h
  ext s hs
  rw [rowTerminalFromV3,finiteStateCascadeGibbsKernel,Kernel.comp_apply' _ _ _ hs,
    Kernel.comp_apply' _ _ _ hs, rowFieldEndpointV3_apply R hr _ _ (q p).property.2]
  unfold finiteStateCascadeFieldKernel
  rw [← h]
  have hstate : Measurable (fun y : Fin m → ℝ => (g,y)) := measurable_const.prodMk measurable_id
  rw [lintegral_map ((rowGibbsKernel R).measurable_coe hs) hstate,
    lintegral_map ((finiteStateGibbsKernel _).measurable_coe hs) (measurable_finiteProfileField _)]
  exact lintegral_congr fun y => congrArg (fun μ : Measure (QuantitativePaper.Configuration m) => μ s)
    ((rowGibbsKernel_apply R (g,y)).trans (rowGibbs_finiteProfileV3 R g y))

theorem finiteProfile_splitLawV4 {m : ℕ} (R : CascadeRow m) (hr : AdmissibleRow R)
    (g : Couplings m) (q : ℕ → Level) (h0 : q 0 = 1) (hq : Antitone q)
    (p k : ℕ) (hMass : ∀ j < p+k, (R.μ : Measure Level) (Ioo (q (j+1)) (q j)) = 0)
    (x : Fin m → ℝ) :
    ((rowTerminalFromV3 R (q p) ×ₖ rowTerminalFromV3 R (q p)) ∘ₖ
      rowFieldEndpointV3 R (q (p+k)) (q p)) (g,x) =
      finiteStateCascadeSplitLaw (rowEnergy R g 0) (fun l => Paper.parisiCDF R.μ (q (l+1)))
        (fun l => rowGaussianInput R (q (l+1)) (q l)) p k (finiteProfileField x) := by
  let T := rowTerminalFromV3 R (q p)
  let V := rowEnergy R g 0
  let b := fun l => Paper.parisiCDF R.μ (q (l+1))
  let A := fun l => rowGaussianInput R (q (l+1)) (q l)
  let G := finiteStateCascadeGibbsKernel V b A p
  let _ : IsMarkovKernel T := rowTerminalFromV3_markov R hr _
  let _ : IsMarkovKernel G := isMarkovKernel_finiteStateCascadeGibbsKernel V b (fun _ => Paper.parisiCDF_nonneg _ _) A p
  have hPrefix := finiteProfile_sharedPrefixLawV4 R hr g q h0 hq p k hMass x
  have terminal (y) : T (g,y) = G (finiteProfileField y) := finiteProfile_terminalLawV4 R hr g q h0 hq p
    (fun j hj => hMass j (by omega)) y
  have hstate : Measurable (fun y : Fin m → ℝ => (g,y)) := measurable_const.prodMk measurable_id
  change ((T ×ₖ T) ∘ₖ _) (g,x) = (G ×ₖ G) ∘ₘ _
  rw [← hPrefix]
  ext s hs
  rw [Kernel.comp_apply' _ _ _ hs, Measure.bind_apply hs (G ×ₖ G).aemeasurable,
    rowFieldEndpointV3_apply R hr _ _ (hq (Nat.le_add_right p k)),
    lintegral_map ((T ×ₖ T).measurable_coe hs) hstate,
    lintegral_map ((G ×ₖ G).measurable_coe hs) (measurable_finiteProfileField _)]
  apply lintegral_congr
  intro y
  simp only [Kernel.prod_apply,terminal]

end SKUpper.Marked
