module
public import KContinuation
public import ShortThermalStieltjes

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

mutual
  theorem scalarTreeValue_control (β : ℝ) (μ : Paper.ParisiMeasure) (T : CompactTree X) (a : Paper.Overlap) :
      Continuous (scalarTreeValue β μ a T) ∧ ∀ x, ‖scalarTreeValue β μ a T x‖ ≤ 1 := by
    cases T with
    | leaf marks =>
      by_cases h : marks.card % 2 = 0
      · simp only [scalarTreeValue,h,ite_true,norm_one]
        exact ⟨continuous_const,fun _ => le_rfl⟩
      · simp only [scalarTreeValue,h,ite_false]
        have hc : Continuous (fun x : ℝ => (a,x)) := continuous_const.prodMk continuous_id
        exact ⟨(continuous_scalarMagnetization β μ).comp hc,scalarMagnetization_bound β μ a⟩
    | fork q cs =>
      obtain ⟨hc,hb⟩ := scalarForestValue_control β μ cs (max a q)
      simp only [scalarTreeValue]
      exact ⟨continuous_compactTransition β μ a q hc hb,compactTransition_bound β μ a q hb⟩
  termination_by structural T

  theorem scalarForestValue_control (β : ℝ) (μ : Paper.ParisiMeasure) (cs : CompactForest X)
      (a : Paper.Overlap) :
      Continuous (scalarForestValue β μ a cs) ∧ ∀ x, ‖scalarForestValue β μ a cs x‖ ≤ 1 := by
    cases cs with
    | nil =>
      simp only [scalarForestValue,norm_one]
      exact ⟨continuous_const,fun _ => le_rfl⟩
    | cons t rest =>
      obtain ⟨hT,hTb⟩ := scalarTreeValue_control β μ t a
      obtain ⟨hR,hRb⟩ := scalarForestValue_control β μ rest a
      simp only [scalarForestValue]
      exact ⟨hT.mul hR,fun x => by
        rw [norm_mul]
        simpa only [mul_one] using mul_le_mul (hTb x) (hRb x) (norm_nonneg _) zero_le_one⟩
  termination_by structural cs
end

theorem scalarTreeValue_fork_on_level (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (cs : CompactForest X) (x : ℝ) :
    scalarTreeValue β μ a (.fork a cs) x = scalarForestValue β μ a cs x := by
  rw [scalarTreeValue,max_self,compactTransition_self β hβ μ a (scalarForestValue_control β μ cs a).1.measurable]

def nativeScalarWeights (μ : Paper.ParisiMeasure) (s : ℝ) : CompactWeights :=
  ⟨parisiFreeMeasure μ s,fun q => (μ:Measure Paper.Overlap).real (Iio q),fun q => parisiCDF μ q⟩

theorem nativeFree_restrict_eq (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) {S : Set Paper.Overlap} (hS : MeasurableSet S)
    (h0 : zeroOverlap ∉ S) :
    (parisiFreeMeasure μ s).restrict S = (μ:Measure Paper.Overlap).restrict S := by
  rw [←root_add_parisiFreeMeasure μ s hs hμ,Measure.restrict_add]
  have he : ((ENNReal.ofReal s • Measure.dirac zeroOverlap : Measure Paper.Overlap)).restrict S = 0 := by
    rw [Measure.restrict_eq_zero,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hS,
      indicator_of_notMem h0,mul_zero]
  rw [he,zero_add]

theorem nativeScalarWeights_left_eq_right (μ : Paper.ParisiMeasure) (s : ℝ) (q : Paper.Overlap)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) :
    (nativeScalarWeights μ s).left q = (nativeScalarWeights μ s).right q := by
  change (μ:Measure Paper.Overlap).real (Iio q) = (μ:Measure Paper.Overlap).real (Iic q)
  have h : Iio q =ᵐ[(μ:Measure Paper.Overlap)] Iic q := by
    have hn : ∀ᵐ y : Paper.Overlap ∂(μ:Measure Paper.Overlap), y ≠ q := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using hq
    filter_upwards [hn] with y hy
    apply propext
    change (y:ℝ) < (q:ℝ) ↔ (y:ℝ) ≤ (q:ℝ)
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (fun he => hy (Subtype.ext he))⟩
  exact congrArg ENNReal.toReal (measure_congr h)

theorem scalarTwig_oneMark (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : Paper.Overlap) (c z : X) (x : ℝ) :
    CompactTree.choose (nativeScalarWeights μ s) z a (.twig c) (fun T => scalarTreeValue β μ a T x) =
      parisiHessian β μ (a,x)+parisiCDF μ a*scalarMagnetization β μ a x^2 := by
  have hset : Ioc a (1:Paper.Overlap) = Ioi a := by
    ext q
    exact ⟨And.left,fun h => ⟨h,q.property.2⟩⟩
  have h0 : zeroOverlap ∉ Ioi a := not_lt_of_ge a.property.1
  simp only [CompactTree.twig,CompactTree.choose,scalarTreeValue_twoMarks,hset,nativeScalarWeights]
  rw [nativeFree_restrict_eq μ s hs hμ measurableSet_Ioi h0]
  have he : (∫ q in Ioi a, scalarTreeValue β μ a
      (CompactTree.branchAt q z (.leaf (c ::ₘ 0))) x ∂(μ:Measure Paper.Overlap)) =
        ∫ q in Ioi a, conditionalMoment β μ gradientSquare a q x ∂(μ:Measure Paper.Overlap) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro q hq
    exact scalarTreeValue_pair β μ a q hq.le c z x
  rw [he,SKSharp.Thermal.scalar_hessian_future_identity β hβ μ a x]
  simp only [SKSharp.Thermal.scalarFutureVariance,scalarMagnetization]
  ring

theorem scalarTwig_oneMark_const (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (a : Paper.Overlap) (c z : X) :
    CompactTree.choose (nativeScalarWeights μ s) z a (.twig c) (fun _ => 1) = parisiCDF μ a := by
  have hset : Ioc a (1:Paper.Overlap) = Ioi a := by
    ext q
    exact ⟨And.left,fun h => ⟨h,q.property.2⟩⟩
  have h0 : zeroOverlap ∉ Ioi a := not_lt_of_ge a.property.1
  simp only [CompactTree.twig,CompactTree.choose,hset,nativeScalarWeights]
  rw [nativeFree_restrict_eq μ s hs hμ measurableSet_Ioi h0,integral_const,smul_eq_mul,mul_one,measureReal_restrict_apply_univ,
    ←compl_Iic,measureReal_compl measurableSet_Iic,probReal_univ,sub_sub_cancel]
  rfl

theorem chooseTwig_mulConst (w : CompactWeights) (a : Paper.Overlap) (c z : X)
    (k : ℝ) (F : CompactTree X → ℝ) :
    CompactTree.choose w z a (.twig c) (fun t => k * F t) =
      k*CompactTree.choose w z a (.twig c) F := by
  simp only [CompactTree.twig,CompactTree.choose,integral_const_mul]
  ring

end
end SKSharp.Scalar
