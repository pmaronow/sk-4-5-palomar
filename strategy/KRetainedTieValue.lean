module
public import KRetainedTieRun
public import KCompactRunIntegrate

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat CompactShape
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X E : Type} [MeasurableSpace E]

theorem retainedSplitTest_treeMeasurable {F : E → CompactTree X → ℝ} (hF : TreeTestMeasurable F)
    (q : ClockLevel) (x y : X) : TreeTestMeasurable (fun e => retainedSplitTest q x y (F e)) := by
  intro S
  let _ : BorelSpace (clocks S) := clockBorel S
  have hL : Measurable (fun p : E×clocks S => (realize S p.2).sharedLevel x y) :=
    ((continuous_sharedLevel x y S).measurable).comp measurable_snd
  have hE : MeasurableSet {p : E×clocks S | ¬(realize S p.2).shareLeaf x y ∧ (realize S p.2).sharedLevel x y = q} := by
    simp_rw [shareLeaf_realize]
    exact (MeasurableSet.const _).inter (measurableSet_eq_fun hL measurable_const)
  exact (hF S).ite hE measurable_const

theorem scalarRootValue_fork_mean (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (q : ClockLevel) (cs : CompactForest X) :
    scalarRootValue β μ (.fork q cs) =
      ∫ ω, scalarTreeValue β μ q (.fork q cs) (optimalStateReal β μ ω q) ∂canonicalBrownianMeasure := by
  have h := scalarForestValue_control β μ cs q
  change compactTransition β μ 0 q (scalarForestValue β μ (max 0 q) cs) 0 = _
  rw [max_eq_right (show (0:ClockLevel) ≤ q from q.property.1),
    scalarTransition_root_expectation β hβ μ q h.1.measurable h.2]
  simp_rw [scalarTreeValue_fork_on_level β hβ μ q cs]

private theorem retainedBinaryGrouped_scalar (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (o p x y : X) (v : ℝ) :
    retainedBinaryGrouped (nativeScalarWeights μ s) q o p x y (fun T => scalarTreeValue β μ q T v) =
      2*parisiHessian β μ (q,v)^2 := by
  let w := nativeScalarWeights μ s
  let A := parisiCDF μ q
  let M := scalarMagnetization β μ q v
  let H := parisiHessian β μ (q,v)
  let U := H+A*M^2
  let a := w.left q-2*w.right q
  let f (T : CompactTree X) := scalarTreeValue β μ q T v
  let C (z c : X) := CompactTree.choose w z q (.twig c)
  have hU (z c : X) : C z c f = U := scalarTwig_oneMark β hβ μ s hs hμ q c z v
  have h₂ (T S : CompactTree X) : f (fork₂ q T S) = f T*f S := by
    simp only [f,fork₂,scalarTreeValue_fork_on_level β hβ μ,scalarForestValue,mul_one]
  have h₃L (T : CompactTree X) (z c : X) : f (fork₃ q (.twig z) T (.twig c)) = M^2*f T := by
    simp only [f,fork₃,scalarTreeValue_fork_on_level β hβ μ,scalarForestValue,scalarTreeValue_twig,mul_one,M]
    ring
  have h₃R (T : CompactTree X) (z c : X) : f (fork₃ q (.twig z) (.twig c) T) = M^2*f T := by
    simp only [f,fork₃,scalarTreeValue_fork_on_level β hβ μ,scalarForestValue,scalarTreeValue_twig,mul_one,M]
    ring
  have h₄ : f (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p)) = M^4 := by
    simp only [f,fork₄,scalarTreeValue_fork_on_level β hβ μ,scalarForestValue,scalarTreeValue_twig,mul_one,M]
    ring
  have hL (T : CompactTree X) :
      C y p (fun S => f (fork₂ q T S))+a*f (fork₃ q (.twig y) T (.twig p)) = (U+a*M^2)*f T := by
    change CompactTree.choose w y q (.twig p) _ + _ = _
    simp only [h₂,chooseTwig_mulConst,h₃L]
    change f T*C y p f + _ = _
    rw [hU]
    ring
  have hR (T : CompactTree X) :
      C y o (fun S => f (fork₂ q S T))+a*f (fork₃ q (.twig y) (.twig o) T) = (U+a*M^2)*f T := by
    change CompactTree.choose w y q (.twig o) _ + _ = _
    simp only [h₂,h₃R]
    simp_rw [mul_comm (f _) (f T),chooseTwig_mulConst]
    change f T*C y o f + _ = _
    rw [hU]
    ring
  change C x o (fun T => C y p (fun S => f (fork₂ q T S))+a*f (fork₃ q (.twig y) T (.twig p)))+
    C x p (fun T => C y o (fun S => f (fork₂ q S T))+a*f (fork₃ q (.twig y) (.twig o) T))+
    a*(C y o (fun T => f (fork₃ q (.twig x) T (.twig p)))+
      C y p (fun T => f (fork₃ q (.twig x) (.twig o) T))+
      (w.left q-3*w.right q)*f (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p))) = 2*H^2
  rw [funext hL,funext hR]
  simp only [h₃L,h₃R,h₄,C,chooseTwig_mulConst]
  change (U+a*M^2)*C x o f+(U+a*M^2)*C x p f+
    a*(M^2*C y o f+M^2*C y p f+(w.left q-3*w.right q)*M^4) = _
  rw [hU,hU,hU,hU]
  have ha : w.left q = A := nativeScalarWeights_left_eq_right μ s q hq
  have hright : w.right q = A := rfl
  dsimp only [a,U]
  rw [ha,hright]
  ring

private theorem retainedBinaryGrouped_const (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (q : ClockLevel)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (o p x y : X) :
    retainedBinaryGrouped (nativeScalarWeights μ s) q o p x y (fun _ => 1) = 0 := by
  let w := nativeScalarWeights μ s
  let A := parisiCDF μ q
  have hL : w.left q = A := nativeScalarWeights_left_eq_right μ s q hq
  have hR : w.right q = A := rfl
  have hC (z c : X) : CompactTree.choose w z q (.twig c) (fun _ => 1) = A :=
    scalarTwig_oneMark_const μ s hs hμ q c z
  have he : A+(A-2*A) = 0 := by ring
  simp only [retainedBinaryGrouped,w,hC,hL,hR,mul_one,he]
  have hZ (z c : X) : CompactTree.choose w z q (.twig c) (fun _ => 0) = 0 := by
    simpa only [zero_mul] using CompactTree.choose_mulConst w z q (.twig c) 0 (fun _ => 1)
  change CompactTree.choose w x q (.twig o) (fun _ => 0)+
    CompactTree.choose w x q (.twig p) (fun _ => 0)+(A-2*A)*(A+A+(A-3*A)) = _
  rw [hZ,hZ]
  ring

theorem scalarRun_retained_value (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel)
    (hq : (μ:Measure Paper.Overlap) {q} = 0) (o p x y : X)
    (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p) :
    CompactTree.run (nativeScalarWeights μ s) lower [x,y] (scalarPairTree o p q)
      (retainedSplitTest q x y (scalarRootValue β μ)) = 2*(∫ ω, C β μ q ω^2 ∂canonicalBrownianMeasure) := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω q
  let F (ω : Paper.BrownianSample) (T : CompactTree X) := scalarTreeValue β μ q T (V ω)
  have hV : Measurable V := measurable_optimalStateReal_time β hβ μ q.property
  have hF : TreeTestMeasurable F := by
    intro S
    let _ : BorelSpace (clocks S) := clockBorel S
    let _ : SecondCountableTopology (clocks S) := clockSecondCountable S
    have hc : Continuous (fun p : clocks S×ℝ => ((μ,q,p.2),p.1) : _ → ScalarTreeParameters×clocks S) :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_snd)).prodMk continuous_fst
    have hm : Measurable (fun p : Paper.BrownianSample×clocks S => (p.2,V p.1)) :=
      measurable_snd.prodMk (hV.comp measurable_fst)
    exact ((continuous_scalarTreeValue_of_shape β S).comp hc).measurable.comp hm
  have hb (ω : Paper.BrownianSample) (T : CompactTree X) : ‖F ω T‖ ≤ 1 := (scalarTreeValue_control β μ T q).2 (V ω)
  have hG (ω : Paper.BrownianSample) (T : CompactTree X) : ‖retainedSplitTest q x y (F ω) T‖ ≤ 1 := by
    unfold retainedSplitTest
    split_ifs
    · exact hb ω T
    · simp
  have hA := nativeFree_noAtom_of_noAtom μ s hs hμ q hq
  have hRun := run_retained_binary_grouped w lower q hA o p x y hxy hxo hxp hyo hyp
  rw [hRun]
  have hRoot : retainedBinaryGrouped w q o p x y (scalarRootValue β μ) =
      retainedBinaryGrouped w q o p x y (fun T => ∫ ω, F ω T ∂canonicalBrownianMeasure) := by
    simp only [retainedBinaryGrouped,fork₂,fork₃,fork₄,scalarRootValue_fork_mean β hβ μ q,F,V]
  rw [hRoot,←hRun]
  have hTest (T : CompactTree X) :
      retainedSplitTest q x y (fun U => ∫ ω, F ω U ∂canonicalBrownianMeasure) T =
        ∫ ω, retainedSplitTest q x y (F ω) T ∂canonicalBrownianMeasure := by
    unfold retainedSplitTest
    split_ifs <;> simp
  rw [funext hTest,CompactTree.run_integral_bounded canonicalBrownianMeasure w (nativeScalarWeights_bounded μ s hs)
    zero_le_one (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s)
    lower [x,y] (scalarPairTree o p q) _ (retainedSplitTest_treeMeasurable hF q x y) hG]
  simp_rw [hRun]
  have he (ω : Paper.BrownianSample) : retainedBinaryGrouped w q o p x y (F ω) =
      2*parisiHessian β μ (q,V ω)^2 := retainedBinaryGrouped_scalar β hβ μ s hs hμ q hq o p x y (V ω)
  simp_rw [he]
  rw [integral_const_mul]
  simp only [C,jetProcess,parisiSpatialJet_two,V]

theorem scalarRun_retained_const (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc 0 1)
    (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq : (μ:Measure Paper.Overlap) {q} = 0) (o p x y : X)
    (hxy : x ≠ y) (hxo : x ≠ o) (hxp : x ≠ p) (hyo : y ≠ o) (hyp : y ≠ p) :
    CompactTree.run (nativeScalarWeights μ s) lower [x,y] (scalarPairTree o p q)
      (retainedSplitTest q x y (fun _ => 1)) = 0 := by
  rw [run_retained_binary_grouped _ lower q (nativeFree_noAtom_of_noAtom μ s hs hμ q hq) o p x y hxy hxo hxp hyo hyp,
    retainedBinaryGrouped_const μ s hs hμ q hq]

end
end SKSharp.Scalar
