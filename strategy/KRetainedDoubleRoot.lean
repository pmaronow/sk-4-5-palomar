module
public import KRetainedDoubleIntegrate
public import Scalar

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat CompactShape SKSharp.Thermal
open scoped Topology Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

set_option maxHeartbeats 1050000 in

theorem retainedDoubleRun_congr_root (w : CompactWeights) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : w.free {q} = 0) (o p x y z t : X) (hN : DoubleRetainedFresh o p x y z t)
    (f g : CompactTree X → ℝ) (hfg : ∀ cs, f (.fork q cs) = g (.fork q cs)) :
    retainedDoubleRun w lower q o p x y z t f = retainedDoubleRun w lower q o p x y z t g := by
  let L (a : CompactTree X → ℝ) (U : CompactTree X) :=
    CompactTree.run w lower [z,t] U (retainedSplitTest q z t a)
  have hIdx {n : ℕ} (T : Fin n → CompactTree X) (hT : ∀ i, RetainedFresh q z t (T i)) :
      L f (indexedFork q T) = L g (indexedFork q T) := by
    unfold L
    simp only [run_retained_indexed_grouped w lower q hq1 hq T z t hN.zt
      (fun i => (hT i).fresh₁) (fun i => (hT i).fresh₂) (fun i => (hT i).after)]
    simp only [retainedIndexedGrouped,indexedFork,atFork,hfg]
  have h₂ (U V : CompactTree X) (hU : RetainedFresh q z t U) (hV : RetainedFresh q z t V) :
      L f (fork₂ q U V) = L g (fork₂ q U V) :=
    hIdx ![U,V] (fun i => by fin_cases i; exacts [hU,hV])
  have h₃ (U V W : CompactTree X) (hU : RetainedFresh q z t U) (hV : RetainedFresh q z t V)
      (hW : RetainedFresh q z t W) : L f (fork₃ q U V W) = L g (fork₃ q U V W) :=
    hIdx ![U,V,W] (fun i => by fin_cases i; exacts [hU,hV,hW])
  have h₄ (U V W R : CompactTree X) (hU : RetainedFresh q z t U) (hV : RetainedFresh q z t V)
      (hW : RetainedFresh q z t W) (hR : RetainedFresh q z t R) :
      L f (fork₄ q U V W R) = L g (fork₄ q U V W R) :=
    hIdx ![U,V,W,R] (fun i => by fin_cases i; exacts [hU,hV,hW,hR])
  have hSingle (c : X) (hc : c ∈ [o,p,x,y]) : RetainedFresh q z t (.twig c) :=
    RetainedFresh.twig q z t c (hN.second c hc).1 (hN.second c hc).2
  have hSupp (c k : X) (hc : c ∈ [o,p,x,y]) (hk : k ∈ [o,p,x,y]) (U : CompactTree X)
      (hU : firstTwigSupport q c k U) : RetainedFresh q z t U :=
    firstTwigSupport_fresh q c k z t U hU (hN.second c hc).1 (hN.second k hk).1 (hN.second c hc).2 (hN.second k hk).2
  let C (k c : X) := CompactTree.choose w k q (.twig c)
  let a := w.left q-2*w.right q
  let b := w.left q-3*w.right q
  have hC (c k : X) (F G : CompactTree X → ℝ)
      (h : ∀ U, firstTwigSupport q c k U → F U = G U) : C k c F = C k c G :=
    CompactTree.chooseTwig_congr w q k c F G (h _ (.inl rfl)) (fun r hr => h _ (.inr ⟨r,hr,rfl⟩))
  have hL : C x o (fun U => C y p (fun V => L f (fork₂ q U V))+a*L f (fork₃ q (.twig y) U (.twig p))) =
      C x o (fun U => C y p (fun V => L g (fork₂ q U V))+a*L g (fork₃ q (.twig y) U (.twig p))) := by
    apply hC
    intro U hU
    have hU' := hSupp o x (by simp) (by simp) U hU
    have hOther : C y p (fun V => L f (fork₂ q U V)) = C y p (fun V => L g (fork₂ q U V)) :=
      hC p y _ _ (fun V hV => h₂ U V hU' (hSupp p y (by simp) (by simp) V hV))
    rw [hOther,h₃ _ _ _ (hSingle y (by simp)) hU' (hSingle p (by simp))]
  have hR : C x p (fun U => C y o (fun V => L f (fork₂ q V U))+a*L f (fork₃ q (.twig y) (.twig o) U)) =
      C x p (fun U => C y o (fun V => L g (fork₂ q V U))+a*L g (fork₃ q (.twig y) (.twig o) U)) := by
    apply hC
    intro U hU
    have hU' := hSupp p x (by simp) (by simp) U hU
    have hOther : C y o (fun V => L f (fork₂ q V U)) = C y o (fun V => L g (fork₂ q V U)) :=
      hC o y _ _ (fun V hV => h₂ V U (hSupp o y (by simp) (by simp) V hV) hU')
    rw [hOther,h₃ _ _ _ (hSingle y (by simp)) (hSingle o (by simp)) hU']
  have hBL : C y o (fun U => L f (fork₃ q (.twig x) U (.twig p))) =
      C y o (fun U => L g (fork₃ q (.twig x) U (.twig p))) :=
    hC o y _ _ (fun U hU => h₃ _ _ _ (hSingle x (by simp))
      (hSupp o y (by simp) (by simp) U hU) (hSingle p (by simp)))
  have hBR : C y p (fun U => L f (fork₃ q (.twig x) (.twig o) U)) =
      C y p (fun U => L g (fork₃ q (.twig x) (.twig o) U)) :=
    hC p y _ _ (fun U hU => h₃ _ _ _ (hSingle x (by simp)) (hSingle o (by simp))
      (hSupp p y (by simp) (by simp) U hU))
  unfold retainedDoubleRun
  simp only [run_retained_binary_grouped w lower q hq o p x y hN.xy hN.xo hN.xp hN.yo hN.yp]
  change retainedBinaryGrouped w q o p x y (L f) = retainedBinaryGrouped w q o p x y (L g)
  change C x o (fun U => C y p (fun V => L f (fork₂ q U V))+a*L f (fork₃ q (.twig y) U (.twig p)))+
    C x p (fun U => C y o (fun V => L f (fork₂ q V U))+a*L f (fork₃ q (.twig y) (.twig o) U))+
    a*(C y o (fun U => L f (fork₃ q (.twig x) U (.twig p)))+C y p (fun U => L f (fork₃ q (.twig x) (.twig o) U))+
      b*L f (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p))) = _
  rw [hL,hR,hBL,hBR,h₄ _ _ _ _ (hSingle y (by simp)) (hSingle x (by simp)) (hSingle o (by simp)) (hSingle p (by simp))]
  rfl

theorem scalarDoubleRun_retained_value (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : (μ:Measure Paper.Overlap) {q} = 0)
    (hCDF : ∀ u ∈ Ioo (q:ℝ) 1, ContinuousAt (parisiCDF μ) u)
    (o p x y z t : X) (hN : DoubleRetainedFresh o p x y z t) :
    retainedDoubleRun (nativeScalarWeights μ s) lower q o p x y z t (scalarRootValue β μ) =
      4*(∫ ω,(D β μ q ω)^2-2*parisiCDF μ q*(C β μ q ω)^3 ∂canonicalBrownianMeasure) := by
  let w := nativeScalarWeights μ s
  let _ : IsFiniteMeasure w.free := inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  let V (ω : Paper.BrownianSample) := optimalStateReal β μ ω q
  let F (ω : Paper.BrownianSample) (T : CompactTree X) := scalarTreeValue β μ q T (V ω)
  have hV : Measurable V := measurable_optimalStateReal_time β hβ μ q.property
  have hF : TreeTestMeasurable F := by
    intro S
    let _ : BorelSpace (clocks S) := clockBorel S
    let _ : SecondCountableTopology (clocks S) := clockSecondCountable S
    have hC : Continuous (fun p : clocks S×ℝ => ((μ,q,p.2),p.1) : _ → ScalarTreeParameters×clocks S) :=
      (continuous_const.prodMk (continuous_const.prodMk continuous_snd)).prodMk continuous_fst
    have hM : Measurable (fun p : Paper.BrownianSample×clocks S => (p.2,V p.1)) :=
      measurable_snd.prodMk (hV.comp measurable_fst)
    exact ((continuous_scalarTreeValue_of_shape β S).comp hC).measurable.comp hM
  have hb (ω : Paper.BrownianSample) (T : CompactTree X) : ‖F ω T‖ ≤ 1 := (scalarTreeValue_control β μ T q).2 (V ω)
  have hA := nativeFree_noAtom_of_noAtom μ s hs hμ q hq
  rw [retainedDoubleRun_congr_root w lower q hq1 hA o p x y z t hN _ (fun T => ∫ ω,F ω T ∂canonicalBrownianMeasure)
      (fun cs => scalarRootValue_fork_mean β hβ μ q cs),
    retainedDoubleRun_integral canonicalBrownianMeasure w (nativeScalarWeights_bounded μ s hs) zero_le_one
      (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s)
      lower q o p x y z t F hF hb]
  have he (ω : Paper.BrownianSample) : retainedDoubleRun w lower q o p x y z t (F ω) =
      4*((D β μ q ω)^2-2*parisiCDF μ q*(C β μ q ω)^3) := by
    simpa only [D,C,jetProcess,parisiSpatialJet_two,V] using
      retainedDoubleRun_scalar β hβ μ s hs hμ lower q hq1 hq hCDF o p x y z t hN (V ω)
  simp_rw [he]
  rw [integral_const_mul]

theorem scalarDoubleRun_retained_curvature (β : ℝ) (hβ : 0 < β) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : (μ:Measure Paper.Overlap) {q} = 0)
    (hCDF : ∀ u ∈ Ioo (q:ℝ) 1, ContinuousAt (parisiCDF μ) u)
    (o p x y z t : X) (hN : DoubleRetainedFresh o p x y z t) :
    retainedDoubleRun (nativeScalarWeights μ s) lower q o p x y z t (scalarRootValue β μ) =
      (4/(β^2)^2)*curvature (β^2) μ q := by
  rw [scalarDoubleRun_retained_value β hβ.ne' μ s hs hμ lower q hq1 hq hCDF o p x y z t hN,curvature]
  have hW : Integrable (fun ω => (D β μ q ω)^2) canonicalBrownianMeasure := integrable_jetProcess_pow β hβ.ne' μ 2 2 q.property
  have hH : Integrable (fun ω => (C β μ q ω)^3) canonicalBrownianMeasure := integrable_jetProcess_pow β hβ.ne' μ 1 3 q.property
  rw [integral_sub hW (hH.const_mul _),integral_const_mul,actualScalarCurvatureSource,
    actualScalarCurvatureA,actualScalarCurvatureB,Real.sqrt_sq_eq_abs,abs_of_pos hβ]
  field_simp [hβ.ne']

end
end SKSharp.Scalar
