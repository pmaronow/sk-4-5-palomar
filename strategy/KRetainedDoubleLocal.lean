module
public import KRetainedSecondCross

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Classical

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

structure DoubleRetainedFresh (o p x y z t : X) : Prop where
  xy : x ≠ y
  xo : x ≠ o
  xp : x ≠ p
  yo : y ≠ o
  yp : y ≠ p
  zt : z ≠ t
  second : ∀ c ∈ [o,p,x,y], z ≠ c ∧ t ≠ c

def retainedDoubleRun (w : CompactWeights) (lower q : ClockLevel) (o p x y z t : X)
    (f : CompactTree X → ℝ) : ℝ :=
  CompactTree.run w lower [x,y] (scalarPairTree o p q)
    (retainedSplitTest q x y (fun U => CompactTree.run w lower [z,t] U (retainedSplitTest q z t f)))

private theorem chooseTwig_congr_firstSupport (w : CompactWeights) (q : ClockLevel) (o x : X)
    (f g : CompactTree X → ℝ) (h : ∀ T, firstTwigSupport q o x T → f T = g T) :
    CompactTree.choose w x q (.twig o) f = CompactTree.choose w x q (.twig o) g :=
  CompactTree.chooseTwig_congr w q x o f g (h _ (.inl rfl)) (fun r hr => h _ (.inr ⟨r,hr,rfl⟩))

private theorem chooseTwig_linear_of_integrable (w : CompactWeights) (q : ClockLevel) (o x : X)
    (f g : CompactTree X → ℝ) (a b : ℝ)
    (hf : IntegrableOn (fun r => f (CompactTree.branchAt r x (.twig o))) (Ioc q 1) w.free)
    (hg : IntegrableOn (fun r => g (CompactTree.branchAt r x (.twig o))) (Ioc q 1) w.free) :
    CompactTree.choose w x q (.twig o) (fun T => a*f T+b*g T) =
      a*CompactTree.choose w x q (.twig o) f+b*CompactTree.choose w x q (.twig o) g := by
  simp only [CompactTree.twig,CompactTree.choose]
  change IntegrableOn (fun r => f (CompactTree.branchAt r x (.leaf (o ::ₘ 0)))) (Ioc q 1) w.free at hf
  change IntegrableOn (fun r => g (CompactTree.branchAt r x (.leaf (o ::ₘ 0)))) (Ioc q 1) w.free at hg
  rw [integral_add (hf.const_mul _) (hg.const_mul _),integral_const_mul,integral_const_mul]
  ring

set_option maxHeartbeats 1800000 in

theorem retainedDoubleRun_scalar (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (s : ℝ)
    (hs : s ∈ Icc 0 1) (hμ : μ ∈ scalarFloor s) (lower q : ClockLevel) (hq1 : q < 1)
    (hq : (μ:Measure Paper.Overlap) {q} = 0)
    (hCDF : ∀ u ∈ Ioo (q:ℝ) 1, ContinuousAt (parisiCDF μ) u)
    (o p x y z t : X) (hN : DoubleRetainedFresh o p x y z t) (v : ℝ) :
    retainedDoubleRun (nativeScalarWeights μ s) lower q o p x y z t (fun T => scalarTreeValue β μ q T v) =
      4*((parisiSpatialJet β μ 3 q v)^2-2*parisiCDF μ q*(parisiHessian β μ (q,v))^3) := by
  let w := nativeScalarWeights μ s
  let A := parisiCDF μ q
  let a := w.left q-2*w.right q
  let b := w.left q-3*w.right q
  let M := scalarMagnetization β μ q v
  let H := parisiHessian β μ (q,v)
  let W := parisiSpatialJet β μ 3 q v
  let Q := H+A*M^2
  let J := W+2*A*M*H
  let f : CompactTree X → ℝ := fun T => scalarTreeValue β μ q T v
  let d (T : CompactTree X) := scalarChildResponse β μ s q z T v
  let C (mark c : X) := CompactTree.choose w mark q (.twig c)
  let B (T : CompactTree X) := CompactTree.run w lower [z,t] T (retainedSplitTest q z t f)
  have hCDF' (r : ClockLevel) : ∀ u ∈ Ioo (q:ℝ) (r:ℝ), ContinuousAt (parisiCDF μ) u :=
    fun u hu => hCDF u ⟨hu.1,hu.2.trans_le r.property.2⟩
  have hfresh (c : X) (hc : c ∈ [o,p,x,y]) : RetainedFresh q z t (.twig c) :=
    RetainedFresh.twig q z t c (hN.second c hc).1 (hN.second c hc).2
  have hSupp (c k : X) (hc : c ∈ [o,p,x,y]) (hk : k ∈ [o,p,x,y]) (T : CompactTree X)
      (hT : firstTwigSupport q c k T) : RetainedFresh q z t T :=
    firstTwigSupport_fresh q c k z t T hT (hN.second c hc).1 (hN.second k hk).1
      (hN.second c hc).2 (hN.second k hk).2
  have hSym (c k : X) (T : CompactTree X) (hT : firstTwigSupport q c k T) :
      d T = scalarChildResponse β μ s q t T v :=
    scalarChildResponse_eq_of_firstTwig β hβ μ s hs hμ q hCDF z t c k T hT v
  have hQ (k c : X) : C k c f = Q := scalarTwig_oneMark β hβ μ s hs hμ q c k v
  have hJ (k c : X) : C k c d = J := scalarTwig_oneMark_derivative β hβ μ s hs hμ q hCDF c k z v
  have hfI (c k : X) : IntegrableOn (fun r => f (CompactTree.branchAt r k (.twig c))) (Ioc q 1) w.free := by
    change IntegrableOn (fun r => f (CompactTree.branchAt r k (.twig c))) (Ioc q 1) (parisiFreeMeasure μ s)
    have hm := ((scalarTreeValue_testMeasurable β μ q v).birth k).eval (.twig c)
    have hA : Measurable (fun r : ClockLevel => ((),r)) := measurable_const.prodMk measurable_id
    exact (integrable_const (1:ℝ)).mono' (hm.comp hA).aestronglyMeasurable
      (.of_forall fun r => (scalarTreeValue_control β μ (CompactTree.branchAt r k (.twig c)) q).2 v)
  have hdI (c k : X) : IntegrableOn (fun r => d (CompactTree.branchAt r k (.twig c))) (Ioc q 1) w.free := by
    change IntegrableOn (fun r => d (CompactTree.branchAt r k (.twig c))) (Ioc q 1) (parisiFreeMeasure μ s)
    have hc : Continuous (fun r : ClockLevel => (q,r,v)) := continuous_const.prodMk (continuous_id.prodMk continuous_const)
    have hm : Measurable (fun r : ClockLevel => conditionalDerivative β μ gradientSquare q r v) :=
      ((continuous_conditionalDerivative β hβ μ gradientSquare).comp hc).measurable
    have hi : IntegrableOn (fun r : ClockLevel => conditionalDerivative β μ gradientSquare q r v)
        (Ioc q 1) (parisiFreeMeasure μ s) :=
      (integrable_const (kernelBound β gradientSquare)).mono' hm.aestronglyMeasurable
        (.of_forall fun r => conditionalDerivative_bound β μ gradientSquare q r v)
    refine hi.congr ((ae_restrict_mem measurableSet_Ioc).mono (fun r hr => ?_))
    exact (scalarChildResponse_split β hβ μ s hs hμ q r hr.1 (hCDF' r) z c k v).symm
  have hLin (c k : X) (α γ : ℝ) : C k c (fun T => α*d T+γ*f T) = α*J+γ*Q := by
    change CompactTree.choose w k q (.twig c) _ = _
    rw [chooseTwig_linear_of_integrable w q c k d f α γ (hdI c k) (hfI c k)]
    exact congrArg₂ (· + ·) (congrArg (α * ·) (hJ k c)) (congrArg (γ * ·) (hQ k c))
  have h2 (c d₀ k l : X) (hc : c ∈ [o,p,x,y]) (hd : d₀ ∈ [o,p,x,y])
      (hk : k ∈ [o,p,x,y]) (hl : l ∈ [o,p,x,y])
      (U V : CompactTree X) (hU : firstTwigSupport q c k U) (hV : firstTwigSupport q d₀ l V) :
      B (fork₂ q U V) = 2*d U*d V := by
    change CompactTree.run w lower [z,t] (fork₂ q U V) (retainedSplitTest q z t f) = _
    rw [scalarRun_second_two β hβ μ s hs hμ lower q hq1 hq z t hN.zt U V
      (hSupp c k hc hk U hU) (hSupp d₀ l hd hl V hV) v,←hSym c k U hU,←hSym d₀ l V hV]
    change d U*d V+d V*d U = _
    ring
  have h3L (a₀ b₀ c k : X) (ha : a₀ ∈ [o,p,x,y]) (hb : b₀ ∈ [o,p,x,y]) (hc : c ∈ [o,p,x,y])
      (hk : k ∈ [o,p,x,y]) (T : CompactTree X) (hT : firstTwigSupport q c k T) :
      B (fork₃ q (.twig a₀) T (.twig b₀)) = 2*(2*M*H*d T+f T*H^2) :=
    scalarRun_second_three_left β hβ μ s hs hμ lower q hq1 hq z t a₀ b₀ hN.zt T
      (hSupp c k hc hk T hT) (hfresh a₀ ha) (hfresh b₀ hb) v (hSym c k T hT)
  have h3R (a₀ b₀ c k : X) (ha : a₀ ∈ [o,p,x,y]) (hb : b₀ ∈ [o,p,x,y]) (hc : c ∈ [o,p,x,y])
      (hk : k ∈ [o,p,x,y]) (T : CompactTree X) (hT : firstTwigSupport q c k T) :
      B (fork₃ q (.twig a₀) (.twig b₀) T) = 2*(2*M*H*d T+f T*H^2) :=
    scalarRun_second_three_right β hβ μ s hs hμ lower q hq1 hq z t a₀ b₀ hN.zt T
      (hSupp c k hc hk T hT) (hfresh a₀ ha) (hfresh b₀ hb) v (hSym c k T hT)
  have h4 : B (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p)) = 12*H^2*M^2 :=
    scalarRun_second_four β hβ μ s hs hμ lower q hq1 hq z t hN.zt o p x y
      (hfresh o (by simp)) (hfresh p (by simp)) (hfresh x (by simp)) (hfresh y (by simp)) v
  have h2L (U : CompactTree X) (hU : firstTwigSupport q o x U) :
      C y p (fun V => B (fork₂ q U V)) = 2*d U*J := by
    have he : C y p (fun V => B (fork₂ q U V)) = C y p (fun V => (2*d U)*d V) :=
      chooseTwig_congr_firstSupport w q p y _ _ (fun V hV => h2 o p x y (by simp) (by simp) (by simp) (by simp) U V hU hV)
    rw [he]
    change CompactTree.choose w y q (.twig p) _ = _
    rw [CompactTree.choose_mulConst]
    exact congrArg ((2*d U) * ·) (hJ y p)
  have h2R (U : CompactTree X) (hU : firstTwigSupport q p x U) :
      C y o (fun V => B (fork₂ q V U)) = 2*d U*J := by
    have he : C y o (fun V => B (fork₂ q V U)) = C y o (fun V => (2*d U)*d V) := by
      apply chooseTwig_congr_firstSupport
      intro V hV
      rw [h2 o p y x (by simp) (by simp) (by simp) (by simp) V U hV hU]
      ring
    rw [he]
    change CompactTree.choose w y q (.twig o) _ = _
    rw [CompactTree.choose_mulConst]
    exact congrArg ((2*d U) * ·) (hJ y o)
  let Z := 2*(2*M*H*J+Q*H^2)
  have hFirstL : C x o (fun U => C y p (fun V => B (fork₂ q U V))+a*B (fork₃ q (.twig y) U (.twig p))) =
      2*J^2+a*Z := by
    have he : C x o (fun U => C y p (fun V => B (fork₂ q U V))+a*B (fork₃ q (.twig y) U (.twig p))) =
        C x o (fun U => (2*J+a*4*M*H)*d U+(a*2*H^2)*f U) := by
      apply chooseTwig_congr_firstSupport
      intro U hU
      rw [h2L U hU,h3L y p o x (by simp) (by simp) (by simp) (by simp) U hU]
      ring
    rw [he,hLin]
    unfold Z
    ring
  have hFirstR : C x p (fun U => C y o (fun V => B (fork₂ q V U))+a*B (fork₃ q (.twig y) (.twig o) U)) =
      2*J^2+a*Z := by
    have he : C x p (fun U => C y o (fun V => B (fork₂ q V U))+a*B (fork₃ q (.twig y) (.twig o) U)) =
        C x p (fun U => (2*J+a*4*M*H)*d U+(a*2*H^2)*f U) := by
      apply chooseTwig_congr_firstSupport
      intro U hU
      rw [h2R U hU,h3R y o p x (by simp) (by simp) (by simp) (by simp) U hU]
      ring
    rw [he,hLin]
    unfold Z
    ring
  have hLaterL : C y o (fun U => B (fork₃ q (.twig x) U (.twig p))) = Z := by
    have he : C y o (fun U => B (fork₃ q (.twig x) U (.twig p))) =
        C y o (fun U => (4*M*H)*d U+(2*H^2)*f U) := by
      apply chooseTwig_congr_firstSupport
      intro U hU
      rw [h3L x p o y (by simp) (by simp) (by simp) (by simp) U hU]
      ring
    rw [he,hLin]
    unfold Z
    ring
  have hLaterR : C y p (fun U => B (fork₃ q (.twig x) (.twig o) U)) = Z := by
    have he : C y p (fun U => B (fork₃ q (.twig x) (.twig o) U)) =
        C y p (fun U => (4*M*H)*d U+(2*H^2)*f U) := by
      apply chooseTwig_congr_firstSupport
      intro U hU
      rw [h3R x o p y (by simp) (by simp) (by simp) (by simp) U hU]
      ring
    rw [he,hLin]
    unfold Z
    ring
  change CompactTree.run w lower [x,y] (scalarPairTree o p q) (retainedSplitTest q x y B) = 4*(W^2-2*A*H^3)
  rw [run_retained_binary_grouped w lower q (nativeFree_noAtom_of_noAtom μ s hs hμ q hq) o p x y
    hN.xy hN.xo hN.xp hN.yo hN.yp]
  change C x o (fun U => C y p (fun V => B (fork₂ q U V))+a*B (fork₃ q (.twig y) U (.twig p)))+
    C x p (fun U => C y o (fun V => B (fork₂ q V U))+a*B (fork₃ q (.twig y) (.twig o) U))+
    a*(C y o (fun U => B (fork₃ q (.twig x) U (.twig p)))+C y p (fun U => B (fork₃ q (.twig x) (.twig o) U))+
      b*B (fork₄ q (.twig y) (.twig x) (.twig o) (.twig p))) = _
  rw [hFirstL,hFirstR,hLaterL,hLaterR,h4]
  have hLeft : w.left q = A := nativeScalarWeights_left_eq_right μ s q hq
  have hRight : w.right q = A := rfl
  dsimp only [a,b]
  rw [hLeft,hRight]
  dsimp only [Z,Q,J]
  ring

end
end SKSharp.Scalar
