module
public import SX.Short.Statements.TwigOrdered
import KScalarSpineFubini
import KCompactTwigIntegrate
import KSitesScalarMask
import SitesSupport
import HeatCubicWeightRun
import UQExteriorAverage

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar SKSharp.Heat.MarkedNames CompactShape SKUpper
open scoped Classical

noncomputable section

private theorem oneMark_run_bound {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    (hm : w.free.real univ ≤ 1) (lower : ClockLevel) (o x : X) (f : CompactTree X → ℝ)
    (hf : ∀ T, ‖f T‖ ≤ 1) : ‖(CompactTree.twig o).run w lower [x] f‖ ≤ 2 := by
  change ‖CompactTree.choose w x lower (.leaf (o ::ₘ 0)) (fun U => f U)‖ ≤ 2
  simp only [CompactTree.choose]
  have h1 : ‖f (.leaf (x ::ₘ (o ::ₘ 0)))‖ ≤ 1 := hf _
  have hs : w.free (Ioc lower 1) ≠ ⊤ := measure_ne_top _ _
  have h2 : ‖∫ q in Ioc lower 1, f (CompactTree.branchAt q x (.leaf (o ::ₘ 0))) ∂w.free‖ ≤ 1 := by
    have hc := norm_setIntegral_le_of_norm_le_const (μ := w.free) (s := Ioc lower 1) (C := 1)
      (f := fun q => f (CompactTree.branchAt q x (.leaf (o ::ₘ 0))))
      (lt_top_iff_ne_top.mpr hs) (fun q _ => hf _)
    have hmono : w.free.real (Ioc lower 1) ≤ 1 :=
      (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans hm
    exact hc.trans (by rw [one_mul]; exact hmono)
  exact (norm_sub_le _ _).trans (by linarith)

private theorem compactTransition_integral (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (F : ℝ → ℝ) (x : ℝ) :
    compactTransition β μ a b F x = ∫ W, F (parisiPhysicalRestartEndpoint β μ a (max a b) (le_max_left _ _) (x, W))
      ∂canonicalWienerMeasure := by
  unfold compactTransition scalarTransitionExpectation
  rfl

private theorem compactTransition_max_right (β : ℝ) (μ : Paper.ParisiMeasure) (a b : Paper.Overlap)
    (F : ℝ → ℝ) (x : ℝ) : compactTransition β μ a (max a b) F x = compactTransition β μ a b F x := by
  unfold compactTransition
  congr 1
  exact max_eq_right (le_max_left a b)

private theorem maskedForest_cons {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (a : Paper.Overlap)
    (keep : X → Bool) (T : CompactTree X) (L : CompactForest X) (y : ℝ) :
    maskedScalarForest β μ a keep (.cons T L) y =
      maskedScalarTree β μ a keep T y * maskedScalarForest β μ a keep L y := by
  simp only [maskedScalarForest, maskedScalarTree, selectForestMarks, scalarForestValue]

private theorem maskedForest_nil {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (a : Paper.Overlap)
    (keep : X → Bool) (y : ℝ) : maskedScalarForest β μ a keep (X := X) .nil y = 1 := by
  simp only [maskedScalarForest, selectForestMarks, scalarForestValue]

private theorem core_second {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (t p' : Paper.Overlap) (C D V W : CompactTree X) (x : ℝ) :
    maskedScalarTree β μ 0 keep (.fork t (.cons C (.cons D (.cons (.fork p' (.cons V (.cons W .nil))) .nil)))) x =
      scalarSpineLift β μ keep 0
        (.fork t (.cons C (.cons D .nil)) (.fork (max t p') (.cons V .nil) .hole .nil) .nil)
        (fun y => maskedScalarTree β μ (max t p') keep W y) x := by
  have h0 : max (0 : Paper.Overlap) t = t := max_eq_right bot_le
  simp only [maskedScalarTree, selectTreeMarks, selectForestMarks, scalarTreeValue, scalarSpineLift, h0,
    maskedScalarForest, scalarForestValue, mul_one]
  simp only [compactTransition_max_right]
  congr 1
  funext y
  ring

private theorem masked_twig_one {X : Type} (γ : ℝ) (μ : Paper.ParisiMeasure) (a : Paper.Overlap)
    (keep : X → Bool) (s : X) (hs : keep s = false) (y : ℝ) :
    maskedScalarTree γ μ a keep (CompactTree.twig s) y = 1 := by
  unfold maskedScalarTree
  rw [selectTwig_of_ignored keep s hs]
  simp [scalarTreeValue]

private theorem masked_retime_treeTest {X : Type} (γ : ℝ) (μ : Paper.ParisiMeasure)
    (a : Paper.Overlap) (keep : X → Bool) (g : ClockLevel → ClockLevel) (hg : Continuous g) :
    TreeTestMeasurable (fun y : ℝ => fun T : CompactTree X =>
      maskedScalarTree γ μ a keep (T.retimeClocks g) y) := by
  intro S
  let _ : BorelSpace (clocks S) := clockBorel S
  let _ : SecondCountableTopology (clocks S) := clockSecondCountable S
  have hm0 := maskedScalarTree_borel γ μ a keep S
  have hg' : Measurable (fun z : ℝ × clocks S => (z.1, mapClocks g S z.2)) :=
    measurable_fst.prodMk ((continuous_mapClocks hg S).measurable.comp measurable_snd)
  simpa only [Function.comp_def, realize_mapClocks_retime] using hm0.comp hg'

private theorem masked_norm_le_one {X : Type} (γ : ℝ) (μ : Paper.ParisiMeasure) (a : Paper.Overlap)
    (keep : X → Bool) (T : CompactTree X) (y : ℝ) : ‖maskedScalarTree γ μ a keep T y‖ ≤ 1 :=
  (scalarTreeValue_control γ μ (selectTreeMarks keep T) a).2 y

private theorem run_param_measurable {X : Type} (w : CompactWeights) [IsFiniteMeasure w.free]
    (hL : Measurable w.left) (hR : Measurable w.right) (lower : ClockLevel) (xs : List X) (k : X)
    (F : ℝ → CompactTree X → ℝ) (hF : TreeTestMeasurable F) :
    Measurable (fun z : ℝ => (CompactTree.twig k).run w lower xs (F z)) := by
  have h := (TreeTestMeasurable.run_each hF w hL hR lower xs) (CompactShape.leaf (k ::ₘ 0))
  exact h.comp (measurable_id.prodMk
    (measurable_const (a := (show (CompactShape.leaf (k ::ₘ 0)).clocks from PUnit.unit))))

private theorem K_step {X : Type} (γ : ℝ) (μ : Paper.ParisiMeasure) (hγ : γ ≠ 0) (keep : X → Bool)
    (g : ClockLevel → ClockLevel) (hg : Continuous g) (w : CompactWeights) [IsFiniteMeasure w.free]
    (hw : w.Bounded 1 1) (hL : Measurable w.left) (hR : Measurable w.right) (lower : ClockLevel)
    (xs : List X) (T : CompactTree X) (a M : Paper.Overlap) (y : ℝ) (Hf : ℝ → ℝ) (hHfm : Measurable Hf)
    (hHf : ∀ z, ‖Hf z‖ ≤ 2) :
    T.run w lower xs (fun V => compactTransition γ μ a M
        (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z * Hf z) y) =
      compactTransition γ μ a M
        (fun z => T.run w lower xs (fun V => maskedScalarTree γ μ M keep (V.retimeClocks g) z) * Hf z) y := by
  have hY : Measurable (fun e : C(Paper.Overlap, ℝ) =>
      parisiPhysicalRestartEndpoint γ μ a (max a M) (le_max_left _ _) (y, e)) :=
    (measurable_parisiPhysicalRestartEndpoint γ hγ μ a (max a M) (le_max_left _ _)).comp
      (measurable_const.prodMk measurable_id)
  have hG : TreeTestMeasurable (fun (z : ℝ) (V : CompactTree X) =>
      maskedScalarTree γ μ M keep (V.retimeClocks g) z) :=
    masked_retime_treeTest γ μ M keep g hg
  have hF : TreeTestMeasurable (fun (e : C(Paper.Overlap, ℝ)) (V : CompactTree X) =>
      Hf (parisiPhysicalRestartEndpoint γ μ a (max a M) (le_max_left _ _) (y, e)) *
        maskedScalarTree γ μ M keep (V.retimeClocks g)
          (parisiPhysicalRestartEndpoint γ μ a (max a M) (le_max_left _ _) (y, e))) := by
    intro S
    exact ((hHfm.comp hY).comp measurable_fst).mul
      ((hG S).comp ((hY.comp measurable_fst).prodMk measurable_snd))
  have hB : ∀ (e : C(Paper.Overlap, ℝ)) (V : CompactTree X),
      ‖Hf (parisiPhysicalRestartEndpoint γ μ a (max a M) (le_max_left _ _) (y, e)) *
        maskedScalarTree γ μ M keep (V.retimeClocks g)
          (parisiPhysicalRestartEndpoint γ μ a (max a M) (le_max_left _ _) (y, e))‖ ≤ 2 := by
    intro e V
    rw [norm_mul]
    exact (mul_le_mul (hHf _) (masked_norm_le_one γ μ M keep _ _) (norm_nonneg _) zero_le_two).trans
      (by norm_num)
  have hL1 : ∀ V : CompactTree X, compactTransition γ μ a M
      (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z * Hf z) y =
      ∫ e, Hf (parisiPhysicalRestartEndpoint γ μ a (max a M) (le_max_left _ _) (y, e)) *
        maskedScalarTree γ μ M keep (V.retimeClocks g)
          (parisiPhysicalRestartEndpoint γ μ a (max a M) (le_max_left _ _) (y, e))
        ∂canonicalWienerMeasure := by
    intro V
    rw [compactTransition_integral]
    congr 1
    funext e
    ring
  have hL2 : T.run w lower xs (fun V => compactTransition γ μ a M
      (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z * Hf z) y) =
      T.run w lower xs (fun V => ∫ e, Hf (parisiPhysicalRestartEndpoint γ μ a (max a M) (le_max_left _ _) (y, e)) *
        maskedScalarTree γ μ M keep (V.retimeClocks g)
          (parisiPhysicalRestartEndpoint γ μ a (max a M) (le_max_left _ _) (y, e))
        ∂canonicalWienerMeasure) := by
    congr 1
    funext V
    exact hL1 V
  rw [hL2, CompactTree.run_integral_bounded canonicalWienerMeasure w hw (by norm_num : (0:ℝ) ≤ 2) hL hR
    lower xs T _ hF hB, compactTransition_integral]
  congr 1
  funext e
  rw [CompactTree.run_mulConst]
  ring

private theorem K1_treeTest {X : Type} (γ : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (g : ClockLevel → ClockLevel) (hg : Continuous g) (a M : Paper.Overlap)
    {E : Type} [MeasurableSpace E] (Y : E → ℝ) (c : E → ℝ) (Hf : ℝ → ℝ)
    (hY : Measurable Y) (hc : Measurable c) (hHfm : Measurable Hf) :
    TreeTestMeasurable (fun (e : E) (V : CompactTree X) =>
      c e * compactTransition γ μ a M
        (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z * Hf z) (Y e)) := by
  intro S
  let _ : BorelSpace (clocks S) := clockBorel S
  let _ : SecondCountableTopology (clocks S) := clockSecondCountable S
  have hm := masked_retime_treeTest γ μ M keep g hg S
  have hF : Measurable (Function.uncurry (fun (x : clocks S) (z : ℝ) =>
      maskedScalarTree γ μ M keep ((CompactShape.realize S x).retimeClocks g) z * Hf z)) :=
    (hm.comp measurable_swap).mul (hHfm.comp measurable_snd)
  have hCT := measurable_compactTransition_family (Z := clocks S) γ μ a M
    (fun (x : clocks S) (z : ℝ) => maskedScalarTree γ μ M keep ((CompactShape.realize S x).retimeClocks g) z * Hf z) hF
  exact (hc.comp measurable_fst).mul (hCT.comp (measurable_snd.prodMk (hY.comp measurable_fst)))

private theorem compactTransition_measurable (γ : ℝ) (μ : Paper.ParisiMeasure) (a M : Paper.Overlap)
    (F : ℝ → ℝ) (hF : Measurable F) :
    Measurable (fun y : ℝ => compactTransition γ μ a M F y) := by
  have h := measurable_compactTransition_family (Z := Unit) γ μ a M (fun (_ : Unit) => F)
    (hF.comp measurable_snd)
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

private theorem freeAtomless_of (D : Trial) (g : VarianceClockGeometry D)
    (t : VarianceClockMassTransport D) : ∀ q : Level, freeMeasure D {q} = 0 := by
  intro q
  have h := t.2.2.2.2.2.1 (varianceMap D q)
  obtain ⟨e, he⟩ := g.2.2.2.1
  have hc : Continuous (varianceMap D) := (funext he) ▸ e.continuous
  rw [imageFreeMeasure, Measure.map_apply hc.measurable (measurableSet_singleton _)] at h
  convert h using 2
  ext x
  exact ⟨fun hx => congrArg (varianceMap D) hx, fun hx => g.2.2.2.2.1.injective hx⟩

private abbrev Lb := Name (JointName 1)

private def pk (p q : ClockLevel) (s : Bool) (U L R : CompactTree Lb) : CompactTree Lb :=
  .fork q (.cons (if s then CompactTree.twig (.inl (some 0, false)) else U)
    (.cons (if s then U else CompactTree.twig (.inl (some 0, true)))
      (.cons (.fork p (.cons L (.cons R .nil))) .nil)))

private theorem shortTwigTree_eq (q p : Level) (slot : Fin 1) (s : Bool) (U L R : CompactTree Lb) :
    shortTwigTree (fun _ => q) slot s U p L R = pk p q s U L R := by
  have h : slot = 0 := Subsingleton.elim _ _
  subst h
  cases s <;> rfl

private def spn (g : ClockLevel → ClockLevel) (p q : ClockLevel) (s : Bool)
    (U V : CompactTree Lb) : Spine Lb :=
  .fork (g q)
    (.cons (if s then .twig (.inl (some 0, false)) else U.retimeClocks g)
      (.cons (if s then U.retimeClocks g else .twig (.inl (some 0, true))) .nil))
    (.fork (max (g q) (g p)) (.cons (V.retimeClocks g) .nil) .hole .nil) .nil

private theorem pk_spine (γ : ℝ) (μ : Paper.ParisiMeasure) (keep : Lb → Bool)
    (g : ClockLevel → ClockLevel) (p q : ClockLevel) (s : Bool)
    (U V W : CompactTree Lb) (x : ℝ) :
    maskedScalarTree γ μ 0 keep ((pk p q s U V W).retimeClocks g) x =
      scalarSpineLift γ μ keep 0 (spn g p q s U V)
        (fun y => maskedScalarTree γ μ (max (g q) (g p)) keep (W.retimeClocks g) y) x := by
  cases s <;>
    simp only [pk, spn, CompactTree.retimeClocks, CompactForest.retimeClocks,
      Bool.false_eq_true, ↓reduceIte] <;>
    exact core_second γ μ keep (g q) (g p) _ _ _ _ x

private theorem V_step (γ : ℝ) (μ : Paper.ParisiMeasure) (keep : Lb → Bool)
    (g : ClockLevel → ClockLevel) (p q : ClockLevel) (s : Bool) (U V : CompactTree Lb)
    (hC : keep (.inl (some 0, false)) = false) (hD : keep (.inl (some 0, true)) = false) (Hf : ℝ → ℝ) :
    scalarSpineLift γ μ keep 0 (spn g p q s U V) Hf 0 =
      ∫ e, maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
        compactTransition γ μ (g q) (max (g q) (g p))
          (fun z => maskedScalarTree γ μ (max (g q) (g p)) keep (V.retimeClocks g) z * Hf z)
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))
        ∂canonicalWienerMeasure := by
  cases s <;>
    simp only [spn, scalarSpineLift, ↓reduceIte, Bool.false_eq_true] <;>
    rw [compactTransition_integral γ μ 0 (g q)] <;>
    congr 1 <;> funext e <;>
    simp only [maskedForest_cons, maskedForest_nil, masked_twig_one, hC, hD, mul_one, one_mul]

private theorem full_identity (γ : ℝ) (μ : Paper.ParisiMeasure) (hγ : γ ≠ 0)
    (keep : Lb → Bool) (g : ClockLevel → ClockLevel) (hg : Continuous g)
    (w : CompactWeights) [IsFiniteMeasure w.free] (hw : w.Bounded 1 1)
    (hL : Measurable w.left) (hR : Measurable w.right) (hm : w.free.real univ ≤ 1)
    (p q : ClockLevel) (s : Bool) (U : CompactTree Lb)
    (kh kk xh xk : Lb) (hC : keep (.inl (some 0, false)) = false)
    (hD : keep (.inl (some 0, true)) = false) :
    (CompactTree.twig kh).run w p [xh] (fun V => (CompactTree.twig kk).run w p [xk]
        (fun W => scalarSelected γ μ keep ((pk p q s U V W).retimeClocks g))) =
      ∫ e, maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
          compactTransition γ μ (g q) (max (g q) (g p))
            (fun z => (CompactTree.twig kh).run w p [xh]
                (fun V => maskedScalarTree γ μ (max (g q) (g p)) keep (V.retimeClocks g) z) *
              (CompactTree.twig kk).run w p [xk]
                (fun W => maskedScalarTree γ μ (max (g q) (g p)) keep (W.retimeClocks g) z))
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))
        ∂canonicalWienerMeasure := by
  set M := max (g q) (g p) with hM
  have hHfm : Measurable (fun z : ℝ => (CompactTree.twig kk).run w p [xk]
      (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)) :=
    run_param_measurable w hL hR p [xk] kk (fun z W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)
      (masked_retime_treeTest γ μ M keep g hg)
  have hHf : ∀ z : ℝ, ‖(CompactTree.twig kk).run w p [xk]
      (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)‖ ≤ 2 := fun z =>
    oneMark_run_bound w hm p kk xk _ (fun W => masked_norm_le_one γ μ M keep _ z)
  have hW : ∀ V : CompactTree Lb,
      (CompactTree.twig kk).run w p [xk]
        (fun W => scalarSelected γ μ keep ((pk p q s U V W).retimeClocks g)) =
      scalarSpineLift γ μ keep 0 (spn g p q s U V)
        (fun z => (CompactTree.twig kk).run w p [xk]
          (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)) 0 := by
    intro V
    have key := scalarSpineLift_run γ hγ μ keep 0 (spn g p q s U V)
      w hw zero_le_one hL hR p [xk] (CompactTree.twig kk)
      (fun z W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)
      (masked_retime_treeTest γ μ M keep g hg) (fun z W => masked_norm_le_one γ μ M keep _ z) 0
    refine Eq.trans ?_ key.symm
    congr 1
    funext W
    exact pk_spine γ μ keep g p q s U V W 0
  have hV : ∀ V : CompactTree Lb,
      scalarSpineLift γ μ keep 0 (spn g p q s U V)
        (fun z => (CompactTree.twig kk).run w p [xk]
          (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)) 0 =
      ∫ e, maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
          compactTransition γ μ (g q) M
            (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z * (CompactTree.twig kk).run w p [xk]
              (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z))
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))
        ∂canonicalWienerMeasure := fun V =>
    V_step γ μ keep g p q s U V hC hD _
  have hYe : Measurable (fun e : C(Paper.Overlap, ℝ) =>
      parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) :=
    (measurable_parisiPhysicalRestartEndpoint γ hγ μ 0 (max 0 (g q)) (le_max_left _ _)).comp
      (measurable_const.prodMk measurable_id)
  have hA : Measurable (fun e : C(Paper.Overlap, ℝ) => maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
      (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))) :=
    (scalarTreeValue_control γ μ (selectTreeMarks keep (U.retimeClocks g)) (g q)).1.measurable.comp hYe
  have hF1 : TreeTestMeasurable (fun (e : C(Paper.Overlap, ℝ)) (V : CompactTree Lb) =>
      maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
        compactTransition γ μ (g q) M
          (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z *
            (CompactTree.twig kk).run w p [xk] (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z))
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))) :=
    K1_treeTest γ μ keep g hg (g q) M _ _ _ hYe hA hHfm
  have hK1 : ∀ (V : CompactTree Lb) (y : ℝ),
      ‖compactTransition γ μ (g q) M
        (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z *
          (CompactTree.twig kk).run w p [xk] (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)) y‖
        ≤ 2 := fun V y =>
    compactTransition_bound γ μ (g q) M (B := 2) (fun z => by
      rw [norm_mul]
      exact (mul_le_mul (masked_norm_le_one γ μ M keep _ z) (hHf z) (norm_nonneg _) zero_le_one).trans
        (by norm_num)) y
  have hB1 : ∀ (e : C(Paper.Overlap, ℝ)) (V : CompactTree Lb),
      ‖maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
        compactTransition γ μ (g q) M
          (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z *
            (CompactTree.twig kk).run w p [xk] (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z))
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))‖ ≤ 2 := by
    intro e V
    rw [norm_mul]
    exact (mul_le_mul (masked_norm_le_one γ μ (g q) keep _ _) (hK1 V _) (norm_nonneg _) zero_le_one).trans
      (by norm_num)
  calc (CompactTree.twig kh).run w p [xh] (fun V => (CompactTree.twig kk).run w p [xk]
        (fun W => scalarSelected γ μ keep ((pk p q s U V W).retimeClocks g)))
      = (CompactTree.twig kh).run w p [xh] (fun V => ∫ e, maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
          compactTransition γ μ (g q) M
            (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z *
              (CompactTree.twig kk).run w p [xk] (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z))
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))
          ∂canonicalWienerMeasure) := by
        congr 1
        funext V
        rw [hW V, hV V]
    _ = ∫ e, (CompactTree.twig kh).run w p [xh] (fun V => maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
          compactTransition γ μ (g q) M
            (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z *
              (CompactTree.twig kk).run w p [xk] (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z))
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))) ∂canonicalWienerMeasure := by
        have hRI := CompactTree.run_integral_bounded canonicalWienerMeasure w hw zero_le_two hL hR p [xh]
          (CompactTree.twig kh) _ hF1 hB1
        beta_reduce at hRI
        exact hRI
    _ = ∫ e, maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
          compactTransition γ μ (g q) M
            (fun z => (CompactTree.twig kh).run w p [xh]
                (fun V => maskedScalarTree γ μ M keep (V.retimeClocks g) z) *
              (CompactTree.twig kk).run w p [xk]
                (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z))
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))
        ∂canonicalWienerMeasure := by
        congr 1
        funext e
        rw [CompactTree.run_mulConst, K_step γ μ hγ keep g hg w hw hL hR p [xh] (CompactTree.twig kh) (g q) M
          _ _ hHfm hHf]

private theorem outer_congr {X : Type} (w : CompactWeights) (q : ClockLevel) (c x y : X)
    (F G : CompactTree X → ℝ)
    (h : ∀ U : CompactTree X, U.orderedForks → Sites.Before q U → U.size ≤ 5 →
      U.labels = c ::ₘ x ::ₘ y ::ₘ 0 → F U = G U) :
    (CompactTree.twig c).run w q [x,y] F = (CompactTree.twig c).run w q [x,y] G := by
  let F1 : CompactTree X → ℝ := fun U => if U.orderedForks ∧ Sites.Before q U then F U else G U
  let F2 : CompactTree X → ℝ := fun U => if U.labels = y ::ₘ x ::ₘ c ::ₘ 0 then F1 U else G U
  let F3 : CompactTree X → ℝ := fun U => if U.size ≤ 5 then F2 U else G U
  have s1 : (CompactTree.twig c).run w q [x,y] F = (CompactTree.twig c).run w q [x,y] F1 := by
    simp only [CompactTree.run]
    refine Sites.choice_keep (keep := fun _ => False) (x := x) w (by simp) q
      (CompactTree.twig c) (by exact trivial) _ _ ?_
    intro U hU hB _
    refine Sites.choice_keep (keep := fun _ => False) (x := y) w (by simp) q U hU _ _ ?_
    intro V hV hB' _
    have hb : Sites.Before q V := hB' (hB (by rintro _ _ ⟨⟩))
    simp only [F1, hV, hb, and_self, ite_true]
  have s2 : (CompactTree.twig c).run w q [x,y] F1 = (CompactTree.twig c).run w q [x,y] F2 := by
    apply CompactTree.runTwoTwig_congr_on_labels
    intro T hT
    simp only [F2, hT, ite_true]
  have s3 : (CompactTree.twig c).run w q [x,y] F2 = (CompactTree.twig c).run w q [x,y] F3 := by
    simp only [CompactTree.run]
    apply CompactTree.choose_congr_on_size
    intro U hU
    apply CompactTree.choose_congr_on_size
    intro V hV
    have h1 : (CompactTree.twig c).size = 1 := rfl
    have hv : V.size ≤ 5 := by omega
    simp only [F3, hv, ite_true]
  have s4 : F3 = G := by
    funext U
    simp only [F3, F2, F1]
    split_ifs with h3 h2 h1
    · apply h U h1.1 h1.2 h3
      rw [h2, Multiset.cons_swap y x, Multiset.cons_swap y c, Multiset.cons_swap x c]
    all_goals rfl
  rw [s1, s2, s3, s4]

mutual
  private theorem clockOrd_tree {X : Type} (q : ClockLevel) : (T : CompactTree X) → T.orderedForks →
      (∀ r cs, T = .fork r cs → q ≤ r) →
      CompactShape.clockOrdered q (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2
    | .leaf A, _, _ => by
      simp [CompactShape.shapeOf, CompactShape.clockOrdered]
    | .fork r cs, h, hr => by
      simp only [CompactShape.shapeOf, CompactShape.clockOrdered]
      exact ⟨hr r cs rfl, clockOrd_forest r cs h⟩

  private theorem clockOrd_forest {X : Type} (q : ClockLevel) : (cs : CompactForest X) →
      CompactTree.orderedForest q cs →
      CompactShape.forestClockOrdered q (CompactShape.forestShapeOf cs).1 (CompactShape.forestShapeOf cs).2
    | .nil, _ => by
      simp [CompactShape.forestShapeOf, CompactShape.forestClockOrdered]
    | .cons t ts, h => by
      obtain ⟨h1, h2, h3⟩ := h
      simp only [CompactShape.forestShapeOf, CompactShape.forestClockOrdered]
      exact ⟨clockOrd_tree q t h2 (fun r cs e => (h1 r cs e).le), clockOrd_forest q ts h3⟩
end

private theorem ordered_forward_zero {X : Type} (T : CompactTree X) (h : T.orderedForks) : T.forward 0 :=
  clockOrd_tree 0 T h (fun r _ _ => by simp)

private theorem twig_not_fork {X : Type} (x : X) (r : ClockLevel) (cs : CompactForest X) :
    CompactTree.twig x ≠ CompactTree.fork r cs := fun h => by
  simp [CompactTree.twig] at h

private theorem pk_ordered (p q : ClockLevel) (s : Bool) (U L R : CompactTree Lb)
    (hU : U.orderedForks) (hb : Sites.Before q U) (hqp : q < p)
    (hL : L.orderedForks) (hLp : ∀ r cs, L = .fork r cs → p < r)
    (hR : R.orderedForks) (hRp : ∀ r cs, R = .fork r cs → p < r) :
    (pk p q s U L R).orderedForks := by
  have hb' : ∀ r cs, U = .fork r cs → q < r := hb
  have hP : ∀ r cs, (CompactTree.fork p (.cons L (.cons R .nil)) : CompactTree Lb) = .fork r cs → q < r := by
    intro r cs h
    have := (CompactTree.fork.inj h).1
    rw [← this]
    exact hqp
  have hPo : (CompactTree.fork p (.cons L (.cons R .nil)) : CompactTree Lb).orderedForks :=
    ⟨hLp, hL, hRp, hR, trivial⟩
  cases s
  · exact ⟨hb', hU, fun r cs h => (twig_not_fork _ r cs h).elim, trivial, hP, hPo, trivial⟩
  · exact ⟨fun r cs h => (twig_not_fork _ r cs h).elim, trivial, hb', hU, hP, hPo, trivial⟩

private theorem jointName_cases (o : JointName 1) :
    o = (some 0, false) ∨ o = (some 0, true) ∨ o = (none, false) ∨ o = (none, true) := by
  obtain ⟨a, b⟩ := o
  rcases a with _ | ⟨k⟩
  · rcases b with _ | _ <;> simp
  · have hk : k = 0 := Subsingleton.elim _ _
    subst hk
    rcases b with _ | _ <;> simp

private theorem pk_labels (i j : ℕ) (hij : i ≠ j) (s sw ex ey : Bool) (p q : ClockLevel)
    (U L R : CompactTree Lb)
    (hU : U.labels = (Sum.inl (some 0, s) : Lb) ::ₘ mark i ex ::ₘ mark j ey ::ₘ 0)
    (hL : L.labels = (Sum.inl (none, false) : Lb) ::ₘ
      (if sw then mark j (!ey) else mark i (!ex) : Lb) ::ₘ 0)
    (hR : R.labels = (Sum.inl (none, true) : Lb) ::ₘ
      (if sw then mark i (!ex) else mark j (!ey) : Lb) ::ₘ 0) :
    (pk p q s U L R).labels = (active ({i,j} : Finset ℕ)).val := by
  have hji : j ≠ i := Ne.symm hij
  have key : ∀ a, a ∈ (pk p q s U L R).labels ↔ a ∈ (active ({i,j} : Finset ℕ)).val := by
    intro a
    rcases a with o | ⟨l, c⟩
    · rcases jointName_cases o with rfl | rfl | rfl | rfl <;> cases s <;> cases sw <;>
        simp [pk, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig,
          hU, hL, hR, mark, Finset.mem_val]
    · show _ ↔ mark l c ∈ (active ({i,j} : Finset ℕ)).val
      rw [Finset.mem_val, active_mark]
      cases s <;> cases sw <;>
        simp [pk, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig,
          hU, hL, hR, mark, Finset.mem_insert, Finset.mem_singleton] <;>
        cases c <;> cases ex <;> cases ey <;> by_cases hli : l = i <;> by_cases hlj : l = j <;>
        simp_all
  have nd : (pk p q s U L R).labels.Nodup := by
    cases s <;> cases sw <;> cases ex <;> cases ey <;>
      simp [pk, CompactTree.labels, CompactTree.forestLabels, CompactTree.twig,
        hU, hL, hR, mark, Multiset.nodup_cons, hij, hji]
  exact (Multiset.Nodup.ext nd (active ({i,j} : Finset ℕ)).nodup).2 key

private theorem arm_facts (p : ClockLevel) (o x : Lb) (V : CompactTree Lb)
    (hV : V = CompactTree.leaf (x ::ₘ o ::ₘ 0) ∨
      ∃ r : ClockLevel, p < r ∧ V = CompactTree.branchAt r x (CompactTree.twig o)) :
    V.labels = o ::ₘ x ::ₘ 0 ∧ V.orderedForks ∧ ∀ r cs, V = .fork r cs → p < r := by
  rcases hV with rfl | ⟨r, hr, rfl⟩
  · refine ⟨?_, trivial, ?_⟩
    · simp only [CompactTree.labels]
      exact Multiset.cons_swap _ _ _
    · intro r cs h
      cases h
  · refine ⟨?_, ?_, ?_⟩
    · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.labels, CompactTree.forestLabels]
    · simp [CompactTree.branchAt, CompactTree.twig, CompactTree.orderedForks,
        CompactTree.orderedForest]
    · intro r' cs h
      cases h
      exact hr

private theorem m_eq {f : Twig.Fixed} (b : Twig.Band f) (e : Twig.Arm 1) (p q : Level) (hqp : q < p)
    (U L R : CompactTree Lb)
    (hU : U.orderedForks) (hb : Sites.Before q U) (hl : U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0)
    (hL : L = CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0) ∨
      ∃ r : ClockLevel, p < r ∧ L = CompactTree.branchAt r e.left (CompactTree.twig (Sum.inl (none, false))))
    (hR : R = CompactTree.leaf (e.right ::ₘ Sum.inl (none, true) ::ₘ 0) ∨
      ∃ r : ClockLevel, p < r ∧ R = CompactTree.branchAt r e.right (CompactTree.twig (Sum.inl (none, true)))) :
    b.site.m b.D.profile.val (Sites.pair ((none, false) : JointName 1) (none, true)) true {e.i, e.j}
        (shortTwigTree (fun _ => q) e.slot e.side U p L R) =
      scalarSelected (Real.sqrt (scalarSpeed b.D)) (imageProfile b.D)
        (Sites.siteMask ((none, false) : JointName 1) (none, true) true {e.i, e.j})
        ((pk p q e.side U L R).retimeClocks (varianceMap b.D)) := by
  obtain ⟨hLl, hLo, hLp⟩ := arm_facts p _ _ L hL
  obtain ⟨hRl, hRo, hRp⟩ := arm_facts p _ _ R hR
  have hslot : e.slot = 0 := Subsingleton.elim _ _
  have hl' : U.labels = (Sum.inl (some 0, e.side) : Lb) ::ₘ mark e.i e.ex ::ₘ mark e.j e.ey ::ₘ 0 := by
    rw [hl]
    simp only [Twig.Arm.old, Twig.Arm.x, Twig.Arm.y, hslot]
  have hlab := pk_labels e.i e.j e.distinct e.side e.swap e.ex e.ey p q U L R hl' hLl hRl
  have hord := pk_ordered p q e.side U L R hU hb hqp hLo hLp hRo hRp
  have hfwd := ordered_forward_zero _ hord
  have hab : ((none, false) : JointName 1) ≠ (none, true) := by decide
  rw [shortTwigTree_eq, Sites.m_pair_selected b.site b.D.profile.val _ _ hab true
    (Finset.Subset.refl _) _ hfwd hlab]
  have h1 : b.site.levelClock = varianceMap b.D :=
    CompactRow.ofTrial_levelClock b.D b.hr b.ht b.hc
  have h2 : b.site.scalarRate = scalarSpeed b.D :=
    CompactRow.ofTrial_scalarRate b.D b.hr b.hN b.ht b.hc
  rw [h1, h2]
  rfl

set_option maxHeartbeats 1000000 in
public theorem TwigFull : SKSharp.Twig.FullStatement := by
  intro scalar f b e z hq
  have clock : VarianceClockGeometry b.D := b.geometry.2.1
  have mass : VarianceClockMassTransport b.D := b.geometry.2.2.1
  have hγ : Real.sqrt (scalarSpeed b.D) ≠ 0 := (Real.sqrt_pos.mpr clock.2.2.1).ne'
  have hatom := freeAtomless_of b.D clock mass
  have : IsFiniteMeasure (freeMeasure b.D) := parisiFreeMeasure_finite b.D.profile.val b.D.s
  have hm0 : b.D.s + (freeMeasure b.D).real univ ≤ 1 := (Sites.freeMass b.D).le
  have hm1 : (freeMeasure b.D).real univ ≤ 1 := by linarith [b.D.floorRange.1]
  have hg : Continuous (varianceMap b.D) := (CompactRow.trialVarianceClock_properties b.D b.hc).1
  have hw : (CompactWeights.ofFree b.D.s (freeMeasure b.D)).Bounded 1 1 :=
    CompactTree.bounded_one _ (CompactWeights.ofFree_cdf_eq b.D.s (freeMeasure b.D) hatom) hm1
      (CompactWeights.ofFree_cdf_range b.D.s (freeMeasure b.D) b.D.floorRange.1.le hm0)
  have hL : Measurable (CompactWeights.ofFree b.D.s (freeMeasure b.D)).left :=
    CompactWeights.ofFree_left_measurable b.D.s (freeMeasure b.D)
  have hR : Measurable (CompactWeights.ofFree b.D.s (freeMeasure b.D)).right :=
    CompactWeights.ofFree_right_measurable b.D.s (freeMeasure b.D)
  have hIF : IsFiniteMeasure (CompactWeights.ofFree b.D.s (freeMeasure b.D)).free :=
    inferInstanceAs (IsFiniteMeasure (freeMeasure b.D))
  set keep : Lb → Bool := Sites.siteMask ((none, false) : JointName 1) (none, true) true {e.i, e.j}
    with hkeep
  have hCs : keep (.inl (some 0, false)) = false := by
    simp [hkeep, Sites.siteMask, Sites.siteMarkMask, keepPair]
  have hDs : keep (.inl (some 0, true)) = false := by
    simp [hkeep, Sites.siteMask, Sites.siteMarkMask, keepPair]
  have hOld : keep e.old = false := by
    simp [hkeep, Sites.siteMask, Sites.siteMarkMask, keepPair, Twig.Arm.old]
  have hX : keep e.x = true := by
    simp [hkeep, Sites.siteMask, Sites.siteMarkMask, keepPair, Twig.Arm.x, mark]
  have hY : keep e.y = true := by
    simp [hkeep, Sites.siteMask, Sites.siteMarkMask, keepPair, Twig.Arm.y, mark]
  set γ := Real.sqrt (scalarSpeed b.D) with hγdef
  set μ := imageProfile b.D with hμdef
  set g := varianceMap b.D with hgdef
  set w := CompactWeights.ofFree b.D.s (freeMeasure b.D) with hwdef

  have hcong : Twig.exterior b.D z.2 e (Twig.full b e z) =
      (CompactTree.twig e.old).run w z.2 [e.x, e.y] (fun U =>
        (CompactTree.twig (Sum.inl ((none, false) : JointName 1))).run w z.1 [e.left] (fun V =>
          (CompactTree.twig (Sum.inl ((none, true) : JointName 1))).run w z.1 [e.right] (fun W =>
            scalarSelected γ μ keep ((pk z.1 z.2 e.side U V W).retimeClocks g)))) := by
    unfold Twig.exterior
    apply outer_congr
    intro U ho hb _ hl
    unfold Twig.full
    simp only [CompactTree.run]
    have inner : ∀ L, (L = CompactTree.leaf (e.left ::ₘ Sum.inl (none, false) ::ₘ 0) ∨
        ∃ r : ClockLevel, z.1 < r ∧
          L = CompactTree.branchAt r e.left (CompactTree.twig (Sum.inl (none, false)))) →
        CompactTree.choose w e.right z.1 (CompactTree.twig (Sum.inl ((none, true) : JointName 1)))
          (fun R => b.site.m b.D.profile.val (Sites.pair ((none, false) : JointName 1) (none, true)) true
            {e.i, e.j} (shortTwigTree (fun _ => z.2) e.slot e.side U z.1 L R)) =
        CompactTree.choose w e.right z.1 (CompactTree.twig (Sum.inl ((none, true) : JointName 1)))
          (fun R => scalarSelected γ μ keep ((pk z.1 z.2 e.side U L R).retimeClocks g)) := by
      intro L hL
      apply CompactTree.chooseTwig_congr
      · exact m_eq b e z.1 z.2 hq U L _ ho hb hl hL (Or.inl rfl)
      · intro r hr
        exact m_eq b e z.1 z.2 hq U L _ ho hb hl hL (Or.inr ⟨r, hr.1, rfl⟩)
    apply CompactTree.chooseTwig_congr
    · exact inner _ (Or.inl rfl)
    · intro r hr
      exact inner _ (Or.inr ⟨r, hr.1, rfl⟩)
  rw [hcong]
  set M := max (g z.2) (g z.1) with hMdef
  set Ye : C(Paper.Overlap, ℝ) → ℝ := fun e =>
    parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g z.2)) (le_max_left _ _) (0, e) with hYedef
  set Hh : ℝ → ℝ := fun y => (CompactTree.twig (Sum.inl ((none, false) : JointName 1))).run w z.1 [e.left]
    (fun V => maskedScalarTree γ μ M keep (V.retimeClocks g) y) with hHhdef
  set Hk : ℝ → ℝ := fun y => (CompactTree.twig (Sum.inl ((none, true) : JointName 1))).run w z.1 [e.right]
    (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) y) with hHkdef
  set K : ℝ → ℝ := fun y => compactTransition γ μ (g z.2) M (fun y' => Hh y' * Hk y') y with hKdef
  set A : CompactTree Lb → ℝ → ℝ := fun U y => maskedScalarTree γ μ (g z.2) keep (U.retimeClocks g) y
    with hAdef
  have hHhb : ∀ y, ‖Hh y‖ ≤ 2 := fun y =>
    oneMark_run_bound w hm1 z.1 _ _ _ (fun V => masked_norm_le_one γ μ M keep _ y)
  have hHkb : ∀ y, ‖Hk y‖ ≤ 2 := fun y =>
    oneMark_run_bound w hm1 z.1 _ _ _ (fun W => masked_norm_le_one γ μ M keep _ y)
  have hHhm : Measurable Hh :=
    run_param_measurable w hL hR z.1 [e.left] _
      (fun y V => maskedScalarTree γ μ M keep (V.retimeClocks g) y) (masked_retime_treeTest γ μ M keep g hg)
  have hHkm : Measurable Hk :=
    run_param_measurable w hL hR z.1 [e.right] _
      (fun y W => maskedScalarTree γ μ M keep (W.retimeClocks g) y) (masked_retime_treeTest γ μ M keep g hg)
  have hK4 : ∀ y, ‖K y‖ ≤ 4 := fun y =>
    compactTransition_bound γ μ (g z.2) M (B := 4) (fun y' => by
      rw [norm_mul]
      exact (mul_le_mul (hHhb y') (hHkb y') (norm_nonneg _) zero_le_two).trans (by norm_num)) y
  have hKm : Measurable K :=
    compactTransition_measurable γ μ (g z.2) M (fun y' => Hh y' * Hk y') (hHhm.mul hHkm)
  have hYm : Measurable Ye :=
    (measurable_parisiPhysicalRestartEndpoint γ hγ μ 0 (max 0 (g z.2)) (le_max_left _ _)).comp
      (measurable_const.prodMk measurable_id)
  have hfull : ∀ U : CompactTree Lb,
      (CompactTree.twig (Sum.inl ((none, false) : JointName 1))).run w z.1 [e.left] (fun V =>
          (CompactTree.twig (Sum.inl ((none, true) : JointName 1))).run w z.1 [e.right] (fun W =>
            scalarSelected γ μ keep ((pk z.1 z.2 e.side U V W).retimeClocks g))) =
        ∫ e, A U (Ye e) * K (Ye e) ∂canonicalWienerMeasure := fun U =>
    full_identity γ μ hγ keep g hg w hw hL hR hm1 z.1 z.2 e.side U _ _ _ _ hCs hDs
  have hOuterFun : (fun U : CompactTree Lb =>
      (CompactTree.twig (Sum.inl ((none, false) : JointName 1))).run w z.1 [e.left] (fun V =>
          (CompactTree.twig (Sum.inl ((none, true) : JointName 1))).run w z.1 [e.right] (fun W =>
            scalarSelected γ μ keep ((pk z.1 z.2 e.side U V W).retimeClocks g)))) =
      (fun U => ∫ e, K (Ye e) * A U (Ye e) ∂canonicalWienerMeasure) := by
    funext U
    rw [hfull U]
    congr 1
    funext e
    ring
  have hFm : TreeTestMeasurable (fun (e : C(Paper.Overlap, ℝ)) (U : CompactTree Lb) =>
      K (Ye e) * A U (Ye e)) := by
    intro S
    have hKe : Measurable (fun e : C(Paper.Overlap, ℝ) => K (Ye e)) := hKm.comp hYm
    have hAm : Measurable (fun p : C(Paper.Overlap, ℝ) × clocks S =>
        maskedScalarTree γ μ (g z.2) keep ((CompactShape.realize S p.2).retimeClocks g) (Ye p.1)) :=
      (masked_retime_treeTest γ μ (g z.2) keep g hg S).comp ((hYm.comp measurable_fst).prodMk measurable_snd)
    exact (hKe.comp measurable_fst).mul hAm
  have hBm : ∀ (e : C(Paper.Overlap, ℝ)) (U : CompactTree Lb), ‖K (Ye e) * A U (Ye e)‖ ≤ 4 := by
    intro e U
    rw [norm_mul]
    exact (mul_le_mul (hK4 _) (masked_norm_le_one γ μ (g z.2) keep _ _) (norm_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hOuter : (CompactTree.twig e.old).run w z.2 [e.x, e.y] (fun U =>
        (CompactTree.twig (Sum.inl ((none, false) : JointName 1))).run w z.1 [e.left] (fun V =>
          (CompactTree.twig (Sum.inl ((none, true) : JointName 1))).run w z.1 [e.right] (fun W =>
            scalarSelected γ μ keep ((pk z.1 z.2 e.side U V W).retimeClocks g)))) =
      ∫ e', K (Ye e') * (CompactTree.twig e.old).run w z.2 [e.x, e.y] (fun U => A U (Ye e'))
        ∂canonicalWienerMeasure := by
    rw [hOuterFun]
    have hRI := CompactTree.run_integral_bounded canonicalWienerMeasure w hw (C := 4)
      (by norm_num) hL hR z.2 [e.x, e.y] (CompactTree.twig e.old)
      (fun e' U => K (Ye e') * A U (Ye e')) hFm hBm
    beta_reduce at hRI
    rw [hRI]
    congr 1
    funext e'
    rw [CompactTree.run_mulConst]
  have hS : ∀ y : ℝ, (CompactTree.twig e.old).run w z.2 [e.x, e.y] (fun U => A U y) ∈
      Icc 0 (cdf b.D z.2) := fun y =>
    (scalar Lb b.D clock mass z.2 keep e.old e.x e.y hOld hX hY y).2
  have hbd : ∀ e' : C(Paper.Overlap, ℝ),
      ‖K (Ye e') * (CompactTree.twig e.old).run w z.2 [e.x, e.y] (fun U => A U (Ye e'))‖ ≤
        4 * cdf b.D z.2 := by
    intro e'
    rw [norm_mul]
    have h1 : ‖(CompactTree.twig e.old).run w z.2 [e.x, e.y] (fun U => A U (Ye e'))‖ ≤ cdf b.D z.2 := by
      obtain ⟨h0, h1⟩ := hS (Ye e')
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1
    exact mul_le_mul (hK4 _) h1 (norm_nonneg _) (by norm_num)
  rw [hOuter]
  have hint := norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (Filter.Eventually.of_forall hbd)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hint
  exact hint

end

end SKSharp.Short.Proofs
