module
public import SX.Long.Statements.ExteriorTwig
public import KScalarSpineFubini
public import UQExteriorAverage

namespace SKSharp.Long.Proofs

open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar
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

private theorem core_first {X : Type} (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (t p' : Paper.Overlap) (C D V W : CompactTree X) (x : ℝ) :
    maskedScalarTree β μ 0 keep (.fork t (.cons C (.cons D (.cons (.fork p' (.cons W (.cons V .nil))) .nil)))) x =
      scalarSpineLift β μ keep 0
        (.fork t (.cons C (.cons D .nil)) (.fork (max t p') .nil .hole (.cons V .nil)) .nil)
        (fun y => maskedScalarTree β μ (max t p') keep W y) x := by
  have h0 : max (0 : Paper.Overlap) t = t := max_eq_right bot_le
  simp only [maskedScalarTree, selectTreeMarks, selectForestMarks, scalarTreeValue, scalarSpineLift, h0,
    maskedScalarForest, scalarForestValue, mul_one, one_mul]
  simp only [compactTransition_max_right]
  congr 1
  funext y
  ring

end

end SKSharp.Long.Proofs

namespace SKSharp.Long.Proofs
noncomputable section
open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar
open scoped Classical

private theorem pack_spine (γ : ℝ) (μ : Paper.ParisiMeasure) (keep : SKSharp.LongTwig.X → Bool)
    (g : ClockLevel → ClockLevel) (p q : ClockLevel) (u : SKSharp.LongTwig.Choice)
    (U V W : CompactTree SKSharp.LongTwig.X) (x : ℝ) :
    maskedScalarTree γ μ 0 keep ((SKSharp.LongTwig.pack p q u U V W).retimeClocks g) x =
      scalarSpineLift γ μ keep 0
        (.fork (g q)
          (.cons (if u.1 then .twig (.inl (SKSharp.LongTwig.side false)) else U.retimeClocks g)
            (.cons (if u.1 then U.retimeClocks g else .twig (.inl (SKSharp.LongTwig.side true))) .nil))
          (if u.2.1 then .fork (max (g q) (g p)) .nil .hole (.cons (V.retimeClocks g) .nil)
            else .fork (max (g q) (g p)) (.cons (V.retimeClocks g) .nil) .hole .nil) .nil)
        (fun y => maskedScalarTree γ μ (max (g q) (g p)) keep (W.retimeClocks g) y) x := by
  rcases u with ⟨c, h, e, f⟩
  cases c <;> cases h <;>
    simp only [SKSharp.LongTwig.pack, CompactTree.retimeClocks, CompactForest.retimeClocks,
      Bool.false_eq_true, ↓reduceIte] <;>
    first
    | exact core_second γ μ keep (g q) (g p) _ _ _ _ x
    | exact core_first γ μ keep (g q) (g p) _ _ _ _ x

end
end SKSharp.Long.Proofs

namespace SKSharp.Long.Proofs
noncomputable section
open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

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

private def arm_spine {X : Type} (g : ClockLevel → ClockLevel) (p q : ClockLevel) (c h : Bool)
    (U V : CompactTree X) (twigC twigD : X) : Spine X :=
  .fork (g q)
    (.cons (if c then .twig twigC else U.retimeClocks g)
      (.cons (if c then U.retimeClocks g else .twig twigD) .nil))
    (if h then .fork (max (g q) (g p)) .nil .hole (.cons (V.retimeClocks g) .nil)
      else .fork (max (g q) (g p)) (.cons (V.retimeClocks g) .nil) .hole .nil) .nil

end
end SKSharp.Long.Proofs

namespace SKSharp.Long.Proofs
noncomputable section
open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

private theorem V_step {X : Type} (γ : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (g : ClockLevel → ClockLevel) (p q : ClockLevel) (c h : Bool) (U V : CompactTree X)
    (twigC twigD : X) (hC : keep twigC = false) (hD : keep twigD = false) (Hf : ℝ → ℝ) :
    scalarSpineLift γ μ keep 0 (arm_spine g p q c h U V twigC twigD) Hf 0 =
      ∫ e, maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
        compactTransition γ μ (g q) (max (g q) (g p))
          (fun z => maskedScalarTree γ μ (max (g q) (g p)) keep (V.retimeClocks g) z * Hf z)
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))
        ∂canonicalWienerMeasure := by
  cases c <;> cases h <;>
    simp only [arm_spine, scalarSpineLift, ↓reduceIte, Bool.false_eq_true] <;>
    rw [compactTransition_integral γ μ 0 (g q)] <;>
    congr 1 <;> funext e <;>
    simp only [maskedForest_cons, maskedForest_nil, masked_twig_one, hC, hD, mul_one, one_mul] <;>
    first | rfl | (congr 2; (try funext z); ring)

end
end SKSharp.Long.Proofs

namespace SKSharp.Long.Proofs
noncomputable section
open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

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

end
end SKSharp.Long.Proofs

namespace SKSharp.Long.Proofs
noncomputable section
open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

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

end
end SKSharp.Long.Proofs

namespace SKSharp.Long.Proofs
noncomputable section
open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape
open scoped Classical

private theorem full_identity (γ : ℝ) (μ : Paper.ParisiMeasure) (hγ : γ ≠ 0)
    (keep : SKSharp.LongTwig.X → Bool) (g : ClockLevel → ClockLevel) (hg : Continuous g)
    (w : CompactWeights) [IsFiniteMeasure w.free] (hw : w.Bounded 1 1)
    (hL : Measurable w.left) (hR : Measurable w.right) (hm : w.free.real univ ≤ 1)
    (p q : ClockLevel) (u : SKSharp.LongTwig.Choice) (U : CompactTree SKSharp.LongTwig.X)
    (kh kk xh xk : SKSharp.LongTwig.X) (hC : keep (.inl (SKSharp.LongTwig.side false)) = false)
    (hD : keep (.inl (SKSharp.LongTwig.side true)) = false) :
    (CompactTree.twig kh).run w p [xh] (fun V => (CompactTree.twig kk).run w p [xk]
        (fun W => scalarSelected γ μ keep ((SKSharp.LongTwig.pack p q u U V W).retimeClocks g))) =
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
  have hW : ∀ V : CompactTree SKSharp.LongTwig.X,
      (CompactTree.twig kk).run w p [xk]
        (fun W => scalarSelected γ μ keep ((SKSharp.LongTwig.pack p q u U V W).retimeClocks g)) =
      scalarSpineLift γ μ keep 0 (arm_spine g p q u.1 u.2.1 U V
          (.inl (SKSharp.LongTwig.side false)) (.inl (SKSharp.LongTwig.side true)))
        (fun z => (CompactTree.twig kk).run w p [xk]
          (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)) 0 := by
    intro V
    have key := scalarSpineLift_run γ hγ μ keep 0
      (arm_spine g p q u.1 u.2.1 U V (.inl (SKSharp.LongTwig.side false)) (.inl (SKSharp.LongTwig.side true)))
      w hw zero_le_one hL hR p [xk] (CompactTree.twig kk)
      (fun z W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)
      (masked_retime_treeTest γ μ M keep g hg) (fun z W => masked_norm_le_one γ μ M keep _ z) 0
    refine Eq.trans ?_ key.symm
    congr 1
    funext W
    exact pack_spine γ μ keep g p q u U V W 0
  have hV : ∀ V : CompactTree SKSharp.LongTwig.X,
      scalarSpineLift γ μ keep 0 (arm_spine g p q u.1 u.2.1 U V
          (.inl (SKSharp.LongTwig.side false)) (.inl (SKSharp.LongTwig.side true)))
        (fun z => (CompactTree.twig kk).run w p [xk]
          (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)) 0 =
      ∫ e, maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
          compactTransition γ μ (g q) M
            (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z * (CompactTree.twig kk).run w p [xk]
              (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z))
            (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))
        ∂canonicalWienerMeasure := fun V =>
    V_step γ μ keep g p q u.1 u.2.1 U V _ _ hC hD _
  have hYe : Measurable (fun e : C(Paper.Overlap, ℝ) =>
      parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) :=
    (measurable_parisiPhysicalRestartEndpoint γ hγ μ 0 (max 0 (g q)) (le_max_left _ _)).comp
      (measurable_const.prodMk measurable_id)
  have hA : Measurable (fun e : C(Paper.Overlap, ℝ) => maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
      (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))) :=
    (scalarTreeValue_control γ μ (selectTreeMarks keep (U.retimeClocks g)) (g q)).1.measurable.comp hYe
  have hF1 : TreeTestMeasurable (fun (e : C(Paper.Overlap, ℝ)) (V : CompactTree SKSharp.LongTwig.X) =>
      maskedScalarTree γ μ (g q) keep (U.retimeClocks g)
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e)) *
        compactTransition γ μ (g q) M
          (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z *
            (CompactTree.twig kk).run w p [xk] (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z))
          (parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g q)) (le_max_left _ _) (0, e))) :=
    K1_treeTest γ μ keep g hg (g q) M _ _ _ hYe hA hHfm
  have hK1 : ∀ (V : CompactTree SKSharp.LongTwig.X) (y : ℝ),
      ‖compactTransition γ μ (g q) M
        (fun z => maskedScalarTree γ μ M keep (V.retimeClocks g) z *
          (CompactTree.twig kk).run w p [xk] (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) z)) y‖
        ≤ 2 := fun V y =>
    compactTransition_bound γ μ (g q) M (B := 2) (fun z => by
      rw [norm_mul]
      exact (mul_le_mul (masked_norm_le_one γ μ M keep _ z) (hHf z) (norm_nonneg _) zero_le_one).trans
        (by norm_num)) y
  have hB1 : ∀ (e : C(Paper.Overlap, ℝ)) (V : CompactTree SKSharp.LongTwig.X),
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
        (fun W => scalarSelected γ μ keep ((SKSharp.LongTwig.pack p q u U V W).retimeClocks g)))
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

end
end SKSharp.Long.Proofs

namespace SKSharp.Long.Proofs
noncomputable section
open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape UpperFlank SKUpper SKSharp.Long.Exterior
open Heat Heat.Sites LongTwig
open scoped Classical

private theorem inc_bound {X : Type} (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) {q p b : Level}
    (hqp : q ≤ p) (old x y : X) {G : Sample D × Configuration D.N → ℝ} (hG : Measurable G) {L : ℝ}
    (hL : 0 ≤ L) (hGb : ∀ z, |G z| ≤ L) (U : CompactTree X) :
    |sameChildPhysical D q p b old x y G U| ≤
      |L*(4*physicalThermalSquare D q)| + |frozenExteriorPayoff D q p b G| := by
  unfold sameChildPhysical
  split_ifs with hU
  · let A := shapeOf U
    have hA : shapeLabels A.1 = U.labels := by rw [← labels_realize A.1 A.2, realize_shapeOf]
    have hx : (shapeLabels A.1).count x = 1 := hA ▸ hU.2.2.1
    have hy : (shapeLabels A.1).count y = 1 := hA ▸ hU.2.2.2
    exact (rawExteriorPayoff_thermal D hN hρ hqp A.1 (CompactShape.clip q A.1 A.2)
      (clip_ordered q A.1 A.2) old x y hx hy hG hL hGb).trans
        ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  · exact le_add_of_nonneg_left (abs_nonneg _)

private theorem mask_side (f : Panel) (c : Bool) :
    mask f (.inl (side c)) = false := by
  unfold mask
  simp [siteMask, keepPair, siteMarkMask, a, b, side, current]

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

end
end SKSharp.Long.Proofs

namespace SKSharp.Long.Proofs
noncomputable section
open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKSharp.Heat SKSharp.Scalar CompactShape UpperFlank SKUpper SKSharp.Long.Exterior
open Heat Heat.Sites LongTwig
open scoped Classical

private theorem compactTransition_measurable (γ : ℝ) (μ : Paper.ParisiMeasure) (a M : Paper.Overlap)
    (F : ℝ → ℝ) (hF : Measurable F) :
    Measurable (fun y : ℝ => compactTransition γ μ a M F y) := by
  have h := measurable_compactTransition_family (Z := Unit) γ μ a M (fun (_ : Unit) => F)
    (hF.comp measurable_snd)
  exact h.comp ((measurable_const (a := ())).prodMk measurable_id)

set_option maxHeartbeats 1000000 in
public theorem ExteriorTwigAverage : SKSharp.Long.Exterior.TwigAverageStatement := by
  intro d t hD f u z hz hF
  have hH : 0 ≤ d.H := (hD.scale.pos.2.2.1).le
  have hγ : Real.sqrt (scalarSpeed d.D) ≠ 0 := (Real.sqrt_pos.mpr d.geo.clock.2.2.1).ne'
  have hN : 2 ≤ d.D.N := by
    have h1 := d.size
    have h2 := d.hm
    omega
  have hρ : 0 < d.D.ρ := d.ht.1
  have hqp : z.2 ≤ z.1 := hz.1.2.1.le
  have hatom := freeAtomless_of d.D d.geo.clock d.geo.mass
  have : IsFiniteMeasure (freeMeasure d.D) := parisiFreeMeasure_finite d.D.profile.val d.D.s
  have hm0 : d.D.s + (freeMeasure d.D).real univ ≤ 1 := (Sites.freeMass d.D).le
  have hm1 : (freeMeasure d.D).real univ ≤ 1 := by linarith [d.D.floorRange.1]
  have hg : Continuous (varianceMap d.D) := (CompactRow.trialVarianceClock_properties d.D d.hc).1
  have hw : (CompactWeights.ofFree d.D.s (freeMeasure d.D)).Bounded 1 1 :=
    CompactTree.bounded_one _ (CompactWeights.ofFree_cdf_eq d.D.s (freeMeasure d.D) hatom) hm1
      (CompactWeights.ofFree_cdf_range d.D.s (freeMeasure d.D) d.D.floorRange.1.le hm0)
  have hL : Measurable (CompactWeights.ofFree d.D.s (freeMeasure d.D)).left :=
    CompactWeights.ofFree_left_measurable d.D.s (freeMeasure d.D)
  have hR : Measurable (CompactWeights.ofFree d.D.s (freeMeasure d.D)).right :=
    CompactWeights.ofFree_right_measurable d.D.s (freeMeasure d.D)
  have hIF : IsFiniteMeasure (CompactWeights.ofFree d.D.s (freeMeasure d.D)).free :=
    inferInstanceAs (IsFiniteMeasure (freeMeasure d.D))
  have hCs : mask f (.inl (side false)) = false := mask_side f false
  have hDs : mask f (.inl (side true)) = false := mask_side f true
  set γ := Real.sqrt (scalarSpeed d.D) with hγdef
  set μ := imageProfile d.D with hμdef
  set g := varianceMap d.D with hgdef
  set keep := mask f with hkdef
  set w := CompactWeights.ofFree d.D.s (freeMeasure d.D) with hwdef
  set M := max (g z.2) (g z.1) with hMdef
  set Ye : C(Paper.Overlap, ℝ) → ℝ := fun e =>
    parisiPhysicalRestartEndpoint γ μ 0 (max 0 (g z.2)) (le_max_left _ _) (0, e) with hYedef
  set Hh : ℝ → ℝ := fun y => (CompactTree.twig (hName u)).run w z.1 [xMate f u]
    (fun V => maskedScalarTree γ μ M keep (V.retimeClocks g) y) with hHhdef
  set Hk : ℝ → ℝ := fun y => (CompactTree.twig (kName u)).run w z.1 [yMate f u]
    (fun W => maskedScalarTree γ μ M keep (W.retimeClocks g) y) with hHkdef
  set K : ℝ → ℝ := fun y => compactTransition γ μ (g z.2) M (fun y' => Hh y' * Hk y') y with hKdef
  set A : CompactTree SKSharp.LongTwig.X → ℝ → ℝ := fun U y => maskedScalarTree γ μ (g z.2) keep (U.retimeClocks g) y
    with hAdef
  have hHhb : ∀ y, ‖Hh y‖ ≤ 2 := fun y =>
    oneMark_run_bound w hm1 z.1 (hName u) (xMate f u) _ (fun V => masked_norm_le_one γ μ M keep _ y)
  have hHkb : ∀ y, ‖Hk y‖ ≤ 2 := fun y =>
    oneMark_run_bound w hm1 z.1 (kName u) (yMate f u) _ (fun W => masked_norm_le_one γ μ M keep _ y)
  have hHhm : Measurable Hh :=
    run_param_measurable w hL hR z.1 [xMate f u] (hName u)
      (fun y V => maskedScalarTree γ μ M keep (V.retimeClocks g) y) (masked_retime_treeTest γ μ M keep g hg)
  have hHkm : Measurable Hk :=
    run_param_measurable w hL hR z.1 [yMate f u] (kName u)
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
  have hfull : ∀ U : CompactTree SKSharp.LongTwig.X,
      SKSharp.Long.Exterior.full d f u z U = ∫ e, A U (Ye e) * K (Ye e) ∂canonicalWienerMeasure := fun U =>
    full_identity γ μ hγ keep g hg w hw hL hR hm1 z.1 z.2 u U (hName u) (kName u) (xMate f u) (yMate f u)
      hCs hDs
  set G0 := clippedExteriorWeight d.D d.H z.2 with hG0def
  have hG0m : Measurable G0 := clippedExteriorWeight_measurable d.D d.H z.2
  have hG0b : ∀ x, |G0 x| ≤ 2 * d.H := clippedExteriorWeight_bound d.D hH z.2
  set Cinc := |(2 * d.H) * (4 * physicalThermalSquare d.D z.2)| + |frozenExteriorPayoff d.D z.2 z.1 z.2 G0|
    with hCincdef
  have hCinc0 : 0 ≤ Cinc := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hincB : ∀ U : CompactTree SKSharp.LongTwig.X,
      |SKSharp.Long.Exterior.increment d f u z U| ≤ Cinc := fun U =>
    inc_bound d.D hN hρ hqp (cName u) (xName f u) (yName f u) hG0m (by linarith) hG0b U
  have hincM : TreeTestMeasurable (fun (_ : Unit) => SKSharp.Long.Exterior.increment d f u z) :=
    sameChildPhysical_measurable d.D hρ z.2 z.1 z.2 (cName u) (xName f u) (yName f u) hG0m
      (by linarith) hG0b
  have hOuterFun : (fun U : CompactTree SKSharp.LongTwig.X =>
      SKSharp.Long.Exterior.full d f u z U * SKSharp.Long.Exterior.increment d f u z U) =
      (fun U => ∫ e, K (Ye e) * (SKSharp.Long.Exterior.increment d f u z U * A U (Ye e))
        ∂canonicalWienerMeasure) := by
    funext U
    rw [hfull U, ← integral_mul_const]
    congr 1
    funext e
    ring
  have hFm : TreeTestMeasurable (fun (e : C(Paper.Overlap, ℝ)) (U : CompactTree SKSharp.LongTwig.X) =>
      K (Ye e) * (SKSharp.Long.Exterior.increment d f u z U * A U (Ye e))) := by
    intro S
    have hKe : Measurable (fun e : C(Paper.Overlap, ℝ) => K (Ye e)) := hKm.comp hYm
    have hI : Measurable (fun p : C(Paper.Overlap, ℝ) × clocks S =>
        SKSharp.Long.Exterior.increment d f u z (CompactShape.realize S p.2)) :=
      (hincM S).comp ((measurable_const (a := ())).prodMk measurable_snd)
    have hAm : Measurable (fun p : C(Paper.Overlap, ℝ) × clocks S =>
        maskedScalarTree γ μ (g z.2) keep ((CompactShape.realize S p.2).retimeClocks g) (Ye p.1)) :=
      (masked_retime_treeTest γ μ (g z.2) keep g hg S).comp ((hYm.comp measurable_fst).prodMk measurable_snd)
    exact (hKe.comp measurable_fst).mul (hI.mul hAm)
  have hBm : ∀ (e : C(Paper.Overlap, ℝ)) (U : CompactTree SKSharp.LongTwig.X),
      ‖K (Ye e) * (SKSharp.Long.Exterior.increment d f u z U * A U (Ye e))‖ ≤ 4 * Cinc := by
    intro e U
    rw [norm_mul]
    have h2 : ‖SKSharp.Long.Exterior.increment d f u z U * A U (Ye e)‖ ≤ Cinc := by
      rw [norm_mul]
      calc ‖SKSharp.Long.Exterior.increment d f u z U‖ * ‖A U (Ye e)‖ ≤ Cinc * 1 :=
            mul_le_mul (by rw [Real.norm_eq_abs]; exact hincB U)
              (masked_norm_le_one γ μ (g z.2) keep _ _) (norm_nonneg _) hCinc0
        _ = Cinc := mul_one _
    exact mul_le_mul (hK4 _) h2 (norm_nonneg _) (by norm_num)
  have hOuter : SKSharp.Long.Exterior.outerRun d f u z.2
      (fun U => SKSharp.Long.Exterior.full d f u z U * SKSharp.Long.Exterior.increment d f u z U) =
      ∫ e, K (Ye e) * SKSharp.Long.Exterior.outerRun d f u z.2
        (fun U => SKSharp.Long.Exterior.increment d f u z U * A U (Ye e)) ∂canonicalWienerMeasure := by
    rw [hOuterFun]
    have hRI := CompactTree.run_integral_bounded canonicalWienerMeasure w hw (C := 4 * Cinc)
      (by linarith) hL hR z.2 [xName f u, yName f u] (CompactTree.twig (cName u))
      (fun e U => K (Ye e) * (SKSharp.Long.Exterior.increment d f u z U * A U (Ye e))) hFm hBm
    beta_reduce at hRI
    unfold SKSharp.Long.Exterior.outerRun
    rw [hRI]
    congr 1
    funext e
    rw [CompactTree.run_mulConst]
  have hbd : ∀ e : C(Paper.Overlap, ℝ), ‖K (Ye e) * SKSharp.Long.Exterior.outerRun d f u z.2
      (fun U => SKSharp.Long.Exterior.increment d f u z U * A U (Ye e))‖ ≤
      4 * SKSharp.Long.Exterior.twigCap d z := by
    intro e
    rw [norm_mul]
    calc ‖K (Ye e)‖ * ‖SKSharp.Long.Exterior.outerRun d f u z.2
          (fun U => SKSharp.Long.Exterior.increment d f u z U * A U (Ye e))‖
        ≤ 4 * ‖SKSharp.Long.Exterior.outerRun d f u z.2
          (fun U => SKSharp.Long.Exterior.increment d f u z U * A U (Ye e))‖ :=
          mul_le_mul_of_nonneg_right (hK4 _) (norm_nonneg _)
      _ ≤ 4 * SKSharp.Long.Exterior.twigCap d z :=
          mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact hF (Ye e)) (by norm_num)
  show |SKSharp.Long.Exterior.outerRun d f u z.2
      (fun U => SKSharp.Long.Exterior.full d f u z U * SKSharp.Long.Exterior.increment d f u z U)| ≤
      4 * SKSharp.Long.Exterior.twigCap d z
  rw [hOuter]
  have hint := norm_integral_le_of_norm_le_const (μ := canonicalWienerMeasure) (Filter.Eventually.of_forall hbd)
  rw [probReal_univ, mul_one, Real.norm_eq_abs] at hint
  exact hint

end
end SKSharp.Long.Proofs
