module
public import KScalarMaskCross
public import Spine

@[expose] public section

open MeasureTheory Set Filter Paper FRSB FourPapersCommon QuantitativePaper QuantitativeFollowup SKSharp.Heat
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

variable {X : Type}

def scalarSpineOrdered : ClockLevel → Spine X → Prop
  | _, .hole => True
  | a, .fork q _ S _ => a ≤ q ∧ scalarSpineOrdered q S

def scalarSpineLift (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) :
    ClockLevel → Spine X → (ℝ → ℝ) → ℝ → ℝ
  | _, .hole, f, x => f x
  | a, .fork q L S R, f, x =>
    compactTransition β μ a q (fun y =>
      maskedScalarForest β μ q keep L y*scalarSpineLift β μ keep q S f y*
        maskedScalarForest β μ q keep R y) x

theorem maskedScalarForest_append (β : ℝ) (μ : Paper.ParisiMeasure) (q : ClockLevel)
    (keep : X → Bool) (L R : CompactForest X) (x : ℝ) :
    maskedScalarForest β μ q keep (L.append R) x =
      maskedScalarForest β μ q keep L x*maskedScalarForest β μ q keep R x := by
  induction L using CompactForest.rec (motive_1 := fun _ => True) with
  | leaf => trivial
  | fork => trivial
  | nil => simp only [CompactForest.append,maskedScalarForest,selectForestMarks,scalarForestValue,one_mul]
  | cons T ts _ ih =>
    change maskedScalarTree β μ q keep T x*maskedScalarForest β μ q keep (ts.append R) x =
      maskedScalarTree β μ q keep T x*maskedScalarForest β μ q keep ts x*maskedScalarForest β μ q keep R x
    rw [ih,mul_assoc]

theorem scalarSpineLift_plug (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) (hS : scalarSpineOrdered a S) (T : CompactTree X) (x : ℝ) :
    maskedScalarTree β μ a keep (S.plug T) x =
      scalarSpineLift β μ keep a S (maskedScalarTree β μ (S.cut a) keep T) x := by
  induction S generalizing a x with
  | hole => rfl
  | fork q L S R ih =>
    have hq : a ≤ q := hS.1
    simp only [Spine.plug,Spine.cut,scalarSpineLift,maskedScalarTree,selectTreeMarks,scalarTreeValue,max_eq_right hq]
    congr 1
    funext y
    change maskedScalarForest β μ q keep (L.append (.cons (S.plug T) R)) y =
      maskedScalarForest β μ q keep L y *
        scalarSpineLift β μ keep q S (maskedScalarTree β μ (S.cut q) keep T) y * maskedScalarForest β μ q keep R y
    rw [maskedScalarForest_append β μ q keep L]
    change maskedScalarForest β μ q keep L y *
        (maskedScalarTree β μ q keep (S.plug T) y * maskedScalarForest β μ q keep R y) = _
    rw [ih q hS.2,mul_assoc]

theorem scalarSpineLift_bound (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) {F : ℝ → ℝ} {B : ℝ}
    (hB : ∀ y, ‖F y‖ ≤ B) (x : ℝ) : ‖scalarSpineLift β μ keep a S F x‖ ≤ B := by
  induction S generalizing a x with
  | hole => exact hB x
  | fork q L S R ih =>
    simp only [scalarSpineLift]
    apply compactTransition_bound
    intro y
    rw [norm_mul,norm_mul]
    have hL := (scalarForestValue_control β μ (selectForestMarks keep L) q).2 y
    have hR := (scalarForestValue_control β μ (selectForestMarks keep R) q).2 y
    exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hR).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)).trans (ih q y)

theorem continuous_scalarSpineLift_family {Z : Type*} [TopologicalSpace Z] [FirstCountableTopology Z]
    (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool) (a : ClockLevel) (S : Spine X)
    (F : Z → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) {B : ℝ} (hB : ∀ z y, ‖F z y‖ ≤ B) :
    Continuous (fun p : Z×ℝ => scalarSpineLift β μ keep a S (F p.1) p.2) := by
  induction S generalizing a with
  | hole => exact hF
  | fork q L S R ih =>
    let H (p : Z×ℝ) (y : ℝ) := maskedScalarForest β μ q keep L y*
      scalarSpineLift β μ keep q S (F p.1) y*maskedScalarForest β μ q keep R y
    have hL : Continuous (maskedScalarForest β μ q keep L) :=
      (scalarForestValue_control β μ (selectForestMarks keep L) q).1
    have hR : Continuous (maskedScalarForest β μ q keep R) :=
      (scalarForestValue_control β μ (selectForestMarks keep R) q).1
    have hA : Continuous (fun p : (Z×ℝ)×ℝ => (p.1.1,p.2)) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    have hH : Continuous (Function.uncurry H) :=
      (((hL.comp continuous_snd).mul ((ih q).comp hA)).mul (hR.comp continuous_snd))
    have hHb (p : Z×ℝ) (y : ℝ) : ‖H p y‖ ≤ B := by
      unfold H
      rw [norm_mul,norm_mul]
      exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        ((scalarForestValue_control β μ (selectForestMarks keep R) q).2 y)).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            ((scalarForestValue_control β μ (selectForestMarks keep L) q).2 y))).trans
        (scalarSpineLift_bound β μ keep q S (hB p.1) y)
    exact continuous_compactTransition_family (Z := Z×ℝ) β (fun _ => μ) continuous_const
      (fun _ => a) (fun _ => q) continuous_const continuous_const Prod.snd continuous_snd H hH hHb

theorem continuous_scalarSpineLift_field (β : ℝ) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) {F : ℝ → ℝ}
    (hF : Continuous F) {B : ℝ} (hB : ∀ y, ‖F y‖ ≤ B) :
    Continuous (scalarSpineLift β μ keep a S F) :=
  (continuous_scalarSpineLift_family (Z := Unit) β μ keep a S (fun _ => F) (hF.comp continuous_snd)
    (fun _ => hB)).comp ((continuous_const (y := ())).prodMk continuous_id)

set_option maxHeartbeats 800000 in

theorem hasDerivAt_scalarSpineLift (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure) (keep : X → Bool)
    (a : ClockLevel) (S : Spine X) (F D : ℝ → ℝ → ℝ)
    (hF : ∀ t, Continuous (F t)) (hD : ∀ t, Continuous (D t)) {B C : ℝ}
    (hb : ∀ t y, ‖F t y‖ ≤ B) (hd : ∀ t y, ‖D t y‖ ≤ C)
    {l r t : ℝ} (ht : t ∈ Ioo l r)
    (hderiv : ∀ u ∈ Ioo l r, ∀ y, HasDerivAt (fun s => F s y) (D u y) u) (x : ℝ) :
    HasDerivAt (fun s => scalarSpineLift β μ keep a S (F s) x)
      (scalarSpineLift β μ keep a S (D t) x) t := by
  induction S generalizing a t x with
  | hole => exact hderiv t ht x
  | fork p L S R ih =>
    let U := maskedScalarForest β μ p keep L
    let V := maskedScalarForest β μ p keep R
    let Y (W : C(Paper.Overlap,ℝ)) :=
      parisiPhysicalRestartEndpoint β μ a (max a p) (le_max_left _ _) (x,W)
    let f (s : ℝ) (W : C(Paper.Overlap,ℝ)) :=
      U (Y W)*scalarSpineLift β μ keep p S (F s) (Y W)*V (Y W)
    let d (s : ℝ) (W : C(Paper.Overlap,ℝ)) :=
      U (Y W)*scalarSpineLift β μ keep p S (D s) (Y W)*V (Y W)
    have hY : Measurable Y :=
      (measurable_parisiPhysicalRestartEndpoint β hβ μ a (max a p) (le_max_left _ _)).comp
        (measurable_const.prodMk measurable_id)
    have hUm := (scalarForestValue_control β μ (selectForestMarks keep L) p).1.measurable.comp hY
    have hVm := (scalarForestValue_control β μ (selectForestMarks keep R) p).1.measurable.comp hY
    have hf (u : ℝ) : Measurable (f u) :=
      (hUm.mul ((continuous_scalarSpineLift_field β μ keep p S (hF u) (hb u)).measurable.comp hY)).mul hVm
    have hdm (u : ℝ) : Measurable (d u) :=
      (hUm.mul ((continuous_scalarSpineLift_field β μ keep p S (hD u) (hd u)).measurable.comp hY)).mul hVm
    have hBound {E : ℝ → ℝ} {A : ℝ} (hE : ∀ z, ‖E z‖ ≤ A) (y : ℝ) :
        ‖U y*scalarSpineLift β μ keep p S E y*V y‖ ≤ A := by
      rw [norm_mul,norm_mul]
      exact ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        ((scalarForestValue_control β μ (selectForestMarks keep R) p).2 y)).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            ((scalarForestValue_control β μ (selectForestMarks keep L) p).2 y))).trans
        (scalarSpineLift_bound β μ keep p S hE y)
    have hfi : Integrable (f t) canonicalWienerMeasure :=
      (integrable_const B).mono' (hf t).aestronglyMeasurable (.of_forall fun W => hBound (hb t) (Y W))
    have hfd (u : ℝ) (hu : u ∈ Ioo l r) (W : C(Paper.Overlap,ℝ)) :
        HasDerivAt (fun s => f s W) (d u W) u :=
      ((ih p hu (Y W)).const_mul _).mul_const _
    change HasDerivAt (fun s => ∫ W, f s W ∂canonicalWienerMeasure)
      (∫ W, d t W ∂canonicalWienerMeasure) t
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := d) (bound := fun _ => C)
      (s := Ioo l r) (isOpen_Ioo.mem_nhds ht) (.of_forall fun u => (hf u).aestronglyMeasurable)
      hfi (hdm t).aestronglyMeasurable (.of_forall fun W u _ => hBound (hd u) (Y W))
      (integrable_const _) (.of_forall fun W u hu => hfd u hu W)).2

end
end SKSharp.Scalar
