module
public import KSpineOutsideDifferentiation
public import KSpineOutsideMeasurable

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical Topology

namespace SKSharp.Heat
noncomputable section

open CompactShape

variable {X E : Type} [MeasurableSpace E]

def Spine.size : Spine X → ℕ
  | .hole => 0
  | .fork _ L S R => 1+L.size+S.size+R.size

def SpineShape.size : SpineShape X → ℕ
  | .hole => 0
  | .fork A S B => 1+forestSize A+S.size+forestSize B

theorem SpineShape.size_realize (S : SpineShape X) (c : SpineShape.clocks S) :
    (S.realize c).size=S.size := by
  induction S with
  | hole => rfl
  | fork L S R ih =>
    simp only [SpineShape.realize,Spine.size,SpineShape.size,forestSize_realize,ih]

theorem Spine.outside_congr_size (w : CompactWeights) (x : X) (a : ClockLevel)
    (S : Spine X) (F G : Spine X → ℝ) (h : ∀ P,P.size≤S.size+2→F P=G P) :
    S.outside w x a F=S.outside w x a G := by
  induction S generalizing a F G with
  | hole => rfl
  | fork p L S R ih =>
    simp only [Spine.outside]
    have hS : S.outside w x p (fun P => F (.fork p L P R))=S.outside w x p (fun P => G (.fork p L P R)) := by
      apply ih
      intro P hp
      apply h
      simp only [Spine.size] at ⊢
      omega
    have hL : CompactTree.chooseChildren w x p L (fun J => F (.fork p J S R))=
        CompactTree.chooseChildren w x p L (fun J => G (.fork p J S R)) := by
      apply L.choose_congr_on_size w x p
      intro P hp
      apply h
      simp only [Spine.size] at ⊢
      omega
    have hR : CompactTree.chooseChildren w x p R (fun J => F (.fork p L S J))=
        CompactTree.chooseChildren w x p R (fun J => G (.fork p L S J)) := by
      apply R.choose_congr_on_size w x p
      intro P hp
      apply h
      simp only [Spine.size] at ⊢
      omega
    have hRet : F (.fork p (.cons (.twig x) L) S R)=G (.fork p (.cons (.twig x) L) S R) := by
      apply h
      simp only [Spine.size,CompactForest.size,CompactTree.twig,CompactTree.size]
      omega
    rw [hS,hL,hR,hRet]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z _
    apply h
    simp only [Spine.lb,Spine.size,CompactTree.twig,CompactForest.size,CompactTree.size]
    omega

set_option maxHeartbeats 1550000 in
theorem Spine.outside_bound (w : CompactWeights) [IsFiniteMeasure w.free] {b m C : ℝ}
    (hw : w.Bounded b m) (hC : 0≤C) (x : X) (a : ClockLevel) (S : Spine X)
    (F : Spine X → ℝ) (hF : ∀ P,P.size≤S.size+2→‖F P‖≤C) :
    ‖S.outside w x a F‖≤(1+2*b+m)*(S.size:ℝ)^2*C := by
  let K := 1+2*b+m
  have hK : 0≤K := by dsimp only [K]; positivity [hw.b_nonneg,hw.m_nonneg]
  have hK₀ : 1+b+m≤K := by dsimp only [K]; linarith only [hw.b_nonneg]
  induction S generalizing a F with
  | hole => simp [Spine.size,Spine.outside]
  | fork p L S R ih =>
    let A := (L.size:ℝ)
    let B := (S.size:ℝ)
    let D := (R.size:ℝ)
    have hA : 0≤A := Nat.cast_nonneg _
    have hB : 0≤B := Nat.cast_nonneg _
    have hD : 0≤D := Nat.cast_nonneg _
    have hS : ‖S.outside w x p (fun P => F (.fork p L P R))‖≤K*B^2*C := by
      apply ih
      intro P hP
      apply hF
      simp only [Spine.size] at ⊢
      omega
    have hL : ‖CompactTree.chooseChildren w x p L (fun J => F (.fork p J S R))‖≤K*A^2*C := by
      refine (CompactForest.choose_bound w hw hC _ _ _ _ ?_).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₀ (sq_nonneg _)) hC)
      intro P hP
      apply hF
      simp only [Spine.size] at ⊢
      omega
    have hR : ‖CompactTree.chooseChildren w x p R (fun J => F (.fork p L S J))‖≤K*D^2*C := by
      refine (CompactForest.choose_bound w hw hC _ _ _ _ ?_).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₀ (sq_nonneg _)) hC)
      intro P hP
      apply hF
      simp only [Spine.size] at ⊢
      omega
    have hLength : ((L.length+(1+R.length):ℕ):ℝ)≤A+(1+D) := by
      dsimp only [A,D]
      exact_mod_cast Nat.add_le_add L.length_le_size (Nat.add_le_add_left R.length_le_size 1)
    have hRet : ‖F (.fork p (.cons (.twig x) L) S R)‖≤C := by
      apply hF
      simp only [Spine.size,CompactForest.size,CompactTree.twig,CompactTree.size]
      omega
    have hwC : ‖w.left p-((L.length+(1+R.length):ℕ):ℝ)*w.right p‖≤b+(A+(1+D))*b := by
      refine (norm_sub_le _ _).trans (add_le_add (hw.left p) ?_)
      rw [norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hLength (hw.right p) (norm_nonneg _) (by positivity)
    have hCoeff : ‖(w.left p-((L.length+(1+R.length):ℕ):ℝ)*w.right p)*F (.fork p (.cons (.twig x) L) S R)‖≤
        (b+(A+(1+D))*b)*C := by
      rw [norm_mul]
      exact mul_le_mul hwC hRet (norm_nonneg _) (by positivity [hw.b_nonneg])
    have hBirth : ‖∫ z in Ioo a p,F ((Spine.fork p L S R).lb x z) ∂w.free‖ ≤ m*C := by
      have hLoc := norm_integral_le_of_norm_le_const (μ := w.free.restrict (Ioo a p)) (C := C)
        (.of_forall fun z => hF ((Spine.fork p L S R).lb x z) (by simp only [Spine.lb,Spine.size,CompactTree.twig,CompactForest.size,CompactTree.size]; omega))
      rw [measureReal_restrict_apply_univ] at hLoc
      exact hLoc.trans ((mul_le_mul_of_nonneg_left
        ((measureReal_mono (μ := w.free) (subset_univ (Ioo a p)) (measure_ne_top _ _)).trans hw.free) hC).trans_eq (mul_comm _ _))
    have hCost : K*B^2+K*A^2+K*D^2+(b+(A+(1+D))*b)+m≤K*(1+A+B+D)^2 := by
      dsimp only [K]
      nlinarith only [hA,hB,hD,hw.b_nonneg,hw.m_nonneg,mul_nonneg hA hB,mul_nonneg hA hD,
        mul_nonneg hB hD,mul_nonneg hA hw.b_nonneg,mul_nonneg hD hw.b_nonneg,
        mul_nonneg hA hw.m_nonneg,mul_nonneg hB hw.m_nonneg,mul_nonneg hD hw.m_nonneg,
        mul_nonneg hB hw.b_nonneg,mul_nonneg (mul_nonneg hA hB) hw.b_nonneg,
        mul_nonneg (mul_nonneg hA hD) hw.b_nonneg,mul_nonneg (mul_nonneg hB hD) hw.b_nonneg,
        mul_nonneg (mul_nonneg hA hB) hw.m_nonneg,mul_nonneg (mul_nonneg hA hD) hw.m_nonneg,
        mul_nonneg (mul_nonneg hB hD) hw.m_nonneg]
    simp only [Spine.outside]
    have hSL := (norm_add_le _ _).trans (add_le_add hS hL)
    have hSLR := (norm_add_le _ _).trans (add_le_add hSL hR)
    have hAll := (norm_add_le _ _).trans (add_le_add hSLR hCoeff)
    refine ((norm_sub_le _ _).trans (add_le_add hAll hBirth)).trans ?_

    rw [←add_mul,←add_mul,←add_mul,←add_mul]
    simpa only [Spine.size,Nat.cast_add,Nat.cast_one,K,A,B,D] using mul_le_mul_of_nonneg_right hCost hC

end
end SKSharp.Heat
