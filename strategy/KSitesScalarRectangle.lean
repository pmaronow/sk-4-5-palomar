module
public import KScalarSymbolicTwoArms
public import KScalarArmsRectangle
public import KMovingRectangleClip
public import KMovingCumulantRectangle

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical BigOperators

namespace SKSharp.Heat.Sites
noncomputable section

open MarkedNames Cavity SKSharp.Scalar SKSharp.Moving

variable {O : Type} [Fintype O] {n : ℕ}

set_option maxHeartbeats 2500000 in
theorem scalarFactor_symbolicTwoArms_rectangle
    (Q : CompactRow n) (μ : Paper.ParisiMeasure) (a b : O) (hab : a≠b) (A : Labels)
    (L R : StieltjesFunction Level) (C₁ C₂ : ℝ) (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (hφL : ∀ x y : Level, x≤y → |(Q.levelClock y:ℝ)-Q.levelClock x|≤C₁*(L y-L x))
    (hφR : ∀ x y : Level, x≤y → |(Q.levelClock y:ℝ)-Q.levelClock x|≤C₂*(R y-R x))
    (σ : ClockLevel → ClockLevel) (u v p : ClockLevel) (hpu : p≠u) (hpv : p≠v)
    (S : Spine (Name O)) (E F G : CompactForest (Name O)) (T U : CompactTree (Name O))
    (hS : S.avoidsWindow {u,v}) (hE : E.windowForks {u,v}=0) (hF : F.windowForks {u,v}=0) (hG : G.windowForks {u,v}=0)
    (hTu : T.windowForks {u}=u ::ₘ 0) (hUv : U.windowForks {v}=v ::ₘ 0)
    (hTv : v∉T.forkNodes) (hUu : u∉U.forkNodes)
    (hLabels : (scalarTwoArms S p E F G T U).labels=(active A).val)
    (l r c d : Level) (hlr : l≤r) (hcd : c≤d)
    (hOrder : ∀ x∈Icc l r,∀ y∈Icc c d, Deletion.Ordered 0
      ((scalarTwoArms S p E F G T U).retimeClocks (Function.update (Function.update σ u x) v y))) :
    let β := Real.sqrt Q.scalarRate
    let D₁ := scalarMovingSlopeCap β T.size T.size*C₁
    let D₂ := scalarMovingSlopeCap β U.size U.size*C₂
    Rectangle L R (cumulantRectangleCap (scalarArmRectangleCap D₁ D₂) A.card) (fun x y =>
      scalarFactor Q μ (pair a b) A
        ((scalarTwoArms S p E F G T U).retimeClocks
          (Function.update (Function.update σ u (clampLevel l r x)) v (clampLevel c d y)))) := by
  intro β D₁ D₂
  let φ := Q.levelClock
  let τ := φ ∘ σ
  let μ' := μ.map φ
  let p' := τ p
  let S' := S.retimeClocks τ
  let E' := E.retimeClocks τ
  let F' := F.retimeClocks τ
  let G' := G.retimeClocks τ
  let X (x : Level) := T.retimeClocks (Function.update τ u (φ (clampLevel l r x)))
  let Y (y : Level) := U.retimeClocks (Function.update τ v (φ (clampLevel c d y)))
  let V := scalarTwoArms S p E F G T U
  let V' (x y : Level) := V.retimeClocks
    (Function.update (Function.update σ u (clampLevel l r x)) v (clampLevel c d y))
  have hβ : β≠0 := (Real.sqrt_pos.mpr Q.scalarRate_pos).ne'
  have hw (x y : Level) : Deletion.Ordered 0 (V' x y) :=
    hOrder _ (clampLevel_mem hlr _) _ (clampLevel_mem hcd _)
  have hRet (x y : Level) : (V' x y).retimeClocks φ = scalarTwoArms S' p' E' F' G' (X x) (Y y) := by
    unfold V'
    rw [CompactTree.retime_update_two_comp]
    exact scalarTwoArms_retime_update τ u v _ _ p hpu hpv S E F G T U hS hE hF hG hTv hUu
  have hGeo (x y : Level) : scalarSpineOrdered 0 S' ∧ S'.cut 0≤p' ∧
      Deletion.Ordered p' (X x) ∧ Deletion.Ordered p' (Y y) := by
    have hO := (V' x y).ordered_weak_retime Q.levelClock_mono 0 (hw x y)
    rw [Q.levelClock_zero] at hO
    change Deletion.Ordered 0 ((V' x y).retimeClocks φ) at hO
    rw [hRet] at hO
    exact scalarTwoArms_ordered_split 0 p' S' E' F' G' (X x) (Y y) hO
  have hΓ := hGeo 0 0
  let m (x y : Level) (flag : Bool) (B : Labels) := Q.m μ (pair a b) flag B (V' x y)
  change Rectangle L R (cumulantRectangleCap (scalarArmRectangleCap D₁ D₂) A.card) (fun x y => cumulant (m x y) A)
  apply Rectangle.cumulant (one_le_scalarArmRectangleCap D₁ D₂)
  intro flag B hBA
  let K := siteMask a b flag B
  have hm (x y : Level) :
      m x y flag B=maskedScalarTree β μ' 0 K (scalarTwoArms S' p' E' F' G' (X x) (Y y)) 0 := by
    have hV : (V' x y).labels=(active A).val := (CompactTree.retime_labels _ _).trans hLabels
    have h := m_pair_selected Q μ a b hab flag hBA (V' x y) (forward 0 (V' x y) (hw x y)) hV
    rw [show Q.levelClock=φ from rfl,hRet] at h
    exact h
  simp_rw [hm]
  have hx (x z : Level) (hxz : x≤z) (t : ℝ) :
      ‖maskedScalarTree β μ' p' K (X z) t-maskedScalarTree β μ' p' K (X x) t‖≤D₁*(L z-L x) := by
    have h := maskedScalarTree_symbolicSlot_lipschitz β hβ μ' p' K T τ u hTu _ _
      (hGeo x 0).2.2.1 (hGeo z 0).2.2.1 t
    refine h.trans ?_
    change scalarMovingSlopeCap β T.size T.size*‖(φ (clampLevel l r z):ℝ)-φ (clampLevel l r x)‖≤D₁*(L z-L x)
    rw [Real.norm_eq_abs]
    have hL := (hφL _ _ (clampLevel_mono l r hxz)).trans
      (mul_le_mul_of_nonneg_left (clampLevel_inc_le L l r x z hxz) hC₁)
    exact (mul_le_mul_of_nonneg_left hL (scalarMovingSlopeCap_nonneg β _ _)).trans_eq (by dsimp only [D₁]; ring)
  have hy (y z : Level) (hyz : y≤z) (t : ℝ) :
      ‖maskedScalarTree β μ' p' K (Y z) t-maskedScalarTree β μ' p' K (Y y) t‖≤D₂*(R z-R y) := by
    have h := maskedScalarTree_symbolicSlot_lipschitz β hβ μ' p' K U τ v hUv _ _
      (hGeo 0 y).2.2.2 (hGeo 0 z).2.2.2 t
    refine h.trans ?_
    change scalarMovingSlopeCap β U.size U.size*‖(φ (clampLevel c d z):ℝ)-φ (clampLevel c d y)‖≤D₂*(R z-R y)
    rw [Real.norm_eq_abs]
    have hR := (hφR _ _ (clampLevel_mono c d hyz)).trans
      (mul_le_mul_of_nonneg_left (clampLevel_inc_le R c d y z hyz) hC₂)
    exact (mul_le_mul_of_nonneg_left hR (scalarMovingSlopeCap_nonneg β _ _)).trans_eq (by dsimp only [D₂]; ring)
  exact maskedScalarTree_twoArms_rectangle β μ' K 0 p' S' hΓ.1 hΓ.2.1 E' F' G' L R X Y D₁ D₂ hx hy 0

end
end SKSharp.Heat.Sites
