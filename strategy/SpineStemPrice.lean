module
public import SpineStems
public import ShortThermalSignedArm

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical

namespace SKSharp.Heat
noncomputable section

open CompactTree Deletion
variable {X : Type} {x y : X} {w : CompactWeights} {a p q : ClockLevel}
  {S : Spine X} {T U : CompactTree X} {L R : CompactForest X}
  {ν : Measure ClockLevel} [IsFiniteMeasure ν] {s : ℝ}
  {f g : CompactTree X → ℝ}

namespace Spine
open SKSharp.Thermal SKSharp.Energy CompactShape

variable {d b c m k : X} {t : ClockLevel} {K : CompactForest X}

open Multiset
variable {r u v l : X} {U₀ : Option ClockLevel}

omit [IsFiniteMeasure ν] in
lemma abs_setIntegral {A : Set ClockLevel} {F C : ClockLevel → ℝ}
    (hi : IntegrableOn C A ν) (h : ∀ᵐ z ∂ν.restrict A, |F z| ≤ C z) :
    |∫ z in A, F z ∂ν| ≤ ∫ z in A, C z ∂ν :=
  abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) hi h)

theorem exterior_price (hw : w.left = w.right) (hν : ∀ z, w.free {z} = 0)
    (x : X) (p t : ClockLevel) (ht : t ≤ p) (K : CompactForest X) (B : Spine X → ℝ)
    (C : ClockLevel → ℝ) (hC : IntegrableOn C (Ioo 0 p) w.free)
    {D : ℝ} (hD : |departure w x t K B| ≤ D)
    (ha : ∀ᵐ z ∂w.free.restrict (Ioo 0 t), |B ((sideFrame t K).lb x z)| ≤ C z)
    (hb : ∀ᵐ z ∂w.free.restrict (Ioo t p), |B ((sideFrame t K).onEdge x z)| ≤ C z) :
    |(sideFrame t K).exterior w x 0 p B| ≤ D + ∫ z in Ioo 0 p, C z ∂w.free := by
  have hi := hC.mono_set (Ioo_subset_Ioo_right ht)
  have hj := hC.mono_set (Ioo_subset_Ioo_left (show (0 : ClockLevel) ≤ t from bot_le))
  have e : (∫ z in Ioo 0 p, C z ∂w.free) =
      (∫ z in Ioo 0 t, C z ∂w.free) + ∫ z in Ioo t p, C z ∂w.free := by
    have hp : Ioo (0:ClockLevel) p =ᵐ[w.free] Ioc 0 p := Ioo_ae_eq_Ioc' (hν p)
    have ha : Ioo (0:ClockLevel) t =ᵐ[w.free] Ioc 0 t := Ioo_ae_eq_Ioc' (hν t)
    have hb : Ioo t p =ᵐ[w.free] Ioc t p := Ioo_ae_eq_Ioc' (hν p)
    unfold IntegrableOn at hi hj
    rw [Measure.restrict_congr_set ha] at hi
    rw [Measure.restrict_congr_set hb] at hj
    rw [Measure.restrict_congr_set hp,Measure.restrict_congr_set ha,Measure.restrict_congr_set hb,
      ← Ioc_union_Ioc_eq_Ioc (show (0 : ClockLevel) ≤ t from bot_le) ht]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ hx hy => not_le.mpr hy.1 hx.2)
      measurableSet_Ioc hi hj
  rw [exterior_eq hw,e,← add_assoc]
  exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
    (add_le_add hD (abs_setIntegral hi ha))) (abs_setIntegral hj hb))

lemma arm_price (ν : Measure ClockLevel) [IsFiniteMeasure ν] (hm : ν.real univ ≤ 1)
    (p : ClockLevel) (F : Option ClockLevel → ℝ) {C : ℝ}
    (h : ∀ u : Option ClockLevel, (∀ z ∈ u, p ≤ z) → |F u| ≤ C) :
    |signedArm (ν.restrict (Ioc p 1)) F| ≤ 2*C := by
  have h₀ := h none (by simp)
  have hC : 0 ≤ C := (abs_nonneg _).trans h₀
  have hi : |∫ z in Ioc p 1, F (some z) ∂ν| ≤ C * (ν.restrict (Ioc p 1)).real univ := by
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le_const
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_eq_abs]
    exact h (some z) (by simpa using hz.1.le)
  have hj : (ν.restrict (Ioc p 1)).real univ ≤ 1 := by
    rw [Measure.real,Measure.restrict_apply_univ]
    exact (measureReal_mono (subset_univ _)).trans hm
  exact (abs_sub _ _).trans (by nlinarith [mul_le_mul_of_nonneg_left hj hC])

end Spine

end
end SKSharp.Heat
