module
public import SX.Long.Assembly.Fresh

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp.Long
noncomputable section
open UpperFlank

theorem path_fresh (budget : BudgetStatement) (fresh : FreshStatement)
    (proj : LongProjectionStatement) : LongFreshStatement := by
  intro β hβ K R hR
  obtain ⟨C,k,hC,_,b⟩ := budget β hβ
  obtain ⟨E,j,hE,p⟩ := proj β hβ K R hR
  let U := max C E
  let l := max k j
  have hU : 1 ≤ U := hC.trans (le_max_left _ _)
  have hU' : 0 ≤ U := zero_le_one.trans hU
  refine ⟨U^10,l*(10:ℕ),by positivity,?_⟩
  filter_upwards [b,p] with n hn pn
  intro D hN hDB i origin hρ hmax ht hs clock transport A v M F hA hv hv1 defect comparison
  have hlog : 1 ≤ logSize n := upperLogSize_ge_one n
  have hn' := zero_le_one.trans hlog
  let t := U*logSize n^l
  have hCt : C*logSize n^k ≤ t := mul_le_mul (le_max_left _ _)
    (Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)) (Real.rpow_nonneg hn' _) hU'
  have hEt : E*logSize n^j ≤ t := mul_le_mul (le_max_right _ _)
    (Real.rpow_le_rpow_of_exponent_le hlog (le_max_right _ _)) (Real.rpow_nonneg hn' _) hU'
  have hM := comparison
  obtain ⟨_,hcomp,_⟩ := hM
  have B := hn D hN hDB hs hcomp.1 clock transport i hv1 t hCt
  have av : Available D i t := by
    intro χ hc L f hf w hw
    have := hc.finite
    obtain ⟨P,hP,hi,hp⟩ := pn D hN hDB i origin hρ hmax ht hs clock transport hA hv hv1
      defect comparison χ hc.small hc.fst hc.snd hc.order L f hf.pos hf.meas hf.anchor hf.lip w hw
    refine ⟨P,hP,hi,hp.trans ?_⟩
    have h₁ : 1 ≤ t := le_trans (by norm_num) B.large
    have h₂ := hEt.trans (le_self_pow₀ h₁ (by norm_num : (4:ℕ) ≠ 0))
    have hL := hf.pos
    have hmt := mul_pos B.pos B.v.1
    have hh : E*logSize D.N^j ≤ t^4 := by rw [hN]; exact h₂
    have hlogD : 0 ≤ logSize D.N := zero_le_one.trans (upperLogSize_ge_one _)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (mul_nonneg hE (Real.rpow_nonneg hlogD _)) hL)
        (mul_le_mul_of_nonneg_right hh hL) 2) measureReal_nonneg) hmt.le).trans_eq
          (by unfold rate mass; ring)
  intro χ hfin hsmall fst snd ho L f hL hm hzero hlip w hw
  have hc : ListLaw D i χ := ⟨hfin,hsmall,fst,snd,ho⟩
  have hf : Test L f := ⟨hL,hm,hzero,hlip⟩
  obtain ⟨V,hV,_⟩ := av χ hc L f hf w hw
  refine ⟨⟨V,hV⟩,?_⟩
  intro P hP y lo hi hlo hhi
  obtain ⟨hg,hu,hpay⟩ := fresh D i t B χ hc L f hf av w hw P hP y lo hi hlo hhi
  refine ⟨hg,hu,hpay.trans_eq ?_⟩
  rw [hN,Real.rpow_mul_natCast hn',show t = U*logSize n^l from rfl,mul_pow]
  unfold mass
  rw [hN]

theorem fresh_transfer (budget : BudgetStatement) (pin : PinLeavesStatement)
    (pr : ProjectionLeavesStatement) (fr : FreshLeavesStatement) : LongFreshTransferStatement :=
  fun _ _ _ _ => path_fresh budget (fresh_of_leaves pin pr fr)

end
end SKSharp.Long
