module
public import SX.Long.Assembly.Common
public import SX.Long.Statements.Cost

@[expose] public section
open Filter MeasureTheory SKUpper

namespace SKSharp.Long
noncomputable section
open UpperFlank

private theorem paid_upper {μ : Measure LongList} {f : LongList → ℝ} {b : ℝ}
    (h : Paid μ f b) : (∫ z, f z ∂μ) ≤ b :=
  (integral_mono h.1 h.1.abs fun _ => le_abs_self _).trans h.2

private theorem paid_four {μ : Measure LongList} {f : LongList → ℝ} {t b : ℝ}
    (h : Paid μ f (t*b)) : (∫ z, f z ∂μ) ≤ 4*t*b := by
  have h0 : 0 ≤ t*b := (integral_nonneg (fun _ => abs_nonneg _)).trans h.2
  exact (paid_upper h).trans (by linarith)

theorem generation_of_parts (a : ReadoutStatement) (b : MovingStatement)
    (c : ExteriorStatement) (e : MixedStatement) (f : BothStatement)
    (g : TaylorStatement) : GenerationStatement := by
  intro hn hx hv he hp hf
  refine across_mono (across_and (a hn hx hv he hp hf)
    (across_and (b hn hx hv he hp hf) (across_and (c hn hx hv he hp hf)
      (across_and (e hn hx hv he hp hf)
        (across_and (f hn hx hv he hp hf) (g hn hx hv he hp hf)))))) ?_
  rintro d t ⟨⟨_,eq,corr⟩,lin,quad,mix,both,tail⟩
  have r : Integrable d.remaining d.π := ((mix.1.add both.1).add tail.1).add corr.1
  refine ⟨lin.1,quad.1,r,?_,?_,?_,?_⟩
  · erw [integral_congr_ae eq, integral_add (lin.1.add quad.1) r, integral_add lin.1 quad.1]
  · rw [Real.rpow_zero,mul_one]
    exact paid_four lin
  · rw [Real.rpow_zero,mul_one]
    exact paid_four quad
  · rw [Real.rpow_zero,mul_one]
    change (∫ z, d.mixed z + d.both z + d.tail z + diff d.corr z ∂d.π) ≤ 4*t*d.restScale
    erw [integral_add ((mix.1.add both.1).add tail.1) corr.1,
        integral_add (mix.1.add both.1) tail.1, integral_add mix.1 both.1]
    linarith only [paid_upper mix, paid_upper both, paid_upper tail, paid_upper corr]

theorem costs_of_generation (g : GenerationStatement) : LongCostTransferStatement := by
  intro hn hx hv he hp hf β hβ K R hR
  obtain ⟨C,k,hC,_,paid⟩ := g hn hx hv he hp hf β hβ K R hR
  refine ⟨4*C,k,by linarith,?_⟩
  filter_upwards [paid] with n h
  intro D hN hDB i η π geo
  obtain ⟨_,Δ,hΔ,hs,hw⟩ := geo.comparison
  let m := D.N - 1
  have hsize : 2 ≤ D.N := hΔ.1.1
  have hm : 0 < m := by unfold m; omega
  have hNm : D.N = m+1 := by unfold m; omega
  have ht : D.ρ ∈ Set.Ioo (0:ℝ) 1 := ⟨hΔ.1.2.2.1,geo.time.2.2.trans_lt (by norm_num)⟩
  have hc := WeakClock.of_upper geo.clock
  obtain ⟨_,_,T,cont,strict⟩ := hx.2.2.2.2 D m hm hNm ht hc geo.mass 1 3 pool
    le_rfl (by simp [pool])
  let d : Row := ⟨β,hβ,K,R,hR,D,hDB,i,η,π,geo,Δ,hΔ,hs,hw,m,hm,hNm,ht,hc,T,cont,strict⟩
  obtain ⟨hl,hq,hr,p⟩ := h d rfl HEq.rfl rfl hN _ le_rfl
  refine ⟨d.linear,d.quadratic,d.remaining,hl,hq,hr,p.readout,?_,?_,?_⟩
  · simpa only [Real.rpow_zero, mul_one, ← hN, mul_assoc] using! p.linear_price
  · simpa only [Real.rpow_zero, mul_one, ← hN, mul_assoc] using! p.quadratic_price
  · simpa only [Real.rpow_zero, mul_one, ← hN, mul_assoc] using! p.remaining_price

end
end SKSharp.Long
