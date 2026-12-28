module
public import SX.Long.Statements.Spine
public import SX.Long.Assembly.SpineReadout
public import SX.Long.Assembly.Common

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical ENNReal

namespace SKSharp.Long
noncomputable section
namespace Spine

theorem trace_mixed (n : NormalizeStatement) (x : ExpandStatement) (m : MoveStatement)
    (orders : OrdersStatement) (tie : TieStatement) (d : Row) (g : Data d) (c : Carrier d) :
    ∀ z, Good d z → d.term 4 z = total d true 0 .actual z := by
  apply tie n x d g
  intro z hz
  have hz' : z.2 < z.1 ∧
      z.2 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧
      z.1 ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
    simpa [Strict,jointDomain,args,List.ofFn_succ,and_assoc] using hz
  rw [orders n m d g z hz]
  exact c true 0 ⟨le_rfl,zero_le_one⟩ z hz'.2.1 hz'.1 hz'.2.2.1.2

theorem stamped_of_parts (prod : ProductStatement) (carrier : CarrierStatement)
    (orders : OrdersStatement) (tie : TieStatement) (motion : MotionStatement) :
    StampedStatement := by
  intro n x m d g z hz
  have c := carrier prod n d g
  exact ⟨trace_mixed n x m orders tie d g c z hz, motion n x m d g c z hz⟩

theorem thermal_of_parts (h : ThermalLeavesStatement)
    (n : NormalizeStatement) (e : JointErrorsStatement) :
    Across fun d t => Data d → Regular d → Windows d t →
      Band d t ∧ LossPrice d t ∧ ErrorPrice d t := by
  obtain ⟨clip,gate,old,cur,shift,energy,track,band,loss,price⟩ := h
  apply across_mono (across_and (gate n) (across_and (energy n) (band n)))
  rintro d t ⟨hg,he,hb⟩ g reg win
  have hc := clip d g
  have b := hb g
  have l := loss d t g b
  exact ⟨b,l,price track d t g b reg l (hg g) (old n e d g hc) win (he g)
    (cur n e d g) (shift n e d g hc)⟩

theorem fresh_of_parts (h : FreshLeavesStatement)
    (n : NormalizeStatement) (e : JointErrorsStatement) (f : LongFreshStatement) :
    Across fun d t => Data d → Regular d → Windows d t ∧ (Band d t → ReducedPrice d t) := by
  obtain ⟨lip,time,win,weight,onS,offS,reduce⟩ := h
  apply across_mono (across_and (time f lip) (win n))
  rintro d t ⟨ht,hw⟩ g reg
  refine ⟨hw g,fun b => reduce d t g b reg (weight d t g b (ht g)) (hw g) ?_⟩
  intro mode h hh r hr hnew
  by_cases a : onPath r
  · exact onS n e d g mode h hh r hr hnew a
  · exact offS n e d g mode h hh r hr hnew a

theorem panel_of_parts (h : SharedLeavesStatement) : PanelStatement := by
  obtain ⟨laws,prod,carrier,reg,strict,delete,thermal,fresh,add⟩ := h
  intro n _ _ e _ f
  apply across_mono (across_and (thermal_of_parts thermal n e) (fresh_of_parts fresh n e f))
  rintro d t ⟨therm,pref⟩
  have a := laws n d
  have b := reg d a
  obtain ⟨win,reduced⟩ := pref a b
  obtain ⟨bd,loss,err⟩ := therm a b win
  exact ⟨a,carrier prod n d a,b,bd,
    add d t a bd b loss (delete prod strict n d a b) err (reduced bd)⟩

theorem reprice {F : Row → LongList → ℝ} {S : Row → ℝ}
    (parts : PanelStatement)
    (pay : ∀ d t, Data d → Carrier d → Regular d → Band d t → WholePrice d t →
      0 ≤ S d ∧ Paid d.π (F d) (t^11*S d))
    (n : NormalizeStatement) (x : ExpandStatement) (m : MoveStatement)
    (e : JointErrorsStatement) (p : LongProjectionStatement) (f : LongFreshStatement) :
    Across fun d t => Paid d.π (F d) (t*S d) := by
  intro β hβ K R hR
  obtain ⟨C,k,hC,hk,h⟩ := parts n x m e p f β hβ K R hR
  refine ⟨C^11,k*(11:ℕ),one_le_pow₀ hC,by positivity,?_⟩
  filter_upwards [h] with n hn
  intro d hd he hr hs t ht
  let b := C * logSize n^k
  have hL := zero_le_one.trans (upperLogSize_ge_one n)
  have hbase : b^11 ≤ t := by
    rw [Real.rpow_mul_natCast hL] at ht
    unfold b
    rw [mul_pow]
    exact ht
  obtain ⟨d0,d1,d2,d3,d4⟩ := hn d hd he hr hs b le_rfl
  obtain ⟨pos,hi,hb⟩ := pay d b d0 d1 d2 d3 d4
  exact ⟨hi,hb.trans (mul_le_mul_of_nonneg_right hbase pos)⟩

end Spine

theorem moving_of_spine (h : SpineMovementLeavesStatement) : MovingStatement := by
  obtain ⟨common,motion,agg⟩ := h
  intro n x m e p f
  apply Spine.reprice (F := Row.linear) (S := Row.linScale) (Spine.panel_of_parts common) _ n x m e p f
  intro d t g c reg b a
  exact ⟨div_nonneg g.pos.1.le g.pos.2.2.2.1.le,agg d t g b reg a (motion n x m d g c)⟩

theorem mixed_of_spine (h : SpineMixedLeavesStatement) : MixedStatement := by
  obtain ⟨common,orders,tie,agg⟩ := h
  intro n x m e p f
  apply Spine.reprice (F := Row.mixed) (S := Row.restScale) (Spine.panel_of_parts common) _ n x m e p f
  intro d t g c _ b a
  exact ⟨(div_nonneg g.pos.1.le g.pos.2.2.2.1.le).trans g.rest,
    agg d t g b a (Spine.trace_mixed n x m orders tie d g c)⟩

end
end SKSharp.Long
