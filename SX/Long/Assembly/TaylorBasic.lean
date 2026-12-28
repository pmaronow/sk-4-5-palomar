module
public import SX.Long.Statements.TaylorBasic
public import SX.Long.Assembly.Common

@[expose] public section

open Filter MeasureTheory Set SKUpper
open scoped Classical Topology

namespace SKSharp.Long.Taylor
noncomputable section
open UpperFlank

theorem across_twenty : Across (fun _ t => 20 ≤ t) := by
  intro β _ K R _
  refine ⟨20,0,by norm_num,le_rfl,.of_forall fun _ _ _ _ _ _ _ ht => ?_⟩
  simpa using ht

theorem across_power {f : Row → LongList → ℝ} (p : ℕ)
    (h : Across fun d t => Paid d.π (f d) (t^p*d.restScale)) :
    Across fun d t => Paid d.π (f d) (t*d.restScale) := by
  intro β hβ K R hR
  obtain ⟨C,k,hC,hk,hp⟩ := h β hβ K R hR
  refine ⟨C^p,k*(p:ℝ),one_le_pow₀ hC,mul_nonneg hk (Nat.cast_nonneg _),?_⟩
  filter_upwards [hp] with n hn
  intro d hd hK hDR hN t ht
  have hL : 0 ≤ logSize n := zero_le_one.trans (upperLogSize_ge_one n)
  have hu : (C*logSize n^k)^p ≤ t := by
    rw [mul_pow,← Real.rpow_natCast (logSize n^k),← Real.rpow_mul hL]
    exact ht
  have b := hn d hd hK hDR hN _ le_rfl
  have hs : 0 ≤ d.restScale := by
    have hr := (radius_pos d.D.positiveSize).le
    have hM : 0 ≤ d.M := by
      unfold Row.M clockMass
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) d.ht.1.le)
    have hA : 0 ≤ d.A := div_nonneg d.ht.1.le (sq_nonneg _)
    have hH : 0 ≤ d.H := mul_nonneg hr (Real.rpow_nonneg hA _)
    have hB : 0 ≤ d.B := mul_nonneg hr (Real.rpow_nonneg hA _)
    have hV : 0 ≤ integratedVariance d.D d.η :=
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    exact add_nonneg (add_nonneg (mul_nonneg (pow_nonneg hr 4) (Real.rpow_nonneg hA _))
      (mul_nonneg (mul_nonneg hB hH) hV)) (div_nonneg hH hM)
  exact ⟨b.1,b.2.trans (mul_le_mul_of_nonneg_right hu hs)⟩

theorem paid_trace {d : Row} {f g : LongList → ℝ} {a b : ℝ}
    (base : Base d) (tr : Trace d f g) (est : StrictBound d f g a)
    (env : Envelope d g b) (ha : 0 ≤ a) :
    Paid d.π (diff f) ((a*b)*d.restScale) := by
  have h (z : LongList) (hz : Weak d z) : |f z| ≤ a*g z := by
    obtain ⟨y,hy,hf,hg⟩ := tr.limits z hz
    exact le_of_tendsto_of_tendsto hf.abs (hg.const_mul a) (.of_forall fun n => est (y n) (hy n))
  have hi : Integrable (fun z => a*(g (diag z) + g z)) d.π :=
    (env.left.add env.right).const_mul a
  have hm : AEStronglyMeasurable (diff f) d.π := tr.left.sub tr.right
  have he : ∀ᵐ z ∂d.π, |diff f z| ≤ a*(g (diag z) + g z) := by
    filter_upwards [base.pair] with z hz
    rw [mul_add]
    exact (abs_sub _ _).trans (add_le_add (h _ hz.2) (h _ hz.1))
  have hInt : Integrable (diff f) d.π :=
    hi.mono' hm (he.mono fun z hz => by rw [Real.norm_eq_abs]; exact hz)
  refine ⟨hInt,(integral_mono_ae hInt.abs hi he).trans ?_⟩
  rw [integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left env.price ha

end
end SKSharp.Long.Taylor

namespace SKSharp.Long
open Taylor

def BothPartsStatement : Prop :=
  BaseStatement ∧ RegularStatement ∧ TraceStatement ∧ MomentsStatement ∧
    DoubleStrictStatement ∧ DoubleEnvelopeStatement

theorem both_of_parts (h : BothPartsStatement) : BothStatement := by
  intro _ hx _ he _ _
  obtain ⟨b,c,r,m,s,e⟩ := h
  refine across_power (f := Row.both) 3 (across_mono
    (across_and across_twenty (across_and m (across_and (s he.2.2.2.2.1) e))) ?_)
  rintro d t ⟨ht,hm,hs,hE⟩
  have tr := (r hx d (b d) (c hx d (b d))).1
  have p := paid_trace (b d) tr (hs (b d)) (hE (b d) (c hx d (b d)) (hm (b d))) (by linarith)
  rw [show t*t^2 = t^3 by ring] at p
  exact p

end SKSharp.Long
