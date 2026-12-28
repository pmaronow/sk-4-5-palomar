module
public import SX.Long.Assembly.TaylorRest
public import SX.Long.Assembly.TaylorCubic

@[expose] public section

namespace SKSharp.Long
open Taylor

theorem strict_tail {d : Row} {t : ℝ} (ht : 1 ≤ t) (b : Base d)
    (m₀ : Moments d t) (site : SiteBound d t) (single : SingleBound d t)
    (cub : StrictBound d (d.term 6) (fun z => d.H*basicMass d 3 z) (t^24)) :
    StrictBound d (tailValue d) (tailCost d) (t^24) := by
  intro z hz
  obtain ⟨h₇,he⟩ := site z hz
  have hM := b.signs.1
  have hH := b.signs.2.2.2.1
  have ht₀ := zero_le_one.trans ht
  have h₄ : 0 ≤ d.H * basicMass d 4 z :=
    mul_nonneg hH.le (add_nonneg (add_nonneg (one_div_nonneg.mpr hM.le)
      ((m₀.bound 4).2 z.1).1) ((m₀.bound 4).2 z.2).1)
  have hn : 0 ≤ 1/(d.D.N:ℝ) := by positivity
  have hr : |d.rem z| ≤ t^24 * (d.H*basicMass d 4 z) + t^24 * (1/(d.D.N:ℝ)) := by
    calc
      _ ≤ t * (t^4*(d.H*basicMass d 4 z) + t/(d.D.N:ℝ)) :=
        he.trans (mul_le_mul_of_nonneg_left (add_le_add_left (single z hz) _) ht₀)
      _ = t^5 * (d.H*basicMass d 4 z) + t^2 * (1/(d.D.N:ℝ)) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide)) h₄)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by decide)) hn)
  rw [tailValue,h₇,add_zero]
  refine (abs_add_le _ _).trans ((add_le_add (cub z hz) hr).trans_eq ?_)
  unfold tailCost
  ring

def TailExtraStatement : Prop :=
  ScaleStatement ∧ TailEnvelopeStatement ∧ SitePartsStatement ∧ CubicPartsStatement

def TailPartsStatement : Prop :=
  BaseStatement ∧ RegularStatement ∧ TraceStatement ∧ MomentsStatement ∧ TailExtraStatement

def TaylorPartsStatement : Prop := BothPartsStatement ∧ TailExtraStatement

theorem tail_of_parts (h : TailPartsStatement) : TaylorStatement := by
  intro norm ex _ err _ _
  obtain ⟨b,c,r,m,s,e,site,cub⟩ := h
  refine across_power (f := Row.tail) 27 (across_mono
    (across_and across_twenty (across_and m (across_and s
      (across_and (site_of_parts site norm ex err) (cubic_of_parts cub))))) ?_)
  rintro d t ⟨ht,hm,hs,hsite,hcub⟩
  have hb := b d
  have hM := hm hb
  have ht₁ : 1 ≤ t := by linarith
  obtain ⟨hsite',hsingle,hcut⟩ := hsite hb hM
  have est := strict_tail ht₁ hb hM hsite' hsingle (hcub hb hM hcut)
  have tr := (r ex d hb (c ex d hb)).2
  have env := e d t ht hb hM (hs hb)
  have hpaid := paid_trace hb tr est env (pow_nonneg (zero_le_one.trans ht₁) _)
  rw [←pow_add] at hpaid
  exact hpaid

theorem taylor_of_parts (h : TaylorPartsStatement) : BothStatement ∧ TaylorStatement := by
  refine ⟨both_of_parts h.1,tail_of_parts ?_⟩
  obtain ⟨⟨b,c,r,m,_,_⟩,extra⟩ := h
  exact ⟨b,c,r,m,extra⟩

end SKSharp.Long
