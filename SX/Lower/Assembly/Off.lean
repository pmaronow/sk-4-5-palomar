module
public import SX.Lower.Statements.Off

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKSharp.Low
noncomputable section
open LowerFork

private theorem off_raise {P : Parameters} {X : Sample P} {s : History.Word}
    {i j a b : ℕ} {B : OffPanel X s i j} {R : OffRoute s}
    (hab : a ≤ b) (h : B.paid R a) : B.paid R b := by
  have hr : 0 < X.r := radius_pos (by have := X.hn; omega)
  refine ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr.le _))⟩
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hab)

theorem off_of_parts (h : Inputs)
    (panels : OffPanelStatement) (delete : OffDeletionStatement)
    (stamp : OffStampStatement) (envelope : OffEnvelopeStatement)
    (cuts : OffCutsStatement) (freeze : OffFreezeStatement)
    (weights : OffWeightsStatement) (trace : OffTraceStatement) (fresh : OffFreshStatement)
    (readings : OffReadingsStatement) (side : OffSideStatement) (repeatCase : OffRepeatStatement)
    (later : OffLaterStatement) (mixed : OffMixedStatement)
    (outer : OffOuterStatement) (total : OffSumStatement) : OffStatement := by
  intro P
  obtain ⟨g,hg⟩ := h.geo P
  obtain ⟨m,hm⟩ := h.moments P
  obtain ⟨t,ht⟩ := h.thermal P
  obtain ⟨k,hk⟩ := panels P g
  obtain ⟨a,ha⟩ := envelope h.shared P g m
  obtain ⟨b,hb⟩ := cuts P g
  obtain ⟨c,hc⟩ := freeze h.shared P g a b
  obtain ⟨w,hw⟩ := weights h.shared P g m
  obtain ⟨u,hu⟩ := trace P g t
  obtain ⟨f,hf⟩ := fresh P g w
  obtain ⟨v,hv⟩ := side h.shared P g m u
  obtain ⟨r,hr⟩ := repeatCase h.shared P g m u
  obtain ⟨l,hl⟩ := later h.shared P g w
  obtain ⟨d,hd⟩ := mixed h.shared P g w u f v
  obtain ⟨o,ho⟩ := outer h.shared P g u f v r
  obtain ⟨C,hC⟩ := total h.shared P g k c (l+d+o)
  refine ⟨C,?_⟩
  filter_upwards [hg,h.charts P,hm,ht,ha,hb,hc,hw,hu,hf,hv,hr,hl,hd,ho]
    with z hG hY hM hT hA hB hE hW hU hF hV hR hL hD hO
  filter_upwards [hG,hY,hM,hT,hA,hB,hE,hW,hU,hF,hV,hR,hL,hD,hO]
    with n g₀ y₀ m₀ t₀ a₀ b₀ e₀ w₀ u₀ f₀ v₀ r₀ l₀ d₀ o₀
  intro X hz hn s hs
  have geo := g₀ X hz hn
  have charts := y₀ X hz hn
  have mom := m₀ X hz hn
  have reg := stamp h.shared P g X geo charts
  have rd := readings h.shared P g X geo charts
  have W := w₀ X hz hn geo charts mom
  have U := u₀ X hz hn geo charts (t₀ X hz hn)
  have F := f₀ X hz hn geo charts W
  have V := v₀ X hz hn geo charts mom U rd
  have rep := r₀ X hz hn geo charts mom U rd
  have err := e₀ X hz hn geo charts reg (a₀ X hz hn geo charts mom) (b₀ X hz hn geo charts)
  apply hC X geo charts s hs
  intro i j hij
  obtain ⟨B,hcount⟩ := hk X geo charts s hs i j hij
  refine ⟨B,hcount,fun e x hx => (delete h.shared P X charts s hs i j hij e x hx).trans
    ((reg s hs i j hij B).1 e x hx),?_⟩
  intro R hR
  refine ⟨err s hs i j hij B R hR,?_⟩
  rcases (rd s hs i j hij B R hR).1 with hz | hi | ⟨S,a,b,ha⟩ | ⟨S,a,b,ha⟩
  · refine ⟨((reg s hs i j hij B).2 R hR).2.1,?_⟩
    rw [integral_eq_zero_of_ae (hz.mono (fun x hx => by simp only [hx,abs_zero,Pi.zero_apply]))]
    exact mul_nonneg (Sides.price_pos _ _).le
      (pow_nonneg (radius_pos (by have := X.hn; omega : 0 < X.n)).le _)
  · exact off_raise (by omega) (l₀ X hz hn geo charts reg rd W s hs i j hij B R hR hi)
  · exact off_raise (by omega) (d₀ X hz hn geo charts reg rd W U F V.1 s hs i j hij B R hR S a b ha)
  · exact off_raise (by omega) (o₀ X hz hn geo charts reg rd U F V.2 rep s hs i j hij B R hR S a b ha)

end
end SKSharp.Low
