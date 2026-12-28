module
public import SX.Long.Statements.Fresh
public import SX.Long.Assembly.Projection

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp.Long
noncomputable section
open UpperFlank

theorem list_squares (v : VersionPriceStatement) (a : SignsStatement) : ListSquaresStatement := by
  intro D i t h χ hc L f hf p w hw P hP s hs hb ι _ E hE
  have := hc.finite
  have H (j : ι) := a D i t h χ hc L f hf w hw P hP s hs hb (E j) (hE.1 j)
  have K (j : ι) := v D i t h _ (H j).1 L _ (H j).2.1 p w hw _ (H j).2.2
  refine ⟨fun j => (K j).1, (Finset.sum_le_sum fun j _ => (K j).2).trans ?_⟩
  have he : ∑ j, χ.real (E j) ≤ bandValue D.s i :=
    (sum_measureReal_le_measureReal_univ (μ:=χ) (fun j _ => hE.1 j)
      (fun _ _ _ _ hne => hE.2 hne)).trans hc.small
  have hv := h.v.1
  have hm := h.pos
  simp only [rate,measureReal_restrict_apply_univ,← Finset.mul_sum,← Finset.sum_div]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (mul_pos hm hv).le)
    (by positivity : 0 ≤ t^8)).trans_eq (by field_simp)

theorem prefix_of_staircase (a : FreshAxisStatement) (b : PhysicalScoreSquaresStatement)
    (c : ResidualSquaresStatement) (e : PrefixSquaresStatement)
    (r : RankStatement) (s : RankSquaresStatement) (j : StaircaseStatement) :
    PrefixStatement := by
  intro D i t h χ hc L hL U hu y x hx hi
  have := hc.finite
  have : IsFiniteMeasure (freeRanks D.s) := by unfold freeRanks; infer_instance
  have sq := s a D h.moment (r D h.atom) y _ (e b c D i t h y)
  obtain ⟨hf,hr,hl⟩ := j a D i t h χ hc L hL U hu y sq x hx hi
  have hg : ∀ᵐ z ∂χ, z ∈ cutScope 1 0 (fun _ => 0) x := .of_forall fun z =>
    ⟨le_rfl,le_rfl,by simpa using hi z⟩
  refine (cut_prefix_price zero_lt_one measurable_const hx (depth D.N) χ (freeRanks D.s) _
    hf hg hr hl).trans ?_
  have ht : 0 ≤ t := le_trans (by norm_num) h.large
  have hm := h.pos
  exact (add_le_add_left (mul_le_mul_of_nonneg_right h.count
    (show 0 ≤ t^7*L/mass D by positivity)) _).trans_eq (by ring)

theorem interval_of_prefix (a : FreshAxisStatement) (r : RankStatement)
    (v : VerticalStatement) (e : RankIdentityStatement)
    (l : ListSquaresStatement) (k : PrefixStatement) : ClampedStatement := by
  intro D i t h χ hc L f hf p w hw P hP b lo u hlo hu
  have hR := r D h.atom
  obtain ⟨hm,hg,hi⟩ := v a D i t h χ hc L f hf w P hP b lo u hlo hu
  obtain ⟨hs,hs1,eq⟩ := e a D i t h χ hc L f hf hR w P hP b lo u hlo hu hm hi
  let s := signAt D P b lo u
  let U : Field D := fun z ω => s z * P z ω
  have hL := hf.pos
  have hU : GoodField D χ t L U := by
    refine ⟨(hs.comp measurable_fst).mul hP.1.1,?_,
      l D i t h χ hc L f hf p w hw P hP.1 s hs hs1⟩
    intro z ω
    unfold U
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hs1 z)).trans (hP.2 z ω)
  have hk (x : LongList → Level) (hx : Measurable x) :=
    k D i t h χ hc L hL U hU b _ ((fullFreeRank_measurable D).comp hx)
      (fun z => hR.2.2.2.2 (x z))
  refine ⟨hg,hi,eq.le.trans ((le_abs_self _).trans
    ((abs_sub _ _).trans ((add_le_add (hk u hu) (hk lo hlo)).trans ?_)))⟩
  have ht := h.large
  have h1 : 1 ≤ t^8 := one_le_pow₀ (by linarith)
  have h2 : 34 ≤ t^2 := by nlinarith
  have h3 : 2*(t^8+16) ≤ t^10 := by
    nlinarith only [h1,mul_le_mul_of_nonneg_right h2 (show 0 ≤ t^8 by positivity)]
  rw [← add_div,← add_mul,← two_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hL) h.pos.le

theorem fresh_of_leaves (pin : PinLeavesStatement) (pr : ProjectionLeavesStatement)
    (fr : FreshLeavesStatement) : FreshStatement := by
  obtain ⟨a,b,c,d,e,f,g,j,k,l,m,n,q⟩ := fr
  have hm := interval_of_prefix a e l m (list_squares g j) (prefix_of_staircase a b c d e f n)
  intro D i t h χ hc L u hu p w hw P hP y lo hi hlo hhi
  obtain ⟨F,hF⟩ := pr.1 D h.moment
  have hb := (pr.2.1 pin.2.2.2.1 D i t h χ hc L u hu F hF w hw).2 P hP
  obtain ⟨U,hU,h⟩ := k D i t h χ hc L u hu w hw P hP hb.1
  exact q D χ hc.finite t L P U y lo hi (h y)
    (hm D i t ‹Budget D i t› χ hc L u hu p w hw U hU y lo hi hlo hhi)

end
end SKSharp.Long
