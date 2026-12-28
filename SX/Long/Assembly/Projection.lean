module
public import SX.Long.Statements.Projection
public import SX.Long.Assembly.Pin

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.Long
noncomputable section
open UpperFlank

theorem dual_bound (a : TestBoundsStatement) (b : RawStatement) (c : MasksStatement)
    (e : TerminalStatement) (f : DualityStatement) (g : ChronologyStatement)
    (k : PrecisionStatement) : DualBoundStatement := by
  intro D i t h χ hχ L u hu F hF w P hP
  obtain ⟨ha,_,hb⟩ := a D i t h χ hχ L u hu
  obtain ⟨V,hV⟩ := e D h.moment F hF χ hχ.finite L hu.pos P hP.1
  obtain ⟨_,he⟩ := f D i t h χ hχ L u hu ha w P hP V hV
  obtain ⟨G,hG,hg⟩ := g D i t h χ hχ L u hu F hF ha hb
    (c b D i t h χ hχ L u hu) w hP.2.1 _ V hV
  have heq := hV.2.2.2.1
  refine ⟨hV.2.2.1,heq.ge.trans (k D i t h χ hχ L _ hu.pos lpNorm_nonneg G.last hG.1 ?_)⟩
  exact (heq.trans he).le.trans ((le_abs_self _).trans hg)

theorem projection_of_dual (a : TestBoundsStatement) (b : FiltrationStatement)
    (c : SectionsStatement) (e : DualBoundStatement) : ProjectionStatement := by
  intro D i t h χ hχ L f hf w hw
  obtain ⟨F,hF⟩ := b D h.moment
  obtain ⟨hex,hP⟩ := c a D i t h χ hχ L f hf F hF w hw
  exact ⟨hex,fun P hp => ⟨(hP P hp).1,e D i t h χ hχ L f hf F hF w P (hP P hp)⟩⟩

theorem projection_of_leaves (pin : PinLeavesStatement) (pr : ProjectionLeavesStatement) :
    ProjectionStatement := by
  obtain ⟨a,b,c,d,e,f,g⟩ := pr
  have ht := pin.2.2.2.1
  exact projection_of_dual ht a b (dual_bound ht (raw_of_pin pin) c d e f g)

theorem path_projection (budget : BudgetStatement) (proj : ProjectionStatement) :
    LongProjectionStatement := by
  intro β hβ K R hR
  obtain ⟨C,k,hC,_,b⟩ := budget β hβ
  refine ⟨C^4,k*(4:ℕ),by positivity,?_⟩
  filter_upwards [b] with n hn
    D hN hDB i _ _ _ _ hs clock transport A v M F _ _ hv _ comparison
  intro χ hfin hm hfst hsnd ho L f hL hf hzero hlip w hw
  obtain ⟨_,hcomp,_⟩ := comparison
  let t := C*logSize n^k
  have B : Budget D i t := hn D hN hDB hs hcomp.1 clock transport i hv t le_rfl
  obtain ⟨⟨P,hP⟩,H⟩ := proj D i t B χ ⟨hfin,hm,hfst,hsnd,ho⟩ L f ⟨hL,hf,hzero,hlip⟩ w hw
  obtain ⟨hi,hp⟩ := (H P hP).2
  refine ⟨P,hP,hi,hp.trans_eq ?_⟩
  have hn' : 0 ≤ logSize n := zero_le_one.trans (upperLogSize_ge_one n)
  change t^8 * rate D i χ L = (C^4 * logSize D.N ^ (k*(4:ℕ)) * L)^2 *
    χ.real univ / (mass D * bandValue D.s i)
  rw [hN,Real.rpow_mul_natCast hn']
  unfold t rate
  ring

theorem projection_transfer (budget : BudgetStatement) (pin : PinLeavesStatement)
    (pr : ProjectionLeavesStatement) : LongProjectionTransferStatement :=
  fun _ _ _ _ => path_projection budget (projection_of_leaves pin pr)

end
end SKSharp.Long
