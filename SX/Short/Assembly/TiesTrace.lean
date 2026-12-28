module
public import SX.Short.Statements.TiesTrace

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

theorem shortTieCore_of_traces : ShortTieCoreStatement := by
  intro tr slope split d
  have card : shortTiePool.card = 4+1 := by simp [shortTiePool]
  have exp (n : ℕ) := tr d.D d.m d.hm d.hN d.ht d.hc d.mass (n+1) 4 shortTiePool
    (by norm_num) card
  have mx (n : ℕ) := slope d.D d.m d.hm d.hN d.ht d.hc d.mass (n+1)
  have cont (n : ℕ) := split d.D d.m d.hm d.hN d.ht d.hc d.mass n
  let R (n : ℕ) := Classical.choose (exp n).2.2
  let L (n : ℕ) := Classical.choose (mx n)
  let A (n : ℕ) := Classical.choose (cont n)
  let Z (n : ℕ) := Classical.choose (Classical.choose_spec (cont n))
  let T : ShortTieCharts d.D :=
    { terms := fun j => Nat.casesOn j (fun _ _ => 0) R
      off := fun j => Nat.casesOn j (fun _ => 0) A
      slope := fun j => Nat.casesOn j (fun _ => 0) Z
      mixed := fun j => Nat.casesOn j (fun _ => 0) L }
  refine ⟨T, fun n => ?_⟩
  have hR := Classical.choose_spec (exp n).2.2
  have hL := Classical.choose_spec (mx n)
  have hAZ := Classical.choose_spec (Classical.choose_spec (cont n))
  exact ⟨(exp n).1,hR.1,hR.2,hL.1,hL.2,hAZ.1,hAZ.2.1,hAZ.2.2.1,hAZ.2.2.2⟩

theorem shortTieMoving_of_rename (attach : ShortTieAttachStatement)
    (rename : ShortTieRenameStatement) : ShortTieMovingStatement := by
  intro d T j core x hx G hG W hW v hv h1
  obtain ⟨bij,hobs,ho,hl,hc,hc',hlt,hchild⟩ := attach d.D j x hx v hv h1
  obtain ⟨hJ,hscale⟩ := hchild G hG W hW
  let a : JointName j ⊕ Bool := .inl (none,false)
  let b : JointName j ⊕ Bool := .inl (none,true)
  have h := rename d _ _ shortTieExtend bij a b (by simp [a,b])
    (jointAugment (jointPast x.1) x.2) v ho hl (shortTieInjected d.D G x.2)
    (shortTieChild d.D G x.2 W) W hscale
  rw [hobs] at h
  exact ⟨hc', h.trans (congrArg (W * ·) (core.strict _ hc hlt _ hJ 0 1 (by norm_num)).2.symm)⟩

theorem ShortTieReady.growth (domain : ShortTieDomainStatement) : ShortTieGrowthStatement := by
  intro D m hm ht hc T ready j hj
  cases j with
  | zero => exact (lt_irrefl _ hj).elim
  | succ n =>
    obtain ⟨_,cont,_,_,scont,teq,strict,_,_⟩ := ready n
    obtain ⟨weak,strong⟩ := domain D n
    refine ⟨cont, fun x hx G => (teq x hx G).1,
      scont.mono (fun _ h => ⟨weak h.1,h.2⟩),?_⟩
    intro x hx G hG
    obtain ⟨h1,h2⟩ := strong x hx
    exact (strict x h1 h2 G hG 0 1 (by norm_num)).2

theorem shortTieTrace_of_parts (domain : ShortTieDomainStatement)
    (names : ShortTieNamesStatement) (pool : ShortTiePoolStatement)
    (attach : ShortTieAttachStatement) (rename : ShortTieRenameStatement)
    (limit : ShortTieLimitStatement) (off : ShortTieOffStatement)
    (close : ShortTieClosureStatement) : ShortTieTraceStatement := by
  intro _norm ex mv D m hm hN ht hc mass
  let d : ShortTieData := ⟨D,m,hm,hN,ht,hc,mass⟩
  obtain ⟨T,hT⟩ := shortTieCore_of_traces ex.2.2.2.2 mv.2.2.1 mv.2.2.2 d
  have moved := shortTieMoving_of_rename attach rename
  refine ⟨T, fun n => ?_⟩
  have h := hT n
  have pr (x : JointTimes (n+1)) (hx : x ∈ jointDomain D (n+1) (· < ·))
      (G : JointTest (n+1) D.N) (hG : shortTieIgnores D G) :=
    pool mv.2.1 d T n h x hx (names D _ x hx) G hG
  refine ⟨h.dense,h.termsCont,h.mixedCont,h.offCont,h.slopeCont,
    fun x hx G => ⟨h.termsEq x hx G,fun hG => (pr x hx G hG).1⟩,h.strict,h.integral,?_⟩
  have weak := close d T n h (hT (n+1)) (domain D n).1 (by
    intro x hx G hG
    obtain ⟨hc',hlt⟩ := (domain D n).2 x hx
    exact ⟨off ex.2.2.2.1 d T n h x hx hc' hlt G hG,
      limit d T _ (hT (n+1)) x hx G hG (pr x hx G hG).2
        (moved d T _ (hT (n+1)) x hx G hG)⟩)
  intro x hx G hG
  obtain ⟨⟨he,hs,hk⟩,hz⟩ := weak x hx G hG
  exact ⟨he,hs,hz,hk⟩

end
end SKSharp
