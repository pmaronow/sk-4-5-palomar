module
public import SX.Short.Statements.TiesPair

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

theorem shortTieStep_of_integrals (domain : ShortTieDomainStatement)
    (prim : ShortTiePrimitiveStatement) : ShortTieStepStatement := by
  intro spine d T ready n v G s p δ W ends hW
  obtain ⟨_,_,_,_,_,_,_,integral,agree⟩ := ready n
  let P := shortTieCenter d.D d.ht.1 (v,s) G
  have hP : shortTieIgnores d.D P := by
    intro a b hab
    exact congrArg (· - _) (ends.ignores a b hab)
  have ints (b : Bool) : ShortTieIntegral d.D d.hc T v G s (p b) := by
    rw [← ends.last]
    exact integral _ ((domain d.D n).1 (ends.top b)) G ends.ignores
  have hN : 2 ≤ d.D.N := by rw [d.hN]; exact Nat.succ_le_succ d.hm
  have read := spine d.D d.ht hN d.hc d.mass (n+1)
  constructor
  · intro b
    refine ⟨ends.top b,?_,ints b,?_⟩
    · exact (read _ (ends.top b) G ends.ignores).2.1.trans
        (read _ ends.bottom G ends.ignores).2.1.symm
    · have hz := (agree _ (ends.top b) P hP).2.2.1 W hW
      change T.terms (n+1) ((v,p b),P) 4 = _ + shortTieError _ _ _ ((v,p b),P)
      unfold shortTieError
      rw [hz, mul_assoc (blend d.D) W]
      exact (add_sub_cancel _ _).symm
  · have hoff (b : Bool) : T.terms (n+1) ((v,p b),P) 1 = T.off (n+1) ((v,p b),G) :=
      (agree _ (ends.top b) P hP).1.trans ((agree _ (ends.top b) G ends.ignores).2.1 _)
    change T.terms (n+1) ((v,p true),P) 1 - T.terms (n+1) ((v,p false),P) 1 = _
    rw [hoff,hoff,prim d T _ v G s _ _ (ints false) (ints true),← ends.gap.2,mul_add,
      mul_div_cancel₀ _ ends.gap.1.ne']

theorem shortTiePoint_of_parts (domain : ShortTieDomainStatement)
    (seeds : ShortTieSeedsStatement) (nest : ShortTieNestStatement)
    (prim : ShortTiePrimitiveStatement) (average : ShortTieAverageStatement)
    (moments : ShortTieMomentsStatement) (retained : ShortTieRetainedStatement)
    (balance : ShortTieBalanceStatement) : ShortTiePointStatement := by
  intro ex d T ready η r A H W hH hW z win
  let q := z.2
  let t := z.1
  let p := shortTieMark η r A z
  let δ := fun i => shortClockGap d.D η (pairRank η) r A i z
  let F := shortTieClip d.D H q
  let G := fun w => F w / H
  have step := shortTieStep_of_integrals domain prim ex.2.2.1 d T ready
  have twice (n : ℕ) (v : Fin (n+1) → Level) (J : JointTest (n+1) d.D.N)
      (s : Level) (h : ShortTieStart d.D v J s t) :
      ShortTieTwoSteps d.D d.ht.1 d.hc T v J s p δ W := by
    obtain ⟨h₀,h₁⟩ := nest d η r A H W z win n v J s h
    exact ⟨step _ _ _ _ _ _ W h₀ hW, fun b => step _ _ _ _ _ _ W (h₁ b) hW⟩
  obtain ⟨lin,hF,old⟩ := seeds d.D H W q t win.earlier win.later win.pair
  have atU (u : Level) (hu : u ∈ ({q,t} : Set Level)) :
      ShortTieMoments d H W q u ∧ ShortTieClipGate d.D T H W q u ∧
        ShortTieClipBalance d.D T H W q u := by
    obtain ⟨hx,hy⟩ := old u hu
    have hm := moments ex.2.2.1 d H W hH hW q u hx hy.1 hF hy.2.2.1 (average d H W hH hW q u hx)
    have hr := retained ex.2.2.2.1 ex.2.2.2.2 d T ready H W hH q u hx hF hm
    exact ⟨hm,balance d T ready H W hH hW q u hx hF hr.1 hr.2⟩
  obtain ⟨_,_,_,_,_,_,_,integral,_⟩ := ready 0
  have hq : q ∈ ({q,t} : Set Level) := by simp
  have ht : t ∈ ({q,t} : Set Level) := by simp
  have ints (u : Level) (hu : u ∈ ({q,t} : Set Level)) : ShortTieIntegral d.D d.hc T ![q] G q u :=
    integral _ ((domain d.D 0).1 (old u hu).1) G lin.2.2.1
  refine ⟨win.span.1,win.span.2,(win.gap 0 (by norm_num)).1,(win.gap 1 le_rfl).1,
    ints t ht,twice 0 ![q] G q lin,?_,?_⟩
  · intro u hu
    obtain ⟨⟨h₁,h₂,h₃⟩,h₄,_⟩ := atU u hu
    exact ⟨h₁,h₂,h₃,h₄,twice 1 ![q,u] _ u (old u hu).2⟩
  · have h₁ := (atU q hq).2.2
    have h₂ := (atU t ht).2.2
    unfold ShortTieClipBalance at h₁ h₂
    unfold shortCovarianceDifference shortOrderedCovariance shortTieSignedValue
      shortTieSignedRemainder shortTieLinearValue
    have h₃ := prim d T 1 ![q] G q q t (ints q hq) (ints t ht)
    dsimp only [G,F,q,t] at h₁ h₂ h₃ ⊢
    rw [h₁,h₂]
    linear_combination -H * h₃

end
end SKSharp
