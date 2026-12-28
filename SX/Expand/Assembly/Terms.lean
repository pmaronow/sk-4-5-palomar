module
public import SX.Expand.Statements.Terms

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.Placement Heat.Sites Heat.CompactRow Heat.MarkedNames Cavity Thermal

namespace ExpExtends
variable {D : Trial} {j : ℕ} {f g : ExpParameters D j → ℝ}

theorem changeFun (h : ExpExtends D f) (e : ∀ z, f z = g z) : ExpExtends D g :=
  (funext e : f = g) ▸ h

theorem scale (c : ℝ) (h : ExpExtends D f) : ExpExtends D (fun z => c * f z) := by
  obtain ⟨F,hF,e⟩ := h
  exact ⟨_,continuous_const.mul hF,fun x hx G => congrArg (c * ·) (e x hx G)⟩

theorem divide (c : ℝ) (h : ExpExtends D f) : ExpExtends D (fun z => f z / c) := by
  obtain ⟨F,hF,e⟩ := h
  exact ⟨_,hF.div_const c,fun x hx G => congrArg (· / c) (e x hx G)⟩

theorem add (h : ExpExtends D f) (k : ExpExtends D g) : ExpExtends D (fun z => f z + g z) := by
  obtain ⟨F,hF,e⟩ := h
  obtain ⟨G,hG,d⟩ := k
  exact ⟨_,hF.add hG,fun x hx H => congrArg₂ (· + ·) (e x hx H) (d x hx H)⟩

theorem sub (h : ExpExtends D f) (k : ExpExtends D g) : ExpExtends D (fun z => f z - g z) := by
  obtain ⟨F,hF,e⟩ := h
  obtain ⟨G,hG,d⟩ := k
  exact ⟨_,hF.sub hG,fun x hx H => congrArg₂ (· - ·) (e x hx H) (d x hx H)⟩

end ExpExtends

theorem expTraceSum : ExpTraceSumStatement := by
  intro D j ι s f h
  unfold ExpExtends at h
  choose F hc he using h
  exact ⟨fun z => ∑ i ∈ s, F i z,continuous_finsetSum _ (fun i _ => hc i),
    fun x hx G => Finset.sum_congr rfl (fun i _ => he i x hx G)⟩

theorem expPoolTrace (sum : ExpTraceSumStatement) : ExpPoolTraceStatement := by
  intro D j pool k f h
  exact (sum D j _ (pool.powersetCard k) f h).scale (pool.card.choose k : ℝ)⁻¹

theorem expProductGate : ExpProductGateStatement := by
  intro D ht m Q j A z
  simp only [expGate,gatedProductRun,clockGateProduct,List.map_nil,List.prod_nil,one_mul,
    productResponse]

theorem expOffGate : ExpOffGateStatement := by
  intro D ht m Q j i z
  unfold expGate gatedProductRun linearResponseOff
  congr 1
  funext U
  rw [productMoment_one_eq_observedCharge,mul_comm (scalarFactor ..)]
  rfl

theorem expProductTrace (gate : ExpGateTraceStatement) (prod : ExpProductGateStatement) :
    ExpProductTraceStatement := by
  intro D ht hν m Q j A
  exact (gate D ht hν m Q j A [] (tags marks A)).changeFun (prod D ht m Q j A)

theorem expTaylorTrace (prod : ExpProductTraceStatement) (avg : ExpPoolTraceStatement) :
    ExpTaylorTraceStatement := by
  intro D ht hν m Q j h pool
  let f (A : Labels) (z : ExpParameters D j) := (Q.alpha/2)^A.card *
    productResponse D ht Q z.2 (pair (none,false) (none,true)) (jointTree z.1) A
  exact (avg D j pool h f (fun A => (prod D ht hν m Q j A).scale _)).divide h.factorial

theorem expPolynomialEntries (taylor : ExpTaylorTraceStatement) (sum : ExpTraceSumStatement) :
    ExpPolynomialEntriesStatement := by
  intro D ht hν m Q j k pool E
  have h (d : ℕ) := taylor D ht hν m Q j d pool
  refine ⟨?_,h 3,?_⟩
  · exact (h 0).changeFun fun z => combTaylor_zero D ht Q (none,false) (none,true)
      z.2 (jointTree z.1) pool
  · exact sum D j ℕ (Finset.range (k-3)) (fun d z =>
      combTaylorTerm D ht Q (none,false) (none,true) z.2 (jointTree z.1) pool (4+d))
      (fun d => h (4+d))

theorem expLinearEntries (gate : ExpGateTraceStatement) (off : ExpOffGateStatement)
    (prod : ExpProductTraceStatement) (avg : ExpPoolTraceStatement) : ExpLinearEntriesStatement := by
  intro D ht hν m Q j k pool E
  let a : JointName j := (none,false)
  let b : JointName j := (none,true)
  let f (A : Labels) (z : ExpParameters D j) :=
    linearResponseOff D ht Q z.2 a b (jointTree z.1) (combMark A) z.1.2
  let g (A : Labels) (z : ExpParameters D j) :=
    linearResponse D ht Q z.2 (pair a b) (jointTree z.1) (combMark A)
  have hf (A : Labels) : ExpExtends D (f A) :=
    (gate D ht hν m Q j {combMark A} [pairClockGate (combMark A) false] (marks (combMark A))).changeFun
      (off D ht m Q j (combMark A))
  have hg (A : Labels) : ExpExtends D (g A) :=
    (prod D ht hν m Q j {combMark A}).changeFun fun z =>
      productResponse_singleton Q D ht z.2 (pair a b) (jointTree z.1) (combMark A)
  exact ⟨(avg D j pool 1 f hf).scale (Q.alpha/2),
    (avg D j pool 1 (fun A z => g A z - f A z) (fun A => (hg A).sub (hf A))).scale (Q.alpha/2)⟩

theorem expQuadraticEntries (gate : ExpGateTraceStatement) (avg : ExpPoolTraceStatement) :
    ExpQuadraticEntriesStatement := by
  intro D ht hν m Q j k pool E
  let a : JointName j := (none,false)
  let b : JointName j := (none,true)
  let i (A : Labels) := combMark A
  let l (A : Labels) := combMark (A.erase (i A))
  let f (A : Labels) (z : ExpParameters D j) :=
    offResponse D ht Q a b z.2 (i A) (l A) z.1.2 (jointTree z.1)
  let g (p q : Bool) (A : Labels) (z : ExpParameters D j) :=
    combGateResponse D ht Q a b z.2 (jointTree z.1) z.1.2 (i A) (l A) p q
  have hf (A : Labels) : ExpExtends D (f A) :=
    gate D ht hν m Q j {i A,l A} (offGates _ (i A) (l A)) (tags marks {i A,l A})
  have hg (p q : Bool) (A : Labels) : ExpExtends D (g p q A) :=
    gate D ht hν m Q j {i A,l A} [pairClockGate (i A) p,pairClockGate (l A) q]
      (if p && !q then marks (l A) ++ marks (i A) else marks (i A) ++ marks (l A))
  exact ⟨(avg D j pool 2 f hf).scale (Q.alpha^2/8),
    (avg D j pool 2 (fun A z => g false true A z + g true false A z)
      (fun A => (hg false true A).add (hg true false A))).scale (Q.alpha^2/8),
    (avg D j pool 2 (g true true) (hg true true)).scale (Q.alpha^2/8)⟩

theorem expVectorTrace (base : ExpPolynomialEntriesStatement) (lin : ExpLinearEntriesStatement)
    (quad : ExpQuadraticEntriesStatement) : ExpVectorTraceStatement := by
  intro D ht hν m Q j k pool
  obtain ⟨h₀,h₆,h₇⟩ := base D ht hν m Q j k pool
  obtain ⟨h₁,h₂⟩ := lin D ht hν m Q j k pool
  obtain ⟨h₃,h₄,h₅⟩ := quad D ht hν m Q j k pool
  have h (i : Fin 8) : ExpEntry D ht Q j k pool i := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
  unfold ExpEntry ExpExtends at h
  choose R hc he using h
  exact ⟨fun z i => R i z, continuous_pi hc, fun x hx G => funext fun i => he i x hx G⟩

end
end SKSharp
