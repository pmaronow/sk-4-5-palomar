module
public import SX.Long.Interface
public import SX.Expand.Interface
public import UQClipExterior
public import UQIntegratedExterior

@[expose] public section

open MeasureTheory Set SKUpper
open scoped Classical

namespace SKSharp.LongTwig
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.CompactRow Cavity UpperFlank

abbrev O := JointName 1
abbrev X := Name O
abbrev Tree := CompactTree X
abbrev Choice := Bool × Bool × Bool × Bool

def side (c : Bool) : O := (some 0,c)
def current (c : Bool) : O := (none,c)
def seed (D : Trial) (H : ℝ) (q : Level) : JointTest 1 D.N :=
  fun w => centeredPairClipAt D H q (w (side false)) (w (side true))

def assigned (i j : ℕ) (u : Choice) (p q : Level) (V : Tree) : Prop :=
  let c := u.1
  let h := u.2.1
  let e := u.2.2.1
  let f := u.2.2.2
  q < V.sharedLevel (.inl (side c)) (mark i e) ∧
  q < V.sharedLevel (.inl (side c)) (mark j f) ∧
  p < V.sharedLevel (.inl (current h)) (mark i (!e)) ∧
  p < V.sharedLevel (.inl (current (!h))) (mark j (!f))

def payoff (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    (H : ℝ) (q : Level) (i j : ℕ) (V : Tree) : ℝ :=
  scalarFactor Q D.profile.val (pair (current false) (current true)) {i,j} V *
    productMoment D ht (seed D H q) {i,j} V

def literal (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    (H : ℝ) (i j : ℕ) (u : Choice) (p q : Level) : ℝ :=
  (jointTree (j := 1) (fun _ => q,p)).run (.ofFree D.s (freeMeasure D)) 0
    (marks i ++ marks j) fun V =>
      if assigned i j u p q V then
        clockGateProduct (hardClockGate p) (offGates O i j) V * payoff D ht Q H q i j V
      else 0

def pack (p q : Level) (u : Choice) (U V W : Tree) : Tree :=
  let c := u.1
  let h := u.2.1
  let C := if c then CompactTree.twig (.inl (side false)) else U
  let D := if c then U else CompactTree.twig (.inl (side true))
  let A := if h then W else V
  let B := if h then V else W
  let P := CompactTree.fork p (.cons A (.cons B .nil))
  .fork q (.cons C (.cons D (.cons P .nil)))

def grouped (D : Trial) (ht : 0 < D.ρ) {m : ℕ} (Q : CompactRow m)
    (H : ℝ) (i j : ℕ) (u : Choice) (p q : Level) : ℝ :=
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let c := u.1
  let h := u.2.1
  let e := u.2.2.1
  let f := u.2.2.2
  (CompactTree.twig (.inl (side c))).run w q [mark i e,mark j f] fun U =>
    (CompactTree.twig (.inl (current h))).run w p [mark i (!e)] fun V =>
      (CompactTree.twig (.inl (current (!h)))).run w p [mark j (!f)] fun W =>
        payoff D ht Q H q i j (pack p q u U V W)

def TwigLocalizationStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ), VarianceClockGeometry D →
    VarianceClockMassTransport D → ∀ (m : ℕ) (Q : CompactRow m) (H : ℝ)
      (i j : ℕ), i ≠ j → ∀ (u : Choice) (p q : Level), 0 < q → q < p → p < 1 →
      literal D ht Q H i j u p q = grouped D ht Q H i j u p q

def TwigTraceStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 → ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1)
    (hc : WeakClock D), VarianceClockMassTransport D → ∀ H : ℝ, 0 < H →
    ∀ i j : ℕ, i ≠ j → ∀ u : Choice,
    ContinuousOn (fun z : Level × Level =>
      grouped D ht.1 (ofTrial D hm ht hc) H i j u z.1 z.2)
      {z | 0 < z.2 ∧ z.2 ≤ z.1 ∧ z.1 < 1}

def TwigScalarStatement : Prop :=
  ∀ (D : Trial), VarianceClockGeometry D → VarianceClockMassTransport D →
    ∀ (i j : ℕ), i ≠ j → ∀ (u : Choice) (q : Level) (y : ℝ),
      let keep := siteMask (current false) (current true) true {i,j}
      let γ := Real.sqrt (scalarSpeed D)
      let μ := imageProfile D
      let t := varianceMap D q
      let a := cdf D q
      let S (U : Tree) := Scalar.maskedScalarTree γ μ t keep (U.retimeClocks (varianceMap D)) y
      let Z := (CompactTree.twig (.inl (side u.1))).run (.ofFree D.s (freeMeasure D)) q
        [mark i u.2.2.1,mark j u.2.2.2] S
      Z = a*Paper.parisiHessian γ μ (t,y)+a^2*Scalar.scalarMagnetization γ μ t y^2 ∧
      Z ∈ Icc 0 a

def TwigPriceStatement : Prop :=
  LongUniform fun D _ A H _ C k π =>
    ∀ (m : ℕ) (hm : 0 < m), D.N = m+1 → ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1)
      (hc : WeakClock D) (i j : ℕ), i ≠ j → ∀ u : Choice,
      let P := grouped D ht.1 (ofTrial D hm ht hc) H i j u
      let F (z : Level × Level) := P z.2 z.2 - P z.1 z.2
      Integrable (fun z => P z.2 z.2) π ∧ Integrable (fun z => P z.1 z.2) π ∧
      Integrable F π ∧
      (∫ z, |F z| ∂π) ≤ C*logSize D.N^k*(pressureBudget D.N*A^(-(3/100:ℝ)))

def TwigDecisionStatement : Prop :=
  TwigLocalizationStatement ∧ TwigTraceStatement ∧ TwigScalarStatement ∧ TwigPriceStatement

end
end SKSharp.LongTwig
