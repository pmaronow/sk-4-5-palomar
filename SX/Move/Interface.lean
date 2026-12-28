module
public import SX.Expand.Interface
public import KSitesAMoving
public import KSitesLinearRightFTC
public import ShortMixedInjectionCompare

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar

variable {m : ℕ} {O : Type} [Fintype O]

def jointSecond (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (B : Observations (Name O))
    (i l : ℕ) (v : Level) : ℝ :=
  Q.alpha/2 * linearResponseSecond D ht Q G a b (combTree (.inl a) (.inl b) v B) i l v

def jointOff (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (B : Observations (Name O))
    (i : ℕ) (v : Level) : ℝ :=
  Q.alpha/2 * linearResponseOff D ht Q G a b (combTree (.inl a) (.inl b) v B) i v

def jointSlope (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow m)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (B : Observations (Name O)) (t : Level) :=
  limUnder (𝓝[>] t) (jointSecond D ht Q G a b B 0 1)

def SplitIntegralStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (P : Type) [Fintype P] (G : (P → Configuration D.N) → ℝ) (a b : P), a ≠ b →
    IgnoresMovingPair (D := D) G a b →
    ∀ (B : Observations (Name P)) (t q : Level), t ∈ B.map Prod.fst →
    (∀ z ∈ B.map Prod.fst, z ≤ t) → t < q → q < 1 →
    let T := combTree (.inl a) (.inl b) q B
    StrictAt 0 T → T.labels = (active ∅).val →
    let Q := CompactRow.ofTrial D hn ht hc
    let ψ := (trialClockEquiv D hc).symm
    let x := (varianceMap D t : ℝ)
    let y := (varianceMap D q : ℝ)
    let Z := jointSlope D ht.1 Q G a b B t
    ∀ i l : ℕ, i ≠ l →
    let f := jointOff D ht.1 Q G a b B i
    let g := jointSecond D ht.1 Q G a b B i l
    let U := fun s : ℝ => g (ψ (kernelLevel s))
    Tendsto g (𝓝[>] t) (𝓝 Z) ∧
    Tendsto f (𝓝[>] t) (𝓝 (limUnder (𝓝[>] t) f)) ∧
    IntervalIntegrable U volume x y ∧
    (∫ s in x..y, U s) = f q - limUnder (𝓝[>] t) f

def jointInclusion (P : Type) : P ↪ P ⊕ Bool := ⟨Sum.inl, Sum.inl_injective⟩

def jointAugment {P : Type} (B : Observations (Name P)) (p : Level) :
    Observations (Name (P ⊕ Bool)) :=
  renameObservations (renameObserved (jointInclusion P)) B ++
    [(p, .inl (.inr false), .inl (.inr true))]

def jointMixedError (D : Trial) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (a b : O) (B : Observations (Name O)) (p : Level)
    (R : Finset O) (i l : ℕ)
    (K : RightFrame (Name (O ⊕ Bool)) (marks i ++ marks l)) : ℝ :=
  let e := jointInclusion O
  let H := fun w : (O ⊕ Bool) → Configuration D.N => G (w ∘ e)
  let M := projectedNames e R i
  let T := combTree (.inl (e a)) (.inl (e b)) p (renameObservations (renameObserved e) B)
  mixedOriginalResidual D ht H p (e a) (e b) i l M T -
    mixedAugmentedResidual D ht H p (e a) (e b) (.inr false) (.inr true) i l M K

def MixedOrdersStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (P : Type) [Fintype P] (G : (P → Configuration D.N) → ℝ) (a b : P), a ≠ b →
    IgnoresMovingPair (D := D) G a b →
    ∀ (B : Observations (Name P)) (p : Level), p < 1 →
    let T := combTree (.inl a) (.inl b) p B
    StrictAt 0 T → T.labels = (active ∅).val →
    ∀ (R : Finset P), (∀ f g : P → Configuration D.N, (∀ x ∈ R, f x = g x) → G f = G g) →
    ∀ (i l : ℕ), i ≠ l →
    let Q := CompactRow.ofTrial D hn ht hc
    let e := jointInclusion P
    let H := fun w : (P ⊕ Bool) → Configuration D.N => G (w ∘ e)
    let J := augmentedMixedTest D H p (.inr false) (.inr true)
    let B' := jointAugment B p
    let V := fun q => combTree (.inl (e a)) (.inl (e b)) q B'
    let Z := jointSlope D ht.1 Q J (e a) (e b) B' p
    ∃ (K : RightFrame (Name (P ⊕ Bool)) (marks i ++ marks l))
      (K' : RightFrame (Name (P ⊕ Bool)) (marks l ++ marks i)),
      (∀ q, K.treeAt q = V q ∧ K'.treeAt q = V q) ∧
      Tendsto (jointSecond D ht.1 Q J (e a) (e b) B' i l) (𝓝[>] p) (𝓝 Z) ∧
      Tendsto (jointSecond D ht.1 Q J (e a) (e b) B' l i) (𝓝[>] p) (𝓝 Z) ∧
      Q.alpha^2/8 * (combGateResponse D ht.1 Q a b G T p i l false true +
          combGateResponse D ht.1 Q a b G T p i l true false) =
        blend D * Z + Q.alpha^2/8 * (jointMixedError D ht.1 G a b B p R i l K +
          jointMixedError D ht.1 G a b B p R l i K')

def OrderedSlopeStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ j : ℕ,
    let Q := CompactRow.ofTrial D hn ht hc
    let e := jointInclusion (JointName j)
    let a := e (none,false)
    let b := e (none,true)
    ∃ Z : JointTimes j × JointTest j D.N → ℝ,
      ContinuousOn Z (jointDomain D j (· ≤ ·) ×ˢ univ) ∧
      ∀ x ∈ jointDomain D j (· < ·), ∀ G : JointTest j D.N,
        IgnoresMovingPair (D := D) G (none,false) (none,true) →
        let H := fun w : (JointName j ⊕ Bool) → Configuration D.N => G (w ∘ e)
        let J := augmentedMixedTest D H x.2 (.inr false) (.inr true)
        Z (x,G) = jointSlope D ht.1 Q J a b (jointAugment (jointPast x.1) x.2) x.2

def jointContinuation (D : Trial) (j : ℕ) (rel : Level → Level → Prop) :
    Set (JointTimes (j+1)) :=
  {x | let ts := List.ofFn x.1
       ts.Pairwise rel ∧ (∀ p ∈ ts, p ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
         x.1 (Fin.last j) ≤ x.2 ∧ x.2 < 1}

def WeakSplitIntegralStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ j : ℕ,
    let Q := CompactRow.ofTrial D hn ht hc
    let ψ := (trialClockEquiv D hc).symm
    let a : JointName (j+1) := (none,false)
    let b : JointName (j+1) := (none,true)
    let V := jointContinuation D j (· ≤ ·)
    let U := jointContinuation D j (· < ·)
    ∃ A Z : JointTimes (j+1) × JointTest (j+1) D.N → ℝ,
      ContinuousOn A (V ×ˢ univ) ∧ ContinuousOn Z (V ×ˢ univ) ∧
      (∀ x ∈ U, x.1 (Fin.last j) < x.2 → ∀ G : JointTest (j+1) D.N,
        IgnoresMovingPair (D := D) G a b → ∀ i l : ℕ, i ≠ l →
        A (x,G) = jointOff D ht.1 Q G a b (jointPast x.1) i x.2 ∧
        Z (x,G) = jointSecond D ht.1 Q G a b (jointPast x.1) i l x.2) ∧
      ∀ x ∈ V, ∀ G : JointTest (j+1) D.N, IgnoresMovingPair (D := D) G a b →
        let t := x.1 (Fin.last j)
        let r := (varianceMap D t : ℝ)
        let s := (varianceMap D x.2 : ℝ)
        let f := fun y : ℝ => Z ((x.1,ψ (kernelLevel y)),G)
        IntervalIntegrable f volume r s ∧
        (∫ y in r..s, f y) = A (x,G) - A ((x.1,t),G)

def MoveStatement : Prop :=
  SplitIntegralStatement ∧ MixedOrdersStatement ∧ OrderedSlopeStatement ∧ WeakSplitIntegralStatement

theorem move_of_parts (h : SplitIntegralStatement) (m : MixedOrdersStatement)
    (s : OrderedSlopeStatement) (w : WeakSplitIntegralStatement) : MoveStatement := ⟨h,m,s,w⟩

end
end SKSharp
