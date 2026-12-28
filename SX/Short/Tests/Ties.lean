module
public import SX.Short.Interface
public import SX.Move.Interface
public import UShortHistoryStage
public import UQClipExterior

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

structure ShortTieCharts (D : Trial) where
  terms : ∀ j, JointTimes j × JointTest j D.N → Fin 8 → ℝ
  off : ∀ j, JointTimes j × JointTest j D.N → ℝ
  slope : ∀ j, JointTimes j × JointTest j D.N → ℝ
  mixed : ∀ j, JointTimes j × JointTest j D.N → ℝ

def shortTieIgnores (D : Trial) {j : ℕ} (G : JointTest j D.N) : Prop :=
  IgnoresMovingPair (D := D) G (none,false) (none,true)

def shortTiePool : Labels := Finset.range 5

def shortTieEarlier {j : ℕ} (a : JointName j) : JointName (j+1) :=
  (a.1.map Fin.castSucc, a.2)

def shortTieAppend {j : ℕ} (x : JointTimes j) : Fin (j+1) → Level :=
  Fin.snoc x.1 x.2

def shortTieChild (D : Trial) {j : ℕ} (G : JointTest j D.N) (p : Level) (W : ℝ) :
    JointTest (j+1) D.N :=
  fun w => G (w ∘ shortTieEarlier) *
    (overlap D.N (w (some (Fin.last j),false)) (w (some (Fin.last j),true)) -
      expectedSelfOverlap D p) / W

def shortTieCenter (D : Trial) (ht : 0 < D.ρ) {j : ℕ} (x : JointTimes j)
    (G : JointTest j D.N) : JointTest j D.N :=
  fun w => G w - jointExpect D ht (jointTree x) G

def shortTieError (D : Trial) (T : ShortTieCharts D) (j : ℕ)
    (y : JointTimes j × JointTest j D.N) : ℝ :=
  T.terms j y 4 - blend D * T.mixed j y

def ShortTieStrictError (D : Trial) (ht : 0 < D.ρ) (α : ℝ) {j : ℕ} (x : JointTimes j)
    (G : JointTest j D.N) (e : ℝ) : Prop :=
  let a : JointName j := (none,false)
  let b : JointName j := (none,true)
  let R := Finset.univ.filter (fun s : JointName j => s.1.isSome)
  ∃ E : ℕ → ℕ → ℝ,
    (∀ i l, i ≠ l →
      ∃ K : RightFrame (Name (JointName j ⊕ Bool)) (marks i ++ marks l),
        (∀ q, K.treeAt q = combTree (.inl (.inl a)) (.inl (.inl b)) q
          (jointAugment (jointPast x.1) x.2)) ∧
        E i l = jointMixedError D ht G a b (jointPast x.1) x.2 R i l K) ∧
    e = α^2/8 * poolAverage shortTiePool 2 (fun A =>
      let i := combMark A
      let l := combMark (A.erase i)
      E i l + E l i)

def ShortTieIntegral (D : Trial) (hc : WeakClock D) (T : ShortTieCharts D)
    {j : ℕ} (v : Fin j → Level) (G : JointTest j D.N) (t p : Level) : Prop :=
  let ψ := (trialClockEquiv D hc).symm
  let f := fun y : ℝ => T.slope j ((v,ψ (kernelLevel y)),G)
  let a := (varianceMap D t : ℝ)
  let b := (varianceMap D p : ℝ)
  IntervalIntegrable f volume a b ∧
    (∫ y in a..b, f y) = T.off j ((v,p),G) - T.off j ((v,t),G)

def ShortTieReady (D : Trial) (m : ℕ) (hm : 0 < m) (ht : D.ρ ∈ Ioo (0:ℝ) 1)
    (hc : WeakClock D) (T : ShortTieCharts D) : Prop :=
  let Q := CompactRow.ofTrial D hm ht hc
  ∀ n : ℕ,
    let j := n+1
    let U := jointDomain D j (· < ·)
    let V := jointDomain D j (· ≤ ·)
    let C := jointContinuation D n (· ≤ ·)
    let a : JointName j := (none,false)
    let b : JointName j := (none,true)
    V ⊆ closure U ∧
    ContinuousOn (T.terms j) (V ×ˢ univ) ∧
    ContinuousOn (T.mixed j) (V ×ˢ univ) ∧
    ContinuousOn (T.off j) (C ×ˢ univ) ∧
    ContinuousOn (T.slope j) (C ×ˢ univ) ∧
    (∀ x ∈ U, ∀ G,
      T.terms j (x,G) = jointTerms D ht.1 Q shortTiePool 4 x G ∧
      (shortTieIgnores D G → ShortTieStrictError D ht.1 Q.alpha x G (shortTieError D T j (x,G)))) ∧
    (∀ x ∈ jointContinuation D n (· < ·), x.1 (Fin.last n) < x.2 →
      ∀ G, shortTieIgnores D G → ∀ i l, i ≠ l →
        T.off j (x,G) = jointOff D ht.1 Q G a b (jointPast x.1) i x.2 ∧
        T.slope j (x,G) = jointSecond D ht.1 Q G a b (jointPast x.1) i l x.2) ∧
    (∀ x ∈ C, ∀ G, shortTieIgnores D G →
      ShortTieIntegral D hc T x.1 G (x.1 (Fin.last n)) x.2) ∧
    (∀ x ∈ V, ∀ G, shortTieIgnores D G →
      T.terms j (x,G) 1 = T.off j (x,G) ∧
      (∀ c : ℝ, T.off j (x,fun w => G w-c) = T.off j (x,G)) ∧
      (∀ W : ℝ, 0 < W →
        T.mixed j (x,G) = W*T.slope (j+1) ((shortTieAppend x,x.2),shortTieChild D G x.2 W)) ∧
      (∀ c : ℝ, T.off j (x,fun w => c * G w) = c * T.off j (x,G)))

def ShortTieTraceStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement →
    ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
      ∃ T, ShortTieReady D m hm ht hc T

def shortTieMark (η : Measure Level) (r A : ℝ) (z : Level × Level) (m : ℕ)
    (b : Bool) : Level :=
  rankMark η (upperChoiceShift r A m b) (pairRank η z)

def shortTieVariation (D : Trial) (hc : WeakClock D) (T : ShortTieCharts D)
    {j : ℕ} (v : Fin j → Level) (G : JointTest j D.N) (s p p' : Level) : ℝ :=
  let ψ := (trialClockEquiv D hc).symm
  let f := fun y : ℝ => T.slope j ((v,ψ (kernelLevel y)),G) - T.slope j ((v,s),G)
  ∫ y in (varianceMap D p : ℝ)..(varianceMap D p' : ℝ), f y

def ShortTieStep (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D) (T : ShortTieCharts D)
    {j : ℕ} (v : Fin j → Level) (G : JointTest j D.N) (s : Level)
    (p : Bool → Level) (δ W : ℝ) : Prop :=
  let P := shortTieCenter D ht (v,s) G
  let Z := T.slope j ((v,s),G)
  let E := shortTieVariation D hc T v G s (p false) (p true) / δ
  (∀ c, (v,p c) ∈ jointDomain D j (· ≤ ·) ∧
    jointExpect D ht (jointTree (v,p c)) G = jointExpect D ht (jointTree (v,s)) G ∧
    ShortTieIntegral D hc T v G s (p c) ∧
    T.terms j ((v,p c),P) 4 =
      blend D * W * T.slope (j+1) ((shortTieAppend (v,p c),p c),shortTieChild D P (p c) W) +
        shortTieError D T j ((v,p c),P)) ∧
  T.terms j ((v,p true),P) 1 - T.terms j ((v,p false),P) 1 = δ*(Z+E)

def ShortTieTwoSteps (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D) (T : ShortTieCharts D)
    {j : ℕ} (v : Fin j → Level) (G : JointTest j D.N) (s : Level)
    (p : ℕ → Bool → Level) (δ : ℕ → ℝ) (W : ℝ) : Prop :=
  ShortTieStep D ht hc T v G s (p 0) (δ 0) W ∧
  ∀ b, let t := p 0 b
       let P := shortTieCenter D ht (v,s) G
       ShortTieStep D ht hc T (shortTieAppend (v,t)) (shortTieChild D P t W) t (p 1) (δ 1) W

def shortTieClip (D : Trial) (H : ℝ) (q : Level) : JointTest 1 D.N :=
  fun w => centeredPairClipAt D H q (w (some 0,false)) (w (some 0,true))

def shortTieMixed (D : Trial) (H W : ℝ) (q u : Level) : JointTest 2 D.N :=
  shortTieChild D (shortTieClip D H q) u (H*W)

def shortTieLinearValue (D : Trial) (T : ShortTieCharts D) (H : ℝ) (q : Level) : ℝ :=
  T.slope 1 ((![q],q),fun w => shortTieClip D H q w / H)

def shortTieMixedValue (D : Trial) (T : ShortTieCharts D) (H W : ℝ) (q u : Level) : ℝ :=
  T.slope 2 ((![q,u],u),shortTieMixed D H W q u)

def shortTieSignedValue (D : Trial) (T : ShortTieCharts D) (H W : ℝ)
    (z : Level × Level) : ℝ :=
  shortTieMixedValue D T H W z.2 z.2 - shortTieMixedValue D T H W z.2 z.1

def shortTieRemainder (D : Trial) (T : ShortTieCharts D) (H : ℝ) (q u : Level) : ℝ :=
  let G := shortTieClip D H q
  let y : JointTimes 1 × JointTest 1 D.N := ((![q],u),G)
  let R := T.terms 1 y
  let X := clippedCovarianceAt D H u q
  let restoration := X - ∑ i, R i
  R 3 + shortTieError D T 1 y + R 5 + R 6 + R 7 + restoration +
    (multiplierGap D u - oneSpinGap D u)*X

def shortTieSignedRemainder (D : Trial) (hc : WeakClock D) (T : ShortTieCharts D) (H : ℝ)
    (z : Level × Level) : ℝ :=
  let q := z.2
  let G := fun w => shortTieClip D H q w / H
  shortTieRemainder D T H q q - shortTieRemainder D T H q z.1 -
    H * shortTieVariation D hc T ![q] G q q z.1

def ShortTiePairAt (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D) (T : ShortTieCharts D)
    (η : Measure Level) (r A H W : ℝ) (z : Level × Level) : Prop :=
  let q := z.2
  let t := z.1
  let p := shortTieMark η r A z
  let δ := fun m => shortClockGap D η (pairRank η) r A m z
  let F := shortTieClip D H q
  let G := fun w => F w / H
  let a := shortTieLinearValue D T H q
  let b := shortTieSignedValue D T H W z
  let Δ := (varianceMap D t : ℝ) - (varianceMap D q : ℝ)
  0 < Δ ∧ Δ ≤ H ∧ 0 < δ 0 ∧ 0 < δ 1 ∧
  ShortTieIntegral D hc T ![q] G q t ∧
  ShortTieTwoSteps D ht hc T ![q] G q p δ W ∧
  (∀ u ∈ ({q,t} : Set Level),
    jointExpect D ht (jointTree (![q],u)) F = 0 ∧
    jointExpect D ht (jointTree (![q],u)) (timesOverlap F (none,false) (none,true)) =
      clippedCovarianceAt D H u q ∧
    jointExpect D ht (jointTree (![q,u],u)) (shortTieMixed D H W q u) =
      clippedCovarianceAt D H u q / (H*W) ∧
    T.terms 1 ((![q],u),F) 4 =
      blend D * (H*W) * shortTieMixedValue D T H W q u +
        shortTieError D T 1 ((![q],u),F) ∧
    ShortTieTwoSteps D ht hc T ![q,u] (shortTieMixed D H W q u) u p δ W) ∧
  shortCovarianceDifference D H (multiplierGap D) z =
    -(H*Δ)*a + blend D * (H*W)*b + shortTieSignedRemainder D hc T H z

def ShortTiePairStatement : Prop :=
  NormalizeStatement → ExpandStatement → MoveStatement →
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m), D.N = m+1 →
  ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
  ∀ T, ShortTieReady D m hm ht hc T →
  ∀ (η : Measure Level) [IsFiniteMeasure η] (π : Measure (Level × Level))
    (S : Set Level) (B r A : ℝ) (d : ℕ), 0 < r → 16 ≤ A → 1 ≤ d →
    let H := rankWidth r A
    let W := UpperFlank.width r A
    let χ := selectedPairList π (pairRank η) η r A d 0
    let a := fun z : Level × Level => shortTieLinearValue D T H z.2
    let b := shortTieSignedValue D T H W
    let J := shortTieSignedRemainder D hc T H
    (∀ᵐ q ∂η, q ∈ Ioo (0:Level) 1 ∩ freeSupport D) →
    ActualOrderedGeometry D η S H W B π →
    SelectedHistoryGeometry η π χ r A W d 0 →
    (∀ᵐ z ∂χ,
      let p := shortTieMark η r A z
      z.1 < p 0 false ∧ p 0 true < p 1 false) →
    (∀ i ≤ 1, ∀ᵐ z ∂χ, upperShift r A i ≤ shortClockGap D η (pairRank η) r A i z) →
    (∀ᵐ z ∂χ, ShortTiePairAt D ht.1 hc T η r A H W z) ∧
    Integrable a χ ∧ Integrable b χ ∧ Integrable J χ ∧
    (∫ z, shortCovarianceDifference D H (multiplierGap D) z ∂χ) ≤
      H*(H*listAbs χ a)+(H*W)*listAbs χ b+(∫ z, J z ∂χ)

def ShortTieExteriorStatement : Prop :=
  ∀ (X : Type) (D : Trial), 2 ≤ D.N → 0 < D.ρ →
    VarianceClockGeometry D → VarianceClockMassTransport D →
    (∀ q, freeMeasure D {q} = 0) →
    ∀ (q p b : Level) (u v H L : ℝ), q ≤ p → q < b → 0 < u → 0 < v →
      u ≤ (b:ℝ)-(q:ℝ) → v ≤ cdf D q →
      expectedSelfOverlap D p - expectedSelfOverlap D q ≤ H → 0 ≤ L →
      ∀ (old x y : X) (keep : X → Bool), keep old = false → keep x = true → keep y = true →
      ∀ z : ℝ,
      let R := (4320*H)/(clockMass D.N D.β D.ρ*v^2*u)
      let T := 8*physicalThermalSquare D q+2*R
      let S (U : CompactTree X) := maskedScalarTree (siteScalarBeta D) (imageProfile D)
        (varianceMap D q) keep (U.retimeClocks (varianceMap D)) z
      |(CompactTree.twig old).run (.ofFree D.s (freeMeasure D)) q [x,y]
        (fun U => sameChildPhysical D q p b old x y (clippedExteriorWeight D L q) U*S U)| ≤
        (2*L)*(T*(cdf D q+40000*(freeMeasure D).real (Ioc q b))+20000*Real.sqrt R*Real.sqrt T)

end
end SKSharp
