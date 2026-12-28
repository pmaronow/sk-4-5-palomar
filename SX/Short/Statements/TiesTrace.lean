module
public import SX.Short.Tests.Ties

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

structure ShortTieData where
  D : Trial
  m : ℕ
  hm : 0 < m
  hN : D.N = m + 1
  ht : D.ρ ∈ Ioo (0:ℝ) 1
  hc : WeakClock D
  mass : VarianceClockMassTransport D

def ShortTieData.row (d : ShortTieData) : CompactRow d.m :=
  CompactRow.ofTrial d.D d.hm d.ht d.hc

abbrev ShortTieData.ready (d : ShortTieData) (T : ShortTieCharts d.D) :=
  ShortTieReady d.D d.m d.hm d.ht d.hc T

def shortTieInjected (D : Trial) {j : ℕ} (G : JointTest j D.N) (p : Level) :
    ((JointName j ⊕ Bool) → Configuration D.N) → ℝ :=
  augmentedMixedTest D (fun w => G (w ∘ jointInclusion (JointName j))) p (.inr false) (.inr true)

def shortTieRight (d : ShortTieData) {j : ℕ} (x : JointTimes j)
    (G : JointTest j d.D.N) (v : Level) : ℝ :=
  jointSecond d.D d.ht.1 d.row (shortTieInjected d.D G x.2)
    (.inl (none,false)) (.inl (none,true)) (jointAugment (jointPast x.1) x.2) 0 1 v

structure ShortTieCore (d : ShortTieData) (T : ShortTieCharts d.D) (n : ℕ) : Prop where
  dense : jointDomain d.D (n+1) (· ≤ ·) ⊆ closure (jointDomain d.D (n+1) (· < ·))
  termsCont : ContinuousOn (T.terms (n+1)) (jointDomain d.D (n+1) (· ≤ ·) ×ˢ univ)
  termsEq : ∀ x ∈ jointDomain d.D (n+1) (· < ·), ∀ G,
    T.terms (n+1) (x,G) = jointTerms d.D d.ht.1 d.row shortTiePool 4 x G
  mixedCont : ContinuousOn (T.mixed (n+1)) (jointDomain d.D (n+1) (· ≤ ·) ×ˢ univ)
  mixedEq : ∀ x ∈ jointDomain d.D (n+1) (· < ·), ∀ G, shortTieIgnores d.D G →
    T.mixed (n+1) (x,G) = limUnder (𝓝[>] x.2) (shortTieRight d x G)
  offCont : ContinuousOn (T.off (n+1)) (jointContinuation d.D n (· ≤ ·) ×ˢ univ)
  slopeCont : ContinuousOn (T.slope (n+1)) (jointContinuation d.D n (· ≤ ·) ×ˢ univ)
  strict : ∀ x ∈ jointContinuation d.D n (· < ·), x.1 (Fin.last n) < x.2 →
    ∀ G, shortTieIgnores d.D G → ∀ i l, i ≠ l →
      T.off (n+1) (x,G) = jointOff d.D d.ht.1 d.row G (none,false) (none,true)
        (jointPast x.1) i x.2 ∧
      T.slope (n+1) (x,G) = jointSecond d.D d.ht.1 d.row G (none,false) (none,true)
        (jointPast x.1) i l x.2
  integral : ∀ x ∈ jointContinuation d.D n (· ≤ ·), ∀ G, shortTieIgnores d.D G →
    ShortTieIntegral d.D d.hc T x.1 G (x.1 (Fin.last n)) x.2

def ShortTieCoreStatement : Prop :=
  OrderedTraceStatement → OrderedSlopeStatement → WeakSplitIntegralStatement →
    ∀ d : ShortTieData, ∃ T, ∀ n, ShortTieCore d T n

def ShortTieDomainStatement : Prop :=
  ∀ (D : Trial) (n : ℕ),
    (jointDomain D (n+1) (· ≤ ·) ⊆ jointContinuation D n (· ≤ ·)) ∧
    ∀ x ∈ jointDomain D (n+1) (· < ·),
      x ∈ jointContinuation D n (· < ·) ∧ x.1 (Fin.last n) < x.2

def ShortTieGrowthStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (hm : 0 < m) (ht : D.ρ ∈ Ioo (0:ℝ) 1)
    (hc : WeakClock D) (T : ShortTieCharts D), ShortTieReady D m hm ht hc T →
    ∀ j : ℕ, 0 < j →
    let Q := CompactRow.ofTrial D hm ht hc
    let U := jointDomain D j (· < ·)
    let V := jointDomain D j (· ≤ ·)
    ContinuousOn (T.terms j) (V ×ˢ univ) ∧
    (∀ x ∈ U, ∀ G, T.terms j (x,G) = jointTerms D ht.1 Q shortTiePool 4 x G) ∧
    ContinuousOn (T.slope j) (V ×ˢ univ) ∧
    (∀ x ∈ U, ∀ G, shortTieIgnores D G →
      T.slope j (x,G) = jointSecond D ht.1 Q G (none,false) (none,true) (jointPast x.1) 0 1 x.2)

def ShortTieNamed {j : ℕ} (x : JointTimes j) : Prop :=
  StrictAt 0 (jointTree x) ∧ (jointTree x).labels = (active ∅).val ∧ x.2 < 1

def ShortTieNamesStatement : Prop :=
  ∀ (D : Trial) (j : ℕ), ∀ x ∈ jointDomain D j (· < ·), ShortTieNamed x

def ShortTiePoolStatement : Prop :=
  MixedOrdersStatement → ∀ (d : ShortTieData) (T : ShortTieCharts d.D) (n : ℕ),
    ShortTieCore d T n → ∀ x ∈ jointDomain d.D (n+1) (· < ·), ShortTieNamed x →
      ∀ G, shortTieIgnores d.D G →
        ShortTieStrictError d.D d.ht.1 d.row.alpha x G (shortTieError d.D T (n+1) (x,G)) ∧
        Tendsto (shortTieRight d x G) (𝓝[>] x.2) (𝓝 (T.mixed (n+1) (x,G)))

def shortTieExtend {j : ℕ} : (JointName j ⊕ Bool) → JointName (j+1)
  | .inl a => shortTieEarlier a
  | .inr b => (some (Fin.last j),b)

def ShortTieAttachStatement : Prop :=
  ∀ (D : Trial) (j : ℕ), ∀ x ∈ jointDomain D j (· < ·),
    ∀ v : Level, x.2 < v → v < 1 →
    let A := jointAugment (jointPast x.1) x.2
    let e := shortTieExtend (j := j)
    let U := combTree (.inl (.inl (none,false))) (.inl (.inl (none,true))) v A
    let y := (shortTieAppend x,v)
    Function.Bijective e ∧
    renameObservations (renameObserved e) A = jointPast y.1 ∧
    StrictAt 0 U ∧ U.labels = (active ∅).val ∧
    y ∈ jointContinuation D j (· < ·) ∧ y ∈ jointContinuation D j (· ≤ ·) ∧
    y.1 (Fin.last j) < v ∧
    ∀ G, shortTieIgnores D G → ∀ W : ℝ, 0 < W →
      shortTieIgnores D (shortTieChild D G x.2 W) ∧
      ∀ w, shortTieInjected D G x.2 (w ∘ e) = W * shortTieChild D G x.2 W w

def ShortTieRenameStatement : Prop :=
  ∀ (d : ShortTieData) (P R : Type) [Fintype P] [Fintype R]
    (e : P → R), Function.Bijective e →
    ∀ (a b : P), a ≠ b → ∀ (B : Observations (Name P)) (v : Level),
    let U := combTree (.inl a) (.inl b) v B
    StrictAt 0 U → U.labels = (active ∅).val →
    ∀ (G : (P → Configuration d.D.N) → ℝ) (J : (R → Configuration d.D.N) → ℝ)
      (W : ℝ), (∀ w, G (w ∘ e) = W * J w) →
      jointSecond d.D d.ht.1 d.row G a b B 0 1 v =
        W * jointSecond d.D d.ht.1 d.row J (e a) (e b)
          (renameObservations (renameObserved e) B) 0 1 v

def ShortTieMovingAt (d : ShortTieData) (T : ShortTieCharts d.D) {j : ℕ}
    (x : JointTimes j) (G : JointTest j d.D.N) : Prop :=
  ∀ W : ℝ, 0 < W → ∀ v : Level, x.2 < v → v < 1 →
    (shortTieAppend x,v) ∈ jointContinuation d.D j (· ≤ ·) ∧
    shortTieRight d x G v =
      W*T.slope (j+1) ((shortTieAppend x,v),shortTieChild d.D G x.2 W)

def ShortTieMovingStatement : Prop :=
  ∀ (d : ShortTieData) (T : ShortTieCharts d.D) (j : ℕ), ShortTieCore d T j →
    ∀ x ∈ jointDomain d.D j (· < ·), ∀ G, shortTieIgnores d.D G → ShortTieMovingAt d T x G

def ShortTieSlopeAt (d : ShortTieData) (T : ShortTieCharts d.D) {j : ℕ}
    (x : JointTimes j) (G : JointTest j d.D.N) : Prop :=
  ∀ W : ℝ, 0 < W →
    T.mixed j (x,G) = W*T.slope (j+1) ((shortTieAppend x,x.2),shortTieChild d.D G x.2 W)

def ShortTieLimitStatement : Prop :=
  ∀ (d : ShortTieData) (T : ShortTieCharts d.D) (j : ℕ), ShortTieCore d T j →
    ∀ x ∈ jointDomain d.D j (· < ·), ∀ G, shortTieIgnores d.D G →
    Tendsto (shortTieRight d x G) (𝓝[>] x.2) (𝓝 (T.mixed j (x,G))) →
    ShortTieMovingAt d T x G → ShortTieSlopeAt d T x G

def ShortTieOffAt (d : ShortTieData) (T : ShortTieCharts d.D) {j : ℕ}
    (x : JointTimes j) (G : JointTest j d.D.N) : Prop :=
  T.terms j (x,G) 1 = T.off j (x,G) ∧
  (∀ c : ℝ, T.off j (x,fun w => G w-c) = T.off j (x,G)) ∧
  (∀ c : ℝ, T.off j (x,fun w => c * G w) = c * T.off j (x,G))

def ShortTieOffStatement : Prop :=
  StrictExpansionStatement →
    ∀ (d : ShortTieData) (T : ShortTieCharts d.D) (n : ℕ), ShortTieCore d T n →
    ∀ x ∈ jointDomain d.D (n+1) (· < ·), x ∈ jointContinuation d.D n (· < ·) →
    x.1 (Fin.last n) < x.2 → ∀ G, shortTieIgnores d.D G → ShortTieOffAt d T x G

def ShortTieClosureStatement : Prop :=
  ∀ (d : ShortTieData) (T : ShortTieCharts d.D) (n : ℕ),
    ShortTieCore d T n → ShortTieCore d T (n+1) →
    jointDomain d.D (n+1) (· ≤ ·) ⊆ jointContinuation d.D n (· ≤ ·) →
    (∀ x ∈ jointDomain d.D (n+1) (· < ·), ∀ G, shortTieIgnores d.D G →
      ShortTieOffAt d T x G ∧ ShortTieSlopeAt d T x G) →
    ∀ x ∈ jointDomain d.D (n+1) (· ≤ ·), ∀ G, shortTieIgnores d.D G →
      ShortTieOffAt d T x G ∧ ShortTieSlopeAt d T x G

end
end SKSharp
