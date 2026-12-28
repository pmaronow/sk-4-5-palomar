module

public import SX.Short.Interface
public import SX.Errors.Interface
public import SitesFrameFifth
public import UShortActualMixedSquares
public import UShortSeedTriangle

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

namespace SKSharp
noncomputable section

open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

def shortGrowthSlot (D : Trial) (H W : ℝ) (clipped : Bool) (q : Level) (u : ℝ) : ℝ :=
  if clipped then (SKUpper.clip H u - clipMeanAt D H q)/H else u/W

def shortGrowthViews (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (x : JointTimes h) (n seed : ℕ)
    (clipped centered : Bool) (H W L : ℝ) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  let read (N : ℕ) (i : Fin h) (w : JointName h → Configuration N) :=
    overlap N (w (some i,false)) (w (some i,true)) - expectedSelfOverlap D (x.1 i)
  let slot (i : Fin h) := shortGrowthSlot D H W (clipped && decide (i.val = 0)) (x.1 i)
  let init : JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
    (fun _ => 1, fun _ => 1, fun _ => 1)
  let a := (List.finRange h).foldl (fun
      (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) i =>
    let c := if i.val < seed then 0 else jointExpect D ht (jointTree x) a.1
    (fun w => (a.1 w-c)*slot i (read D.N i w),
     fun w => (a.2.1 w-c)*SKUpper.clip L (slot i (read n i w)),
     fun p => (a.2.2 p-c)*slot i (rawPlanted D (x.1 i) p))) init
  let c := if centered then jointExpect D ht (jointTree x) a.1 else 0
  (fun w => a.1 w-c, fun w => a.2.1 w-c, fun p => a.2.2 p-c)

def ShortGrowthCutAt (D : Trial) {n h : ℕ} (hn : 0 < n) (hN : D.N = n+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) (x : JointTimes h)
    (G : JointTest h D.N) (F : JointTest h n) (R : ℝ) : Prop :=
  let Q := ofTrial D hn ht hc
  let T := jointTree x
  let pool : Labels := Finset.range 5
  let G₁ : JointTest h (n+1) := fun w => G (castConfiguration hN.symm ∘ w)
  let M := clockMass D.N D.β D.ρ
  let r := radius D.N
  let E := R*r^(1/50:ℝ)/M
  let U := jointDomain D h (· < ·)
  let V := jointDomain D h (· ≤ ·)
  Casts D hN G₁ G ∧ Invariant G₁ ∧
  IgnoresMovingPair (D := D) G (none,false) (none,true) ∧
  jointExpect D ht.1 T (fun w => (G w)^2) ≤ R ∧
  (x ∈ U →
    siteBudget Q (freeMeasure D) 4 T.size (siteError Q D.profile.val F G₁ T) ≤ R*r^4 ∧
    expansionFactor (scalarSpeed D) 4 T.leafCount *
      (∑ i ∈ pool, singlePrice D Q F T i 5) ≤ E) ∧
  (∀ P : JointTimes h × JointTest h D.N → Fin 8 → ℝ,
    ContinuousOn P (V ×ˢ univ) →
    (∀ y ∈ U, ∀ g, P (y,g) = jointTerms D ht.1 Q pool 4 y g) →
    |jointExpect D ht.1 T (timesOverlap G (none,false) (none,true)) -
      (∑ i, P (x,G) i)| ≤ E + R*r^4)

structure ShortGrowthList {T : Type} [MeasurableSpace T] (ζ : Measure Level) (χ : Measure T)
    (x : T → ℝ) (q : T → Level) (W : ℝ) : Prop where
  rankMeas : Measurable x
  markMeas : Measurable q
  rankDom : χ.map x ≤ volume
  markDom : χ.map q ≤ ζ
  good : ∀ᵐ z ∂χ, x z ∈ Ioo 0 (ζ.real univ)
  linked : ∀ᵐ z ∂χ, cellIndex W (q z) = cellIndex W (rankMark ζ 0 (x z))

def ShortGrowthThermalAt {T : Type} [MeasurableSpace T] (D : Trial) (ζ : Measure Level)
    (χ : Measure T) (x : T → ℝ) (q : T → Level) (m e P k : ℕ) : Prop :=
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let W := UpperFlank.width r A
  let M := clockMass D.N D.β D.ρ
  ∀ (O ι : Type) (a : Option ℝ), rankHistoryActive ζ x χ a →
    ∀ (s : Finset ι) (b : ι → Option ℝ), s.card ≤ m+2 →
    (∀ i ∈ s, rankHistoryActive ζ x χ (b i)) →
    ∀ (S : T → Spine O) (f : (z : T) → Path.Point D → SideOutcome D.N (S z) → ℝ)
      (g : ι → (z : T) → SideOutcome D.N (S z) → ℝ),
    let p := rankHistoryMark ζ x q a
    let t := fun i => rankHistoryMark ζ x q (b i)
    (∀ i ∈ s, ∀ᵐ z ∂χ, |(t i z:ℝ)-(p z:ℝ)| ≤ Real.sqrt r) →
    (∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, ∀ y,
      |f z ω y| ≤ Sides.price m P*∏ i ∈ s, (1+|g i z y|)^e) →
    (∀ i ∈ s, ∀ᵐ z ∂χ, ∃ c : SidePairSlot (p z) (t i z) (S z),
      g i z = c.charge D W) →
    Energy.WordThermalPrice D χ p (fun z ω => ∫ y, f z ω y ∂(S z).trialSideKernel D ω)
      (Sides.price m k*A^13/M)

def ShortGrowthPartitionAt {T : Type} [MeasurableSpace T] (D : Trial) (χ : Measure T)
    (F : T → Sample D → ℝ) (m seed k : ℕ) (clipped : Bool) : Prop :=
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let H := rankWidth r A
  let W := UpperFlank.width r A
  let M := clockMass D.N D.β D.ρ
  let S := if seed = 2 then H*W else if clipped then H else W
  let scale := if m = 0 then S else 1
  let rate := if m = 0 then (if seed = 2 then W*A^(1/400:ℝ) else 1) else A^4/W
  Measurable (Function.uncurry F) ∧
  ∀ (I : Type) [Fintype I] (η : I → Measure T), (∀ i, IsFiniteMeasure (η i)) →
    (∑ i, η i) ≤ χ → ∀ a : I → T → ℝ, (∀ i, Measurable (a i)) →
    (∀ i z, |a i z| ≤ 1) →
    let J := fun (i : I) (p : Sample D) => ∫ z, a i z * (scale * F z p) ∂η i
    (∀ i p, Integrable (fun z => a i z * (scale * F z p)) (η i)) ∧
    (∀ i, MemLp (J i) 2 (physicalLaw D)) ∧
    (∑ i, variance (J i) (physicalLaw D)) ≤ Sides.price m k * rate^2 / M

def ShortGrowthHistoryAt {T : Type} [MeasurableSpace T] (D : Trial) (ζ : Measure Level)
    (χ : Measure T) (x : T → ℝ) (q : T → Level) (m k : ℕ) : Prop :=
  let r := radius D.N
  let A := D.ρ/hardStart D.N
  let H := rankWidth r A
  let W := UpperFlank.width r A
  ∀ (seed : ℕ) (clipped centered : Bool), (seed = 1 ∨ (seed = 2 ∧ clipped = true)) →
    let h := m+seed
    ∀ (u : Fin h → Option ℝ) (a : Option ℝ),
    (∀ i, rankHistoryActive ζ x χ (u i)) → rankHistoryActive ζ x χ a →
    (∀ i, i.val = 0 → u i = none) →
    (∀ i, seed = 2 → i.val = 1 → u i = none ∨ u i = some 0) →
    let y := fun z => ((fun i => rankHistoryMark ζ x q (u i) z), rankHistoryMark ζ x q a z)
    (∀ᵐ z ∂χ, y z ∈ jointDomain D h (· ≤ ·)) →
    ∀ (n : ℕ) (hn : 0 < n) (hN : D.N = n+1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D),
    let b := fun z => shortGrowthViews D ht.1 (y z) n seed clipped centered H W ((ell D.N)^32)
    (∀ᵐ z ∂χ, ShortGrowthCutAt D hn hN ht hc (y z) (b z).1 (b z).2.1 (Sides.price m k)) ∧
    ShortGrowthPartitionAt D χ
      (fun z => if y z ∈ jointDomain D h (· ≤ ·) then (b z).2.2 else fun _ => 0)
      m seed k clipped ∧
    Moving.Majorant χ (fun z => ∫ ω, (jointSideAverage D (y z) (b z).1 ω -
      (b z).2.2 ω)^2 ∂Path.law D) (r^(24/25:ℝ)) ∧
    (∀ Z : JointTimes h × JointTest h D.N → ℝ,
      ContinuousOn Z (jointDomain D h (· ≤ ·) ×ˢ univ) →
      (∀ t ∈ jointDomain D h (· < ·), ∀ G : JointTest h D.N,
        IgnoresMovingPair (D := D) G (none,false) (none,true) →
        Z (t,G) = jointSecond D ht.1 (ofTrial D hn ht hc) G (none,false) (none,true)
          (jointPast t.1) 0 1 t.2) →
      let f := fun z => Z (y z,(b z).1)
      Integrable f χ ∧ listAbs χ f ≤ Sides.price m k)

def ShortGrowthStatement : Prop :=
  ExpandStatement → JointErrorsStatement →
  ∀ (T : Type) [MeasurableSpace T] {β : ℝ}, 1 < β →
  ∀ (K : Constants β) (B e P : ℕ) (top C Cw Q Cv : ℝ),
    top ∈ Ioo (0:ℝ) 1 → 1 ≤ C → 1 ≤ Cw → 1 ≤ Q → 0 < Cv →
    ∃ k : ℕ, ShortBandFamily K B top C Cw Q Cv 16 (fun O D i U =>
      ShortBandGeometry O D top i K.far Cv U →
      let r := radius D.N
      let A := D.ρ/hardStart D.N
      let W := UpperFlank.width r A
      ∀ (ζ : Measure Level) [IsFiniteMeasure ζ], ζ ≤ earlyLongOriginal O D top i K.far U →
      ∀ (χ : Measure T) [IsFiniteMeasure χ] (x : T → ℝ) (q : T → Level),
      ShortGrowthList ζ χ x q W →
      ∀ m ≤ shortResponseDepth D.N + 1,
        ShortGrowthThermalAt D ζ χ x q m e P k ∧ ShortGrowthHistoryAt D ζ χ x q m k)

end
end SKSharp
