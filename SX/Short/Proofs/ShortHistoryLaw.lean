module
public import SX.Short.Statements.Rows

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal
open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity
open History

noncomputable section

private theorem hlSpinSub {X : Type} {n : ℕ} (D : AnisotropicSpinModel n)
    (μ : Paper.ParisiMeasure) (s : ℝ) (T : CompactTree X) (f : (X → Configuration n) → ℝ)
    (c : ℝ) :
    T.namedEval D μ s (fun σ => f σ - c) = T.namedEval D μ s f - c := by
  unfold CompactTree.namedEval
  dsimp only
  have := CompactShape.spinLaw_probability D μ s (CompactShape.shapeOf T).1
    (CompactShape.shapeOf T).2
  have := CompactShape.outcomeSingleton (S := Configuration n) (CompactShape.shapeOf T).1
  have hint : Integrable (fun σ => f (CompactShape.readName (CompactShape.shapeOf T).1 σ))
      (CompactShape.spinLaw D μ s (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2) :=
    Integrable.of_finite
  rw [integral_sub hint (integrable_const c), integral_const, probReal_univ, one_smul]

private theorem hlExpectSub {O : Type} (D : Trial) (ht : 0 < D.ρ) (T : CompactTree (Name O))
    (G : (O → Configuration D.N) → ℝ) (c : ℝ) :
    jointExpect D ht T (fun w => G w - c) = jointExpect D ht T G - c := by
  unfold jointExpect
  exact hlSpinSub _ _ _ T _ c

private noncomputable def hlStep {D : Trial} {h n : ℕ} (E : JointTest h D.N → ℝ) (seed : ℕ)
    (p : Fin h → Level) (clipped : Bool) (H W L : ℝ)
    (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  let c := if i.val < seed then 0 else E a.1
  (fun w => (a.1 w - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (p i)
      (overlap D.N (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (p i)),
   fun w => (a.2.1 w - c) * SKUpper.clip L
      (shortGrowthSlot D H W (clipped && decide (i.val = 0)) (p i)
        (overlap n (w (some i, false)) (w (some i, true)) - expectedSelfOverlap D (p i))),
   fun q => (a.2.2 q - c) * shortGrowthSlot D H W (clipped && decide (i.val = 0)) (p i)
      (rawPlanted D (p i) q))

private noncomputable def hlInit (D : Trial) (h n : ℕ) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  (fun _ => 1, fun _ => 1, fun _ => 1)

private noncomputable def hlAcc (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (n : ℕ) (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) (H W L : ℝ) :
    JointTest h D.N × JointTest h n × (Sample D → ℝ) :=
  (List.finRange h).foldl
    (hlStep (D := D) (h := h) (n := n) (fun G => jointExpect D ht (jointTree x) G) seed x.1
      clipped H W L)
    (hlInit D h n)

private theorem hlViewFalse (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (n : ℕ) (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) (H W L : ℝ) :
    (shortGrowthViews D ht x n seed clipped false H W L).1 =
      (hlAcc D ht n x seed clipped H W L).1 := by
  funext w
  change (hlAcc D ht n x seed clipped H W L).1 w - 0 = _
  rw [sub_zero]

private theorem hlViewTrue (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (n : ℕ) (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) (H W L : ℝ) :
    (shortGrowthViews D ht x n seed clipped true H W L).1 =
      fun w => (hlAcc D ht n x seed clipped H W L).1 w -
        jointExpect D ht (jointTree x) (hlAcc D ht n x seed clipped H W L).1 := by
  funext w
  rfl

private theorem hlFoldInv {α β : Type} (f : α → β → α) (P : α → Prop)
    (hP : ∀ a i, P a → P (f a i)) : ∀ (l : List β) (a : α), P a → P (l.foldl f a)
  | [], _, ha => ha
  | i :: l, a, ha => hlFoldInv f P hP l (f a i) (hP a i ha)

private theorem hlFoldEq {α β : Type} (f g : α → β → α) (P : α → Prop)
    (hfg : ∀ a i, P a → f a i = g a i) (hP : ∀ a i, P a → P (f a i)) :
    ∀ (l : List β) (a : α), P a → l.foldl f a = l.foldl g a
  | [], _, _ => rfl
  | i :: l, a, ha => by
    show List.foldl f (f a i) l = List.foldl g (g a i) l
    rw [hlFoldEq f g P hfg hP l (f a i) (hP a i ha), hfg a i ha]

private theorem hlStepIgn {D : Trial} {h n : ℕ} (E : JointTest h D.N → ℝ) (seed : ℕ)
    (p : Fin h → Level) (clipped : Bool) (H W L : ℝ)
    (a : JointTest h D.N × JointTest h n × (Sample D → ℝ)) (i : Fin h)
    (ha : IgnoresMovingPair (D := D) a.1 (none, false) (none, true)) :
    IgnoresMovingPair (D := D)
      (hlStep (D := D) (h := h) (n := n) E seed p clipped H W L a i).1 (none, false) (none, true) := by
  intro z z' hz
  have h1 : a.1 z = a.1 z' := ha z z' hz
  have hz1 : z (some i, false) = z' (some i, false) :=
    hz (some i, false) (by simp) (by simp)
  have hz2 : z (some i, true) = z' (some i, true) :=
    hz (some i, true) (by simp) (by simp)
  simp only [hlStep, h1, hz1, hz2]

private theorem hlAccIgn (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (n : ℕ) (x : JointTimes h)
    (seed : ℕ) (clipped : Bool) (H W L : ℝ) :
    IgnoresMovingPair (D := D) (hlAcc D ht n x seed clipped H W L).1 (none, false) (none, true) := by
  unfold hlAcc
  refine hlFoldInv _
    (fun a : JointTest h D.N × JointTest h n × (Sample D → ℝ) =>
      IgnoresMovingPair (D := D) a.1 (none, false) (none, true)) ?_ _ _ ?_
  · intro a i ha
    exact hlStepIgn _ seed x.1 clipped H W L a i ha
  · intro z z' _
    rfl

private theorem hlAccEq (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (n : ℕ) (p : Fin h → Level)
    (bl bu : Level) (seed : ℕ) (clipped : Bool) (H W L : ℝ)
    (hSp : ∀ G : JointTest h D.N, IgnoresMovingPair (D := D) G (none, false) (none, true) →
      jointExpect D ht (jointTree (p, bl)) G = jointExpect D ht (jointTree (p, bu)) G) :
    hlAcc D ht n (p, bl) seed clipped H W L = hlAcc D ht n (p, bu) seed clipped H W L := by
  unfold hlAcc
  refine hlFoldEq _ _
    (fun a : JointTest h D.N × JointTest h n × (Sample D → ℝ) =>
      IgnoresMovingPair (D := D) a.1 (none, false) (none, true)) ?_ ?_ _ _ ?_
  · intro a i ha
    have hc := hSp a.1 ha
    simp only [hlStep, hc]
  · intro a i ha
    exact hlStepIgn _ seed p clipped H W L a i ha
  · intro z z' _
    rfl

private theorem hlCenterIgn (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (x : JointTimes h)
    (A : JointTest h D.N) (hA : IgnoresMovingPair (D := D) A (none, false) (none, true)) :
    IgnoresMovingPair (D := D) (shortTieCenter D ht x A) (none, false) (none, true) := by
  intro z z' hz
  simp only [shortTieCenter, hA z z' hz]

private theorem hlRawIgn (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (x : JointTimes h) (n seed : ℕ)
    (clipped : Bool) (H W L : ℝ) :
    shortTieIgnores D (shortGrowthViews D ht x n seed clipped false H W L).1 := by
  rw [hlViewFalse D ht n x seed clipped H W L]
  exact hlAccIgn D ht n x seed clipped H W L

private theorem hlAt (D : Trial) (ht : 0 < D.ρ) {h : ℕ} (p : Fin h → Level) (bl bu : Level)
    (n seed : ℕ) (clipped : Bool) (H W L : ℝ)
    (hSp : ∀ G : JointTest h D.N, IgnoresMovingPair (D := D) G (none, false) (none, true) →
      jointExpect D ht (jointTree (p, bl)) G = jointExpect D ht (jointTree (p, bu)) G) :
    shortTieIgnores D (shortTieCenter D ht (p, bl)
        (shortGrowthViews D ht (p, bl) n seed clipped false H W L).1) ∧
    jointExpect D ht (jointTree (p, bu)) (shortTieCenter D ht (p, bl)
        (shortGrowthViews D ht (p, bl) n seed clipped false H W L).1) = 0 ∧
    shortTieCenter D ht (p, bl) (shortGrowthViews D ht (p, bl) n seed clipped false H W L).1 =
      (shortGrowthViews D ht (p, bu) n seed clipped true H W L).1 := by
  rw [hlViewFalse D ht n (p, bl) seed clipped H W L]
  have hIg : IgnoresMovingPair (D := D) (hlAcc D ht n (p, bl) seed clipped H W L).1
      (none, false) (none, true) := hlAccIgn D ht n (p, bl) seed clipped H W L
  have hIg' : IgnoresMovingPair (D := D) (hlAcc D ht n (p, bu) seed clipped H W L).1
      (none, false) (none, true) := hlAccIgn D ht n (p, bu) seed clipped H W L
  have hA := hlAccEq D ht n p bl bu seed clipped H W L hSp
  refine ⟨hlCenterIgn D ht (p, bl) _ hIg, ?_, ?_⟩
  · unfold shortTieCenter
    rw [hlExpectSub D ht (jointTree (p, bu)) (hlAcc D ht n (p, bl) seed clipped H W L).1
      (jointExpect D ht (jointTree (p, bl)) (hlAcc D ht n (p, bl) seed clipped H W L).1)]
    rw [hA, hSp _ hIg', sub_self]
  · rw [hA, hlViewTrue D ht n (p, bu) seed clipped H W L]
    unfold shortTieCenter
    rw [hSp _ hIg']

public theorem ShortHistoryLaw : SKSharp.ShortHistoryLawStatement := by
  intro hE s n x Z _ u _hV f w hMarks hStage
  obtain ⟨-, -, hSpine, -, -⟩ := hE
  have hN : 2 ≤ x.D.N := by
    have h1 := f.size
    have h2 := f.hm
    omega
  have hmass : VarianceClockMassTransport x.D := x.geometry.2.2.1
  unfold ShortRun.HistoryLaw
  unfold ShortRun.Marks at hMarks
  unfold ShortRun.Stage at hStage
  filter_upwards [hMarks.2.2.2.2, hStage.2.2] with z hLow hUp
  obtain ⟨hdl, -, -⟩ := hLow
  obtain ⟨-, -, -, -, -, -, -, hdom⟩ := hUp
  refine ⟨hlRawIgn x.D f.ht.1 (u.lower w z) f.m u.seed u.clip x.H x.W
    ((ell x.D.N)^32), ?_⟩
  intro b
  have hSp : ∀ G : JointTest (u.len w) x.D.N,
      IgnoresMovingPair (D := x.D) G (none, false) (none, true) →
      jointExpect x.D f.ht.1 (jointTree (u.past w z, u.base w z)) G =
        jointExpect x.D f.ht.1 (jointTree (u.past w z, u.p w.length b z)) G := by
    intro G hG
    have h1 := (hSpine x.D f.ht hN f.hc hmass (u.len w) (u.past w z, u.base w z) hdl G hG).2.1
    have h2 := (hSpine x.D f.ht hN f.hc hmass (u.len w) (u.past w z, u.p w.length b z)
      (hdom b) G hG).2.1
    rw [h1, h2]
    rfl
  have key := hlAt x.D f.ht.1 (u.past w z) (u.base w z) (u.p w.length b z) f.m u.seed u.clip
    x.H x.W ((ell x.D.N)^32) hSp
  exact ⟨key.1, key.2.1, key.2.2⟩

end

end SKSharp.Short.Proofs
