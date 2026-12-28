module
public import SX.Lower.Statements.Mixed

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open SKSharp SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.CompactShape
  SKSharp.Heat.MarkedNames

private theorem mark_lt_one_aux {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hX : X.Charts) (s : History.Word) (hs : s.length ≤ X.d) (e : Bool) (x : ℝ)
    (hx : x ∈ X.region) : X.mark s e x < 1 := by
  have h := hX.strict s (by unfold SKSharp.Low.depth; omega) e x hx
  obtain ⟨_, hall⟩ := h
  exact (hall (X.mark s e x) (by simp [SKSharp.Low.Sample.times])).1.2

private theorem residual_tendsto {O : Type} (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (hν : ∀ q : ClockLevel, freeMeasure D {q} = 0)
    (H : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C) (hH : ∀ z, ‖H z‖ ≤ C)
    (p : Level) (a b c d : O) (i j : ℕ) (M : Finset (Name O))
    (K : RightFrame (Name O) (marks i ++ marks j)) :
    Tendsto (fun r : ClockLevel => (K.treeAt r).run (.ofFree D.s (freeMeasure D)) 0
        (marks i ++ marks j)
        (fun U => clockGateProduct (hardClockGate r) (mixedSplitGates i j) U *
          (mixedRowCharge D ht (augmentedMixedTest D H p c d) a b i j {i} U -
            mixedProjectedCharge D ht H p a b i j M U)))
      (𝓝[>] p)
      (𝓝 (K.stampedValue D p (mixedSplitGates i j)
        (fun U => mixedRowCharge D ht (augmentedMixedTest D H p c d) a b i j {i} U -
          mixedProjectedCharge D ht H p a b i j M U))) := by
  have hA := mixedRowCharge_admissible D clock ht (augmentedMixedTest D H p c d) a b i j {i}
    (mul_nonneg hC zero_le_two) (augmentedMixedTest_bound D H p c d hC hH)
  have hB := mixedProjectedCharge_admissible D clock ht H p a b i j M hC hH
  have hAdm : Admissible (fun U => mixedRowCharge D ht (augmentedMixedTest D H p c d) a b i j {i} U -
      mixedProjectedCharge D ht H p a b i j M U) := by
    refine ⟨fun t => ?_, ?_⟩
    · let _ := clockBorel t
      exact (hA.meas t).sub (hB.meas t)
    · obtain ⟨C₁, hC₁, h₁⟩ := hA.bdd
      obtain ⟨C₂, hC₂, h₂⟩ := hB.bdd
      exact ⟨C₁ + C₂, add_nonneg hC₁ hC₂,
        fun T => (norm_sub_le _ _).trans (add_le_add (h₁ T) (h₂ T))⟩
  exact K.rightLimit D hν p (mixedSplitGates i j)
    (fun U => mixedRowCharge D ht (augmentedMixedTest D H p c d) a b i j {i} U -
      mixedProjectedCharge D ht H p a b i j M U)
    (fun S => (mixedRowCharge_cont D clock ht (augmentedMixedTest D H p c d) a b i j {i} S).sub
      (mixedProjectedCharge_cont D clock ht H p a b i j M S)) hAdm

public theorem MixedRight : SKSharp.Low.MixedRightStatement := by
  intro norm P X hX s hs e x hx i j hij p f
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by rw [X.hN]; have := X.hn; omega
  have hν := (norm X.D _ hn hN X.ht X.hc X.mass).2.2.1
  obtain ⟨M, hM⟩ := hX.bounded s
  have hG : ∀ z, ‖X.mixG s x z‖ ≤ |M| := fun z => by
    rw [Real.norm_eq_abs]
    exact (hM x _).trans (le_abs_self M)
  have hpos : p < 1 := mark_lt_one_aux X hX s hs e x hx

  have hrun : ∀ K : RightFrame (SKSharp.Low.MixName s) (marks i ++ marks j),
      (∀ q, K.treeAt q = X.mixRoot s e x true q) → ∀ r : ClockLevel,
      f r = (K.treeAt r).run (.ofFree X.D.s (freeMeasure X.D)) 0 (marks i ++ marks j)
        (fun U => clockGateProduct (hardClockGate r) (mixedSplitGates i j) U *
          (mixedRowCharge X.D X.ht.1
              (augmentedMixedTest X.D (X.mixG s x) (X.mark s e x) (.inr false) (.inr true))
              (SKSharp.Low.mixMoving s false) (SKSharp.Low.mixMoving s true) i j {i} U -
            mixedProjectedCharge X.D X.ht.1 (X.mixG s x) (X.mark s e x)
              (SKSharp.Low.mixMoving s false) (SKSharp.Low.mixMoving s true) i j
              (SKSharp.Low.mixNames s i) U)) := by
    intro K hK r
    show X.mixRun s e x i j true r = _
    unfold SKSharp.Low.Sample.mixRun
    rw [hK r]
    congr 1
    funext U
    unfold SKSharp.Low.Sample.mixFactor SKSharp.Low.Sample.mixCharge SKSharp.Low.Sample.mixJ
      mixedRowCharge mixedProjectedCharge
    simp only [↓reduceIte]
    ring
  have hten : ∀ K : RightFrame (SKSharp.Low.MixName s) (marks i ++ marks j),
      (∀ q, K.treeAt q = X.mixRoot s e x true q) →
      Tendsto f (𝓝[>] p) (𝓝 (K.stampedValue X.D p (mixedSplitGates i j)
        (fun U => mixedRowCharge X.D X.ht.1
            (augmentedMixedTest X.D (X.mixG s x) (X.mark s e x) (.inr false) (.inr true))
            (SKSharp.Low.mixMoving s false) (SKSharp.Low.mixMoving s true) i j {i} U -
          mixedProjectedCharge X.D X.ht.1 (X.mixG s x) (X.mark s e x)
            (SKSharp.Low.mixMoving s false) (SKSharp.Low.mixMoving s true) i j
            (SKSharp.Low.mixNames s i) U))) := fun K hK =>
    Tendsto.congr (fun r => (hrun K hK r).symm)
      (residual_tendsto X.D X.hc X.ht.1 hν (X.mixG s x) (abs_nonneg M) hG p
        (SKSharp.Low.mixMoving s false) (SKSharp.Low.mixMoving s true) (.inr false) (.inr true)
        i j (SKSharp.Low.mixNames s i) K)

  obtain ⟨K0, hK0, -⟩ := exists_comb_rightFrame
    (.inl (SKSharp.Low.mixMoving s false) : Name (SKSharp.Low.MixOld s))
    (.inl (SKSharp.Low.mixMoving s true) : Name (SKSharp.Low.MixOld s))
    (jointAugment (jointPast (X.past s x)) (X.mark s e x)) (marks i ++ marks j)
  have hK0' : ∀ q, K0.treeAt q = X.mixRoot s e x true q := fun q => (hK0 q).trans rfl
  refine ⟨hpos, ?_, ?_⟩
  · have : (𝓝[>] p).NeBot := nhdsWithin_Ioi_neBot' ⟨1, hpos⟩ le_rfl
    have h0 := hten K0 hK0'
    rw [h0.limUnder_eq]
    exact h0
  · intro K hK
    have : (𝓝[>] p).NeBot := nhdsWithin_Ioi_neBot' ⟨1, hpos⟩ le_rfl
    have hlim := (hten K hK).limUnder_eq
    show jointMixedError X.D X.ht.1 (X.test s x) (none,false) (none,true)
        (jointPast (X.past s x)) p (SKSharp.Low.mixSide s) i j K =
      X.mixRun s e x i j false p - limUnder (𝓝[>] p) f
    rw [hlim]
    unfold jointMixedError
    dsimp only
    congr 1
    · unfold mixedOriginalResidual SKSharp.Low.Sample.mixRun SKSharp.Low.Sample.mixRoot
      simp only [Bool.false_eq_true, ↓reduceIte]
      congr 1
      funext U
      unfold SKSharp.Low.Sample.mixFactor SKSharp.Low.Sample.mixCharge mixedRowCharge
        mixedProjectedCharge
      simp only [Bool.false_eq_true, ↓reduceIte, mul_sub, mul_assoc]
      try rfl

end SKSharp.Lower.Proofs
