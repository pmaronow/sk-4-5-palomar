module
public import SX.Lower.Statements.Start

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal
open ProbabilityTheory SKSharp SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Low

private theorem dom_le_of_lt {D : Trial} {j : ℕ} {x : JointTimes j}
    (h : x ∈ jointDomain D j (· < ·)) : x ∈ jointDomain D j (· ≤ ·) := by
  simp only [jointDomain, Set.mem_ofPred_eq] at h ⊢
  exact ⟨List.Pairwise.imp (fun hab => le_of_lt hab) h.1, h.2⟩

private theorem dom_last_of_lt {D : Trial} {m : ℕ} {p : Fin (m+1) → Level} {c c' : Level}
    (h : ((p, c) : JointTimes (m+1)) ∈ jointDomain D (m+1) (· < ·))
    (hc : c' = p (Fin.last m)) :
    ((p, c') : JointTimes (m+1)) ∈ jointDomain D (m+1) (· ≤ ·) := by
  simp only [jointDomain, Set.mem_ofPred_eq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  subst hc
  have hpw : (List.ofFn p).Pairwise (· < ·) :=
    List.Pairwise.sublist (List.sublist_append_left _ _) h1
  have hle : ∀ i, p i ≤ p (Fin.last m) := by
    intro i
    by_cases hi : i = Fin.last m
    · subst hi; exact le_rfl
    · exact le_of_lt (List.pairwise_ofFn.1 hpw (lt_of_le_of_ne (Fin.le_last i) hi))
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_append]
    refine ⟨hpw.imp (fun hab => le_of_lt hab), List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    simp only [List.mem_ofFn] at ha
    obtain ⟨i, rfl⟩ := ha
    exact hle i
  · intro q hq
    apply h2 q
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append.mpr (Or.inl hq)
    · rw [List.mem_singleton] at hq
      subst hq
      exact List.mem_append.mpr (Or.inl (List.mem_ofFn.mpr ⟨Fin.last m, rfl⟩))

private theorem ignore_extend {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (t : History.Word) (a : Bool) (x : ℝ)
    (G : JointTest t.length X.D.N)
    (hG : IgnoresMovingPair (D := X.D) G (none, false) (none, true)) :
    IgnoresMovingPair (D := X.D) (X.extend t a x G) (none, false) (none, true) := by
  intro z z' hz
  have hprev : ∀ o : JointName t.length, o ≠ (none, false) → o ≠ (none, true) →
      SKSharp.Low.Sample.prev z o = SKSharp.Low.Sample.prev z' o := by
    rintro ⟨o1, o2⟩ h1 h2
    simp only [SKSharp.Low.Sample.prev]
    refine hz _ ?_ ?_
    · cases o1 with
      | none => cases o2 <;> simp_all
      | some i => simp
    · cases o1 with
      | none => cases o2 <;> simp_all
      | some i => simp
  have e1 := hz (some (Fin.last t.length), false) (by simp) (by simp)
  have e2 := hz (some (Fin.last t.length), true) (by simp) (by simp)
  simp only [SKSharp.Low.Sample.extend]
  rw [hG (SKSharp.Low.Sample.prev z) (SKSharp.Low.Sample.prev z') hprev, e1, e2]

private theorem sideAvg_sub (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) (c : ℝ)
    (ω : Path.Point D) :
    jointSideAverage D x (fun w => G w - c) ω = jointSideAverage D x G ω - c := by
  have hK : IsMarkovKernel ((comb (jointPast x.1)).trialSideKernel D) :=
    (comb (jointPast x.1)).trialSideKernel_markov D
  have hp : IsProbabilityMeasure ((comb (jointPast x.1)).trialSideKernel D ω) :=
    IsMarkovKernel.isProbabilityMeasure _
  let _ := CompactShape.forestOutcomeSingleton (S := Configuration D.N)
    (comb (jointPast x.1)).sideShape
  simp only [jointSideAverage]
  rw [integral_sub, integral_const, probReal_univ, one_smul]
  · exact Integrable.of_finite
  · exact integrable_const c

private theorem sideAvg_one (D : Trial) {j : ℕ} (x : JointTimes j) (ω : Path.Point D) :
    jointSideAverage D x (fun _ => 1) ω = 1 := by
  have hK : IsMarkovKernel ((comb (jointPast x.1)).trialSideKernel D) :=
    (comb (jointPast x.1)).trialSideKernel_markov D
  have hp : IsProbabilityMeasure ((comb (jointPast x.1)).trialSideKernel D ω) :=
    IsMarkovKernel.isProbabilityMeasure _
  simp only [jointSideAverage, integral_const]
  rw [probReal_univ, one_smul]

private theorem sideAvg_past {D : Trial} {j : ℕ} (G : JointTest j D.N) :
    ∀ x y : JointTimes j, x.1 = y.1 → jointSideAverage D x G = jointSideAverage D y G := by
  rintro ⟨p, c⟩ ⟨q, d⟩ h
  simp only at h
  subst h
  rfl

private theorem spine_centered (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hN : 2 ≤ D.N)
    (hc : WeakClock D) (hm : VarianceClockMassTransport D)
    (hS : SpineReadoutStatement) {j : ℕ} (x1 x2 : JointTimes j)
    (h1 : x1 ∈ jointDomain D j (· ≤ ·)) (h2 : x2 ∈ jointDomain D j (· ≤ ·))
    (hp : x1.1 = x2.1) (G : JointTest j D.N)
    (hG : IgnoresMovingPair (D := D) G (none, false) (none, true)) :
    jointExpect D ht.1 (jointTree x1) (fun w => G w - jointExpect D ht.1 (jointTree x2) G) = 0 := by
  have : IsProbabilityMeasure (Path.law D) := by unfold Path.law; infer_instance
  have hG' : IgnoresMovingPair (D := D)
      (fun w => G w - jointExpect D ht.1 (jointTree x2) G) (none, false) (none, true) := by
    intro z z' hz
    show G z - _ = G z' - _
    rw [hG z z' hz]
  obtain ⟨-, hY1, -⟩ := hS D ht hN hc hm j x1 h1 _ hG'
  obtain ⟨hI2, hY2, -⟩ := hS D ht hN hc hm j x2 h2 G hG
  have hfun : jointSideAverage D x1 G = jointSideAverage D x2 G := sideAvg_past G x1 x2 hp
  have hI : Integrable (fun ω => jointSideAverage D x1 G ω) (Path.law D) := by
    rw [hfun]; exact hI2
  rw [hY1]
  simp_rw [sideAvg_sub]
  rw [integral_sub hI (integrable_const _), integral_const, probReal_univ, one_smul, hfun,
    ← hY2, sub_self]

private theorem centering_at {P : SKSharp.Low.Parameters} (X : SKSharp.Low.Sample P)
    (hS : SKSharp.Low.Shared)
    (hO : ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d → ∀ e x, x ∈ X.region →
      X.times s e x ∈ jointDomain X.D s.length (· < ·))
    (hI : ∀ (s : History.Word) (x : ℝ),
      IgnoresMovingPair (D := X.D) (X.test s x) (none, false) (none, true)) :
    ∀ s : History.Word, SKSharp.Low.depth s ≤ X.d → ∀ e x, x ∈ X.region →
      X.Y s e x = if s = [] then 1 else 0 := by
  have hSR : SpineReadoutStatement := hS.expand.2.2.1
  have hN : 2 ≤ X.D.N := by rw [X.hN]; exact X.hn
  intro s hs e x hx
  cases s with
  | nil =>
    have h0 := dom_le_of_lt (hO [] hs e x hx)
    obtain ⟨-, hY, -⟩ := hSR X.D X.ht hN X.hc X.mass 0 (X.times [] e x) h0 (fun _ => 1)
      (fun _ _ _ => rfl)
    have hY' : X.Y [] e x = ∫ ω, jointSideAverage X.D (X.times [] e x) (fun _ => 1) ω
        ∂Path.law X.D := hY
    have : IsProbabilityMeasure (Path.law X.D) := by unfold Path.law; infer_instance
    rw [hY']
    simp [sideAvg_one]
  | cons a t =>
    have hne : (a :: t) ≠ [] := List.cons_ne_nil a t
    simp only [hne, ↓reduceIte]
    have hmk : X.mark t a x = X.past (a :: t) x (Fin.last t.length) := by
      simp [SKSharp.Low.Sample.mark, SKSharp.Low.Sample.past, SKSharp.Low.Sample.offsets]
    have h1 : X.times (a :: t) e x ∈ jointDomain X.D (a :: t).length (· ≤ ·) :=
      dom_le_of_lt (hO (a :: t) hs e x hx)
    have h2 : (X.past (a :: t) x, X.mark t a x) ∈ jointDomain X.D (a :: t).length (· ≤ ·) :=
      dom_last_of_lt (hO (a :: t) hs false x hx) hmk
    have hIF := ignore_extend X t a x (X.test t x) (hI t x)
    show jointExpect X.D X.ht.1 (jointTree (X.times (a :: t) e x)) (X.test (a :: t) x) = 0
    have htest : X.test (a :: t) x = fun w => X.extend t a x (X.test t x) w -
        X.average t a x (X.extend t a x (X.test t x)) := rfl
    rw [htest]
    exact spine_centered X.D X.ht hN X.hc X.mass hSR _ _ h1 h2 rfl _ hIF

public theorem Centering : SKSharp.Low.CenteringStatement := by
  intro hS hG hO hC P
  have hO' := hO hG P
  unfold SKSharp.Low.Along at hO' ⊢
  refine hO'.mono fun b hb => hb.mono fun n hn X hbX hnX => ?_
  obtain ⟨hOrd, -, -⟩ := hn X hbX hnX
  exact centering_at X hS hOrd (fun s x => (hC P X).1 s x)

end SKSharp.Lower.Proofs
