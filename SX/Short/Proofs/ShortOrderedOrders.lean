module
public import SX.Short.Statements.OrderedCurrent

set_option maxHeartbeats 1000000

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open SKSharp.Heat SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Cavity
open SKSharp.Heat.MarkedNames SKSharp.UpperFlank
open SKSharp.ShortOrderedData
open scoped Classical Topology

private theorem list_abs_sum_map_le {α : Type*} (l : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ x ∈ l, |f x| ≤ B) : |(l.map f).sum| ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have ht : |(l.map f).sum| ≤ (l.length : ℝ) * B :=
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      calc
        |f a + (l.map f).sum| ≤ |f a| + |(l.map f).sum| := abs_add_le _ _
        _ ≤ B + (l.length : ℝ) * B := add_le_add (h a (by simp)) ht
        _ = ((l.length : ℝ) + 1) * B := by ring

private theorem admissible_sub_simple {X : Type} {F G : CompactTree X → ℝ}
    (hF : Admissible F) (hG : Admissible G) : Admissible (fun T => F T - G T) := by
  refine ⟨fun S => (hF.meas S).sub (hG.meas S), ?_⟩
  obtain ⟨A, hA, hFb⟩ := hF.bdd
  obtain ⟨B, hB, hGb⟩ := hG.bdd
  refine ⟨A + B, add_nonneg hA hB, fun T => ?_⟩
  exact (norm_sub_le _ _).trans (add_le_add (hFb T) (hGb T))

private theorem ordered_mix_stamped {s n} (d : ShortOrderedData s n) (m : Mix) :
    d.mixRaw m = m.frame.stampedValue d.D m.p (mixedSplitGates m.i m.j) (d.Mrow m) := by
  unfold ShortOrderedData.mixRaw ShortOrderedData.Mix.panels ShortOrderedData.slotSum
    ShortOrderedData.charge
  unfold RightFrame.stampedValue stampedRun
  apply congrArg List.sum
  apply List.map_congr_left
  intro R hR
  change integrateSlots d.ν
      (fun τ => clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree *
        R.panel (.ofFree d.D.s (freeMeasure d.D)) (d.Mrow m) τ)
      R.freeSlots (m.start) =
    clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree *
      integrateSlots d.ν (R.panel (.ofFree d.D.s (freeMeasure d.D)) (d.Mrow m)) R.freeSlots m.start
  exact integrateSlots_factor d.ν R.freeSlots
    (fun _ => clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree)
    (R.panel (.ofFree d.D.s (freeMeasure d.D)) (d.Mrow m))
    (fun _ _ _ _ => rfl) m.start

private theorem ordered_mix_abs_bound {s n} (d : ShortOrderedData s n) (k : ℕ)
    (m : Mix) (hLocal : d.Local k m.q m.p)
    (hSlots : ∀ m : Mix, d.Local k m.q m.p → ∀ R ∈ m.panels,
      |d.slotSum m R| ≤ (k:ℝ)^3 * d.mCap k m.q m.p)
    (hCap : 0 ≤ d.mCap k m.q m.p) :
    |d.mixRaw m| ≤ (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k m.q m.p) := by
  have hsize : m.frame.tree.size ≤ 9 := by
    have hh := congrArg CompactTree.size (m.eq m.p)
    simp only [RightFrame.treeAt, CompactTree.retimeClocks_size] at hh
    cases haug : m.aug <;>
      simp [haug, jointPast, jointAugment, renameObservations, comb_size] at hh <;> omega
  have hlen : m.frame.slots.length = 4 := by
    have hh := congrArg List.length m.frame.fresh
    simp only [List.length_map, marks, List.length_append, List.length_cons, List.length_nil] at hh
    omega
  have hcount : m.panels.length ≤ 34^4 := by
    have hc := route_count m.frame.entrance m.frame.slots m.frame.tree
    have hb : 2 * (m.frame.tree.size + 2 * m.frame.slots.length) ≤ 34 := by omega
    have hn : m.panels.length ≤
        (2 * (m.frame.tree.size + 2 * m.frame.slots.length)) ^ m.frame.slots.length := by
      simpa [Mix.panels] using hc
    have hb' : 2 * (m.frame.tree.size + 2 * 4) ≤ 34 := by omega
    have hn' : m.panels.length ≤ (2 * (m.frame.tree.size + 2 * 4)) ^ 4 := by
      simpa [hlen] using hn
    exact hn'.trans (Nat.pow_le_pow_left hb' 4)
  have hcountR : (m.panels.length : ℝ) ≤ (34:ℝ)^4 := by exact_mod_cast hcount
  have hB0 : 0 ≤ (k:ℝ)^3 * d.mCap k m.q m.p :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg k) 3) hCap
  calc
    |d.mixRaw m| = |(m.panels.map (d.slotSum m)).sum| := rfl
    _ ≤ (m.panels.length : ℝ) * ((k:ℝ)^3 * d.mCap k m.q m.p) :=
      list_abs_sum_map_le m.panels (d.slotSum m) _ (fun R hR => hSlots m hLocal R hR)
    _ ≤ (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k m.q m.p) :=
      mul_le_mul_of_nonneg_right hcountR hB0

private theorem ordered_mcap_nonneg {s n} (d : ShortOrderedData s n) (k : ℕ)
    (_hGood : d.Good k) (q p : Level) : 0 ≤ d.mCap k q p := by
  have hH : 0 ≤ d.H := by
    unfold ShortOrderedData.H ShortCase.H rankWidth
    exact mul_nonneg (radius_pos d.D.positiveSize).le (Real.rpow_nonneg (by linarith [d.x.one]) _)
  have hv : 0 ≤ d.x.v := (Geometry.bandValue_pos d.D d.x.i).le
  have hT : ∀ z, 0 ≤ d.T z := fun z => integral_nonneg fun _ => sq_nonneg _
  have hL : 0 ≤ d.L := by
    unfold ShortOrderedData.L
    have hh := Real.log_nonneg d.x.one
    linarith
  have hW : 0 ≤ d.W k := by
    unfold ShortOrderedData.W
    exact mul_nonneg (Nat.cast_nonneg k) hL
  have hJ : 0 ≤ d.J k := by
    unfold ShortOrderedData.J
    exact div_nonneg (pow_nonneg hW 3) (Real.sqrt_nonneg _)
  unfold ShortOrderedData.mCap
  exact mul_nonneg hH (add_nonneg
    (mul_nonneg hv (add_nonneg (hT q) (hT p)))
    (mul_nonneg (Real.sqrt_nonneg _) hJ))

private theorem ordered_joint_mixed_error_bound {s n} (d : ShortOrderedData s n) (k : ℕ)
    (q p : Level) (hqp : q < p) (hLocal : d.Local k q p)
    (i j : ℕ) (hij : i ≠ j)
    (K : RightFrame (SKSharp.Heat.MarkedNames.Name (JointName 1 ⊕ Bool)) (marks i ++ marks j))
    (hK : ∀ r, K.treeAt r =
      combTree (.inl (.inl (none,false))) (.inl (.inl (none,true))) r
        (jointAugment (jointPast (![q])) p))
    (hSlots : ∀ m : Mix, d.Local k m.q m.p → ∀ R ∈ m.panels,
      |d.slotSum m R| ≤ (k:ℝ)^3 * d.mCap k m.q m.p)
    (hCap : 0 ≤ d.mCap k q p) :
    |jointMixedError d.D d.f.ht.1 (shortTieClip d.D d.H q) (none,false) (none,true)
      (jointPast (![q])) p chosen i j K| ≤
      2 * (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k q p) := by
  let e := jointInclusion (JointName 1)
  let a := e (none,false)
  let b := e (none,true)
  let B := renameObservations (renameObserved e) (jointPast (![q]))
  have hpB : p ∉ B.map Prod.fst := by
    intro hpBmem
    have hp' : p ∈ (jointPast (![q])).map Prod.fst := by
      simpa [B, renameObservations_clocks] using hpBmem
    have hpq : p = q := by simpa [jointPast] using hp'
    exact (ne_of_gt hqp) hpq
  have hp1 : p ≠ (1:Level) := ne_of_lt (by
    have hD : ∀ z ∈ List.ofFn (![q] : Fin 1 → Level) ++ [p], z ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
      simpa [jointDomain] using hLocal.strict.2
    have hpI := (hD p (by simp)).1
    exact hpI.2)
  obtain ⟨K₀, hK₀, hUnique⟩ :=
    exists_comb_rightFrame (.inl a) (.inl b) B (marks i ++ marks j)
  have hUniqueP : ∀ z ∈ insert 1 K₀.tree.forkNodes, z ≠ K₀.vertex → K₀.clocks z ≠ p :=
    hUnique p hpB hp1
  let m₀ : Mix :=
    { i := i, j := j, neq := hij, aug := false, q := q, p := p, frame := K₀,
      eq := fun r => by simpa [a, b, B] using hK₀ r }
  let m₁ : Mix :=
    { i := i, j := j, neq := hij, aug := true, q := q, p := p, frame := K,
      eq := fun r => by
        change K.treeAt r = combTree (.inl a) (.inl b) r (jointAugment (jointPast (![q])) p)
        simpa [a, b, e, jointInclusion, ShortOrderedData.a, ShortOrderedData.b,
          ShortOrderedData.e] using hK r }
  have hH : 0 ≤ d.H := by
    unfold ShortOrderedData.H ShortCase.H rankWidth
    exact mul_nonneg (radius_pos d.D.positiveSize).le (Real.rpow_nonneg (by linarith [d.x.one]) _)
  have hG : ∀ w, ‖shortTieClip d.D d.H q w‖ ≤ 2*d.H := by
    intro w
    rw [Real.norm_eq_abs, shortTieClip]
    exact SKSharp.UpperFlank.centeredPairClipAt_bound d.D hH q _ _
  have hMt : ∀ w, ‖d.Mtest m₀ w‖ ≤ 2*d.H := by
    intro w
    exact hG (w ∘ e)
  have h2H : 0 ≤ 2*d.H := mul_nonneg (by norm_num) hH
  have hProj : Admissible (mixedProjectedCharge d.D d.f.ht.1 (d.Mtest m₀) p
      a b i j (projectedNames e chosen i)) :=
    mixedProjectedCharge_admissible d.D d.f.hc d.f.ht.1 (d.Mtest m₀) p
      a b i j (projectedNames e chosen i)
      h2H hMt
  have hRows : Admissible (fun U =>
      mixedRowCharge d.D d.f.ht.1 (if m₀.aug then
        augmentedMixedTest d.D (d.Mtest m₀) p (.inr false) (.inr true) else d.Mtest m₀)
        a b i j (if m₀.aug then {i} else {i,j}) U) := by
    simp [m₀]
    exact mixedRowCharge_admissible d.D d.f.hc d.f.ht.1 (d.Mtest m₀)
      a b i j {i,j} h2H hMt
  have hRowsAug : Admissible (fun U =>
      mixedRowCharge d.D d.f.ht.1
        (augmentedMixedTest d.D (d.Mtest m₀) p (.inr false) (.inr true))
        a b i j {i} U) := by
    have hGaug : ∀ w, ‖augmentedMixedTest d.D (d.Mtest m₀) p (.inr false) (.inr true) w‖ ≤ 4*d.H := by
      intro w
      have hh := augmentedMixedTest_bound d.D (d.Mtest m₀) p (.inr false) (.inr true) h2H hMt w
      calc
        _ ≤ (2*d.H)*2 := hh
        _ = 4*d.H := by ring
    exact mixedRowCharge_admissible d.D d.f.hc d.f.ht.1
      (augmentedMixedTest d.D (d.Mtest m₀) p (.inr false) (.inr true))
      a b i j {i} (by nlinarith [hH]) hGaug
  have hMrow₀ : Admissible (d.Mrow m₀) := by
    unfold ShortOrderedData.Mrow
    apply admissible_sub_simple
    · simpa [m₀] using hRows
    · exact hProj
  have hMrow₁ : Admissible (d.Mrow m₁) := by
    unfold ShortOrderedData.Mrow
    apply admissible_sub_simple
    · simpa [m₁] using hRowsAug
    · exact hProj
  have hCapLocal : d.mCap k q p = d.mCap k m₀.q m₀.p := by rfl
  have hraw₀ := ordered_mix_abs_bound d k m₀ (by simpa [m₀] using hLocal) hSlots
    (by simpa [m₀] using hCap)
  have hraw₁ := ordered_mix_abs_bound d k m₁ (by simpa [m₁] using hLocal) hSlots
    (by simpa [m₁] using hCap)
  have hν : ∀ z, freeMeasure d.D {z} = 0 := fun z =>
    trialFree_atomless d.D d.f.hc.2.2.2.2.1 d.x.geometry.2.2.1 z
  have hOrig : d.mixRaw m₀ =
      mixedOriginalResidual d.D d.f.ht.1 (fun w => shortTieClip d.D d.H q (w ∘ e)) p
        a b i j (projectedNames e chosen i)
          (combTree (.inl a) (.inl b) p B) := by
    rw [ordered_mix_stamped]
    rw [← hK₀ p]
    unfold mixedOriginalResidual
    exact (K₀.run_eq_stampedValue d.D hν p hUniqueP (mixedSplitGates i j) (d.Mrow m₀) hMrow₀).symm
  have hAug : d.mixRaw m₁ = mixedAugmentedResidual d.D d.f.ht.1
      (fun w => shortTieClip d.D d.H q (w ∘ e)) p a b
      (.inr false) (.inr true) i j (projectedNames e chosen i) K := by
    rw [ordered_mix_stamped]
    rfl
  have hTarget : jointMixedError d.D d.f.ht.1 (shortTieClip d.D d.H q)
      (none,false) (none,true) (jointPast (![q])) p chosen i j K = d.mixRaw m₀ - d.mixRaw m₁ := by
    unfold jointMixedError
    dsimp only
    rw [← hOrig, ← hAug]
  rw [hTarget]
  calc
    |d.mixRaw m₀ - d.mixRaw m₁| ≤ |d.mixRaw m₀| + |d.mixRaw m₁| := abs_sub _ _
    _ ≤ 2 * (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k q p) := by
      rw [show d.mCap k m₀.q m₀.p = d.mCap k q p by rfl,
        show d.mCap k m₁.q m₁.p = d.mCap k q p by rfl] at hraw₀ hraw₁
      linarith

private theorem combMark_le_of_mem_short {A : Finset ℕ} {l : ℕ} (hl : l ∈ A) :
    combMark A ≤ l := by
  have hA0 : A.Nonempty := ⟨l, hl⟩
  simp only [combMark, hA0, dite_true]
  exact Finset.min'_le _ _ hl

private theorem combMark_erase_lt_short {A : Finset ℕ} (hA : A.card = 2) :
    combMark A < combMark (A.erase (combMark A)) := by
  have hi : combMark A ∈ A := combMark_mem (Finset.card_pos.mp (by omega))
  have hne' : (A.erase (combMark A)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi, hA]; norm_num)
  have hl : combMark (A.erase (combMark A)) ∈ A :=
    Finset.mem_of_mem_erase (combMark_mem hne')
  exact lt_of_le_of_ne (combMark_le_of_mem_short hl) (combMark_pair hA).1

public theorem ShortOrderedOrders : SKSharp.ShortOrderedOrdersStatement := by
  intro hNormalize hMove s n d k hGood hSlots q p hLocal
  have hDom : List.Pairwise (· < ·) ([q,p] : List Level) ∧
      ∀ z ∈ ([q,p] : List Level), z ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
    simpa [jointDomain] using hLocal.strict
  have hqp : q < p := (List.pairwise_cons.mp hDom.1).1 p (by simp)
  have hp1 : p < 1 := (hDom.2 p (by simp)).1.2
  obtain ⟨E, hFrames, hErr⟩ := by
    have hReady := d.f.ready 0
    rcases hReady with ⟨_,_,_,_,_,hStrict,_,_,_⟩
    have hIgnore : shortTieIgnores d.D (shortTieClip d.D d.H q) := by
      unfold shortTieIgnores IgnoresMovingPair shortTieClip
      intro w w' hw
      rw [hw (some 0,false) (by simp) (by simp), hw (some 0,true) (by simp) (by simp)]
    have hSE := (hStrict (![q],p) hLocal.strict (shortTieClip d.D d.H q)).2 hIgnore
    exact hSE
  have hCap : 0 ≤ d.mCap k q p := ordered_mcap_nonneg d k hGood q p
  have hE : ∀ i j, i ≠ j → ∀ K : RightFrame (Name (JointName 1 ⊕ Bool)) (marks i ++ marks j),
      (∀ r, K.treeAt r =
        combTree (.inl (.inl (none,false))) (.inl (.inl (none,true))) r
          (jointAugment (jointPast (![q])) p)) →
      |jointMixedError d.D d.f.ht.1 (shortTieClip d.D d.H q)
        (none,false) (none,true) (jointPast (![q])) p chosen i j K| ≤
        2 * (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k q p) := by
    intro i j hij K hK
    exact ordered_joint_mixed_error_bound d k q p hqp hLocal i j hij K hK hSlots hCap
  have hPair : ∀ A ∈ shortTiePool.powersetCard 2,
      |E (combMark A) (combMark (A.erase (combMark A))) +
        E (combMark (A.erase (combMark A))) (combMark A)| ≤
        4 * (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k q p) := by
    intro A hA
    have hcard : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    have hlt := combMark_erase_lt_short hcard
    have h₁ := hFrames (combMark A) (combMark (A.erase (combMark A))) hlt.ne
    have h₂ := hFrames (combMark (A.erase (combMark A))) (combMark A) hlt.ne.symm
    obtain ⟨K₁,hK₁,hE₁⟩ := h₁
    obtain ⟨K₂,hK₂,hE₂⟩ := h₂
    have hb₁ := hE (combMark A) (combMark (A.erase (combMark A))) hlt.ne K₁ hK₁
    have hb₂ := hE (combMark (A.erase (combMark A))) (combMark A) hlt.ne.symm K₂ hK₂
    calc
      |E (combMark A) (combMark (A.erase (combMark A))) +
          E (combMark (A.erase (combMark A))) (combMark A)|
          ≤ |E (combMark A) (combMark (A.erase (combMark A)))| +
            |E (combMark (A.erase (combMark A))) (combMark A)| := abs_add_le _ _
      _ ≤ 2 * (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k q p) +
          2 * (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k q p) := by
            rw [hE₁,hE₂]
            exact add_le_add hb₁ hb₂
      _ = 4 * (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k q p) := by ring
  have hpool : |poolAverage shortTiePool 2
      (fun A => E (combMark A) (combMark (A.erase (combMark A))) +
        E (combMark (A.erase (combMark A))) (combMark A))| ≤
      4 * (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k q p) :=
    SKSharp.Cavity.abs_poolAverage_le shortTiePool (by norm_num [shortTiePool]) hPair
  have hβD : d.D.β = s.β := d.x.time.2.1
  have hβK : s.β ≤ (k:ℝ) := hGood.geom.constants.1
  have hβ0 : 0 ≤ s.β := by linarith [s.beta]
  have hα : 0 ≤ d.Q.alpha ∧ d.Q.alpha ≤ (k:ℝ)^2 := by
    have hαle := SKSharp.Heat.Sites.alpha_le d.Q
    have hQβ : d.Q.beta = d.D.β := rfl
    have hβsq : s.β^2 ≤ (k:ℝ)^2 := pow_le_pow_left₀ hβ0 hβK 2
    constructor
    · exact d.Q.alpha_pos.le
    · rw [hQβ, hβD] at hαle
      exact hαle.trans hβsq
  have hα4 : d.Q.alpha^2/8 ≤ (k:ℝ)^4 := by
    have h1 : d.Q.alpha^2 ≤ ((k:ℝ)^2)^2 := pow_le_pow_left₀ hα.1 hα.2 2
    have h2 : ((k:ℝ)^2)^2 = (k:ℝ)^4 := by ring
    have h3 : d.Q.alpha^2/8 ≤ d.Q.alpha^2 := div_le_self (sq_nonneg _) (by norm_num)
    linarith
  have hKr : (100000:ℝ) ≤ (k:ℝ) := by exact_mod_cast hGood.geom.large
  have hrouteConst : 4 * (34:ℝ)^4 ≤ (k:ℝ)^5 := by
    have h₁ : 4 * (34:ℝ)^4 ≤ (100000:ℝ)^5 := by norm_num
    have h₂ : (100000:ℝ)^5 ≤ (k:ℝ)^5 := pow_le_pow_left₀ (by norm_num) hKr 5
    exact h₁.trans h₂
  have hcoeff : (d.Q.alpha^2/8) * (4 * (34:ℝ)^4 * (k:ℝ)^3) ≤ (k:ℝ)^12 := by
    have hk0 : 0 ≤ (k:ℝ) := Nat.cast_nonneg k
    calc
      (d.Q.alpha^2/8) * (4 * (34:ℝ)^4 * (k:ℝ)^3)
          ≤ (k:ℝ)^4 * (4 * (34:ℝ)^4 * (k:ℝ)^3) :=
            mul_le_mul_of_nonneg_right hα4 (by positivity)
      _ ≤ (k:ℝ)^4 * ((k:ℝ)^5 * (k:ℝ)^3) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrouteConst (pow_nonneg hk0 3))
              (pow_nonneg hk0 4)
      _ = (k:ℝ)^12 := by ring
  have hErrBound : |shortTieError d.D d.f.T 1 ((![q],p),shortTieClip d.D d.H q)| ≤
      (k:ℝ)^12 * d.mCap k q p := by
    rw [hErr]
    calc
      |d.Q.alpha^2/8 * poolAverage shortTiePool 2
          (fun A => E (combMark A) (combMark (A.erase (combMark A))) +
            E (combMark (A.erase (combMark A))) (combMark A))|
          = |d.Q.alpha^2/8| * |poolAverage shortTiePool 2
              (fun A => E (combMark A) (combMark (A.erase (combMark A))) +
                E (combMark (A.erase (combMark A))) (combMark A))| := abs_mul _ _
      _ ≤ (d.Q.alpha^2/8) *
          (4 * (34:ℝ)^4 * ((k:ℝ)^3 * d.mCap k q p)) := by
            rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left hpool (by positivity)
      _ = ((d.Q.alpha^2/8) * (4 * (34:ℝ)^4 * (k:ℝ)^3)) * d.mCap k q p := by ring
      _ ≤ (k:ℝ)^12 * d.mCap k q p := mul_le_mul_of_nonneg_right hcoeff hCap
  exact hErrBound

end SKSharp.Short.Proofs
