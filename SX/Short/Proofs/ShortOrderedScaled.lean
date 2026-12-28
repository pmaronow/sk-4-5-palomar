module
public import SX.Short.Statements.OrderedHigh
public import SX.Move.Statements.Seeds
public import ShortMixedRelabel

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter
open scoped Classical Topology
open SKUpper UpperFlank QuantitativePaper QuantitativeFollowup Heat Heat.MarkedNames Heat.Sites Heat.Placement
  Heat.CompactRow Heat.Spine Cavity Thermal

private def sx61ClipTree (p q : Level) : CompactTree (Name (Fin 4)) :=
  combTree (Sum.inl (2 : Fin 4)) (Sum.inl (3 : Fin 4)) p [(q, Sum.inl (0 : Fin 4), Sum.inl (1 : Fin 4))]

private theorem sx61ClipOrder_injective : Function.Injective SKSharp.moveClipOrder := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  rcases a with _ | a <;> rcases c with _ | c <;> cases b <;> cases d <;>
    simp only [SKSharp.moveClipOrder] at h <;>
    first
    | exact absurd h (by decide)
    | rfl
    | (obtain rfl := Subsingleton.elim a c; rfl)

private theorem sx61ClipNodup (p q : Level) :
    (SKSharp.jointTree (SKSharp.moveClipTimes p q)).labels.Nodup := by
  change (combTree (Sum.inl (none, false)) (Sum.inl (none, true)) p
    (SKSharp.jointPast fun _ : Fin 1 => q)).labels.Nodup
  rw [comb_labels]
  simp [SKSharp.jointPast, List.ofFn_succ]
  decide

private theorem sx61ClipRename (p q : Level) :
    (SKSharp.jointTree (SKSharp.moveClipTimes p q)).rename (renameObserved SKSharp.moveClipOrder) =
      sx61ClipTree p q := by
  rw [show SKSharp.jointTree (SKSharp.moveClipTimes p q) =
      combTree (Sum.inl (none, false)) (Sum.inl (none, true)) p
        (SKSharp.jointPast fun _ : Fin 1 => q) from rfl, combTree_rename]
  rfl

private theorem sx61ClipFlat (p : Level) : Rearranged (sx61ClipTree p p) (starTree id p) :=
  Rearranged.flat p
    (.cons (CompactTree.twig (Sum.inl (0 : Fin 4))) (.cons (CompactTree.twig (Sum.inl (1 : Fin 4))) .nil))
    (.cons (CompactTree.twig (Sum.inl (2 : Fin 4))) (.cons (CompactTree.twig (Sum.inl (3 : Fin 4))) .nil))
    .nil

private theorem sx61Transport : SKSharp.MoveClipTransportStatement := by
  intro D ht p q hqp F
  have hren := renameObserved_injective sx61ClipOrder_injective
  have hnd := sx61ClipNodup p q
  have hT := sx61ClipRename p q
  have hL : SKSharp.jointExpect D ht (SKSharp.jointTree (SKSharp.moveClipTimes p q)) F =
      (sx61ClipTree p q).namedEval (trialCompleted D ht) D.profile.val D.s
        (fun σ => F (old σ ∘ SKSharp.moveClipOrder)) := by
    rw [← hT]
    exact (CompactTree.namedEval_rename_on_range (trialCompleted D ht) D.profile.val D.s
      (SKSharp.jointTree (SKSharp.moveClipTimes p q)) (renameObserved SKSharp.moveClipOrder)
      hren hnd (fun w => F (old w))).symm
  rw [hL]
  unfold SKSharp.jointExpect
  by_cases hpq : p = q
  · subst q
    have hJ : SKSharp.jointClipTree p p = starTree id p := by
      simp [SKSharp.jointClipTree]
    rw [hJ]
    have hn : (sx61ClipTree p p).labels.Nodup := by
      rw [← hT, CompactTree.rename_labels]
      exact Multiset.Nodup.map hren hnd
    exact Rearranged.namedEval_eq (trialCompleted D ht) D.profile.val D.s (sx61ClipFlat p) hn _
  · have hJ : SKSharp.jointClipTree p q = sx61ClipTree p q := by
      simp [SKSharp.jointClipTree, sx61ClipTree, hpq]
    rw [hJ]
    try rfl

private theorem sx61Smul_response {O : Type} (D : Trial) (ht : 0 < D.ρ) (c : ℝ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) (T : CompactTree (Name O)) :
    Heat.Sites.response D ht (fun w => c * G w) i T = c * Heat.Sites.response D ht G i T := by
  unfold Heat.Sites.response
  rw [← CompactTree.namedEval_const_mul]
  congr 1
  funext z
  ring

private theorem sx61Smul_productMoment {O : Type} (D : Trial) (ht : 0 < D.ρ) (c : ℝ)
    (G : (O → Configuration D.N) → ℝ) (A : Finset ℕ) (T : CompactTree (Name O)) :
    Heat.Sites.productMoment D ht (fun w => c * G w) A T =
      c * Heat.Sites.productMoment D ht G A T := by
  unfold Heat.Sites.productMoment
  rw [← CompactTree.namedEval_const_mul]
  congr 1
  funext z
  ring

private theorem sx61Smul_productResponse {O : Type} {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (c : ℝ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (T : CompactTree (Name O)) (A : Finset ℕ) :
    Heat.Sites.productResponse D ht Q (fun w => c * G w) L T A =
      c * Heat.Sites.productResponse D ht Q G L T A := by
  unfold Heat.Sites.productResponse
  rw [← run_mul]
  congr 1
  funext U
  rw [sx61Smul_productMoment]
  ring

private theorem sx61Smul_gated {O : Type} {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (c : ℝ) (F : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (A : Finset ℕ) (q : Level) (gs : List (ClockGate (Name O))) (T : CompactTree (Name O))
    (xs : List (Name O)) :
    Heat.Sites.gatedProductRun D ht Q (fun w => c * F w) L A q gs T xs =
      c * Heat.Sites.gatedProductRun D ht Q F L A q gs T xs := by
  unfold Heat.Sites.gatedProductRun
  rw [← run_mul]
  congr 1
  funext U
  rw [sx61Smul_productMoment]
  ring

private theorem sx61Smul_linearResponse {O : Type} {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (c : ℝ) (G : (O → Configuration D.N) → ℝ) (L : (O → Bool) → ℝ)
    (T : CompactTree (Name O)) (i : ℕ) :
    Heat.Sites.linearResponse D ht Q (fun w => c * G w) L T i =
      c * Heat.Sites.linearResponse D ht Q G L T i := by
  unfold Heat.Sites.linearResponse
  rw [← run_mul]
  congr 1
  funext U
  split_ifs
  · ring
  · rw [sx61Smul_response]
    ring

private theorem sx61Smul_linearResponseOff {O : Type} {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (c : ℝ) (G : (O → Configuration D.N) → ℝ) (a b : O)
    (T : CompactTree (Name O)) (i : ℕ) (p : Level) :
    Heat.Sites.linearResponseOff D ht Q (fun w => c * G w) a b T i p =
      c * Heat.Sites.linearResponseOff D ht Q G a b T i p := by
  unfold Heat.Sites.linearResponseOff
  rw [← run_mul]
  congr 1
  funext U
  unfold Heat.Sites.observedCharge
  split_ifs
  · ring
  · rw [sx61Smul_response]
    ring

private theorem sx61Smul_base {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) :
    Heat.Sites.combBaseResponse D ht Q a b (fun w => c * G w) T =
      c * Heat.Sites.combBaseResponse D ht Q a b G T := by
  unfold Heat.Sites.combBaseResponse
  rw [CompactTree.namedEval_const_mul]
  ring

private theorem sx61Smul_gate {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (p : Level) (i j : ℕ) (x y : Bool) :
    Heat.Sites.combGateResponse D ht Q a b (fun w => c * G w) T p i j x y =
      c * Heat.Sites.combGateResponse D ht Q a b G T p i j x y := by
  unfold Heat.Sites.combGateResponse
  exact sx61Smul_gated D ht Q c G _ _ _ _ _ _

private theorem sx61Smul_off {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (p : Level) (i j : ℕ) :
    Heat.Sites.offResponse D ht Q a b (fun w => c * G w) i j p T =
      c * Heat.Sites.offResponse D ht Q a b G i j p T := by
  unfold Heat.Sites.offResponse
  exact sx61Smul_gated D ht Q c G _ _ _ _ _ _

private theorem sx61Smul_lin {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (p : Level) (pool : Finset ℕ) :
    Heat.Sites.combLinear D ht Q a b (fun w => c * G w) T p pool =
      c * Heat.Sites.combLinear D ht Q a b G T p pool := by
  unfold Heat.Sites.combLinear
  simp only [sx61Smul_linearResponseOff]
  rw [Heat.Sites.combPool_scale]
  ring

private theorem sx61Smul_linTie {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (p : Level) (pool : Finset ℕ) :
    Heat.Sites.combLinearTie D ht Q a b (fun w => c * G w) T p pool =
      c * Heat.Sites.combLinearTie D ht Q a b G T p pool := by
  unfold Heat.Sites.combLinearTie
  have hf : ∀ (L : (O → Bool) → ℝ) (i : ℕ),
      Heat.Sites.linearResponse D ht Q (fun w => c * G w) L T i -
          Heat.Sites.linearResponseOff D ht Q (fun w => c * G w) a b T i p =
        c * (Heat.Sites.linearResponse D ht Q G L T i - Heat.Sites.linearResponseOff D ht Q G a b T i p) := by
    intro L i
    rw [sx61Smul_linearResponse, sx61Smul_linearResponseOff]
    ring
  simp only [hf]
  rw [Heat.Sites.combPool_scale]
  ring

private theorem sx61Smul_zero {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (p : Level) (pool : Finset ℕ) :
    Heat.Sites.combZeroCurrent D ht Q a b (fun w => c * G w) T p pool =
      c * Heat.Sites.combZeroCurrent D ht Q a b G T p pool := by
  unfold Heat.Sites.combZeroCurrent
  simp only [sx61Smul_off]
  rw [Heat.Sites.combPool_scale]
  ring

private theorem sx61Smul_one {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (p : Level) (pool : Finset ℕ) :
    Heat.Sites.combOneCurrent D ht Q a b (fun w => c * G w) T p pool =
      c * Heat.Sites.combOneCurrent D ht Q a b G T p pool := by
  unfold Heat.Sites.combOneCurrent
  simp only [sx61Smul_gate]
  simp only [← mul_add]
  rw [Heat.Sites.combPool_scale]
  ring

private theorem sx61Smul_two {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (p : Level) (pool : Finset ℕ) :
    Heat.Sites.combTwoCurrent D ht Q a b (fun w => c * G w) T p pool =
      c * Heat.Sites.combTwoCurrent D ht Q a b G T p pool := by
  unfold Heat.Sites.combTwoCurrent
  simp only [sx61Smul_gate]
  rw [Heat.Sites.combPool_scale]
  ring

private theorem sx61Smul_taylor {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (pool : Finset ℕ) (m : ℕ) :
    Heat.Sites.combTaylorTerm D ht Q a b (fun w => c * G w) T pool m =
      c * Heat.Sites.combTaylorTerm D ht Q a b G T pool m := by
  unfold Heat.Sites.combTaylorTerm
  have hf : ∀ (L : (O → Bool) → ℝ) (A : Finset ℕ),
      (Q.alpha / 2) ^ A.card * Heat.Sites.productResponse D ht Q (fun w => c * G w) L T A =
        c * ((Q.alpha / 2) ^ A.card * Heat.Sites.productResponse D ht Q G L T A) := by
    intro L A
    rw [sx61Smul_productResponse]
    ring
  simp only [hf]
  rw [Heat.Sites.combPool_scale]
  ring

private theorem sx61Smul_cubic {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (pool : Finset ℕ) :
    Heat.Sites.combCubic D ht Q a b (fun w => c * G w) T pool =
      c * Heat.Sites.combCubic D ht Q a b G T pool := by
  unfold Heat.Sites.combCubic
  exact sx61Smul_taylor D ht Q a b c G T pool 3

private theorem sx61Smul_higher {O : Type} [Fintype O] {n : ℕ} (D : Trial) (ht : 0 < D.ρ)
    (Q : CompactRow n) (a b : O) (c : ℝ) (G : (O → Configuration D.N) → ℝ)
    (T : CompactTree (Name O)) (pool : Finset ℕ) (r : ℕ) :
    Heat.Sites.combHigherResponse D ht Q a b (fun w => c * G w) T pool r =
      c * Heat.Sites.combHigherResponse D ht Q a b G T pool r := by
  unfold Heat.Sites.combHigherResponse
  simp only [sx61Smul_taylor, Finset.mul_sum]

private theorem sx61Smul_jointTerms {j : ℕ} (D : Trial) (ht : 0 < D.ρ) {m : ℕ}
    (Q : CompactRow m) (pool : Finset ℕ) (k : ℕ) (x : SKSharp.JointTimes j) (c : ℝ)
    (G : SKSharp.JointTest j D.N) :
    SKSharp.jointTerms D ht Q pool k x (fun w => c * G w) =
      fun i => c * SKSharp.jointTerms D ht Q pool k x G i := by
  funext i
  simp only [SKSharp.jointTerms]
  fin_cases i
  · exact sx61Smul_base _ _ _ _ _ _ _ _
  · exact sx61Smul_lin _ _ _ _ _ _ _ _ _ _
  · exact sx61Smul_linTie _ _ _ _ _ _ _ _ _ _
  · exact sx61Smul_zero _ _ _ _ _ _ _ _ _ _
  · exact sx61Smul_one _ _ _ _ _ _ _ _ _ _
  · exact sx61Smul_two _ _ _ _ _ _ _ _ _ _
  · exact sx61Smul_cubic _ _ _ _ _ _ _ _ _
  · exact sx61Smul_higher _ _ _ _ _ _ _ _ _ _

private theorem sx61Smul_jointExpect {O : Type} (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree (Name O)) (c : ℝ) (G : (O → Configuration D.N) → ℝ) :
    SKSharp.jointExpect D ht T (fun w => c * G w) = c * SKSharp.jointExpect D ht T G := by
  unfold SKSharp.jointExpect
  rw [← CompactTree.namedEval_const_mul]

private theorem sx61Joint (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hN : 2 ≤ D.N)
    (hc : WeakClock D) (hm : VarianceClockMassTransport D) (hClip : SKSharp.ClipSeedStatement)
    (H : ℝ) (hH : 0 < H) (q p : Level)
    (hq : q ∈ Ioo (0:Level) 1 ∩ freeSupport D) (hp : p ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hqp : q ≤ p) :
    SKSharp.jointExpect D ht.1 (SKSharp.jointTree (![q], p))
        (timesOverlap (SKSharp.shortTieClip D H q) (none, false) (none, true)) =
      clippedCovarianceAt D H p q := by
  obtain ⟨_, _, _, h4⟩ := hClip D ht hN hc hm H hH q hq p hp hqp
  have htime : ((![q], p) : SKSharp.JointTimes 1) = SKSharp.moveClipTimes p q := by
    unfold SKSharp.moveClipTimes
    congr 1
    funext i
    fin_cases i
    rfl
  rw [htime, sx61Transport D ht.1 p q hqp, ← h4]
  congr 1

private theorem sx61X (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hN : 2 ≤ D.N)
    (hc : WeakClock D) (hm : VarianceClockMassTransport D) (hClip : SKSharp.ClipSeedStatement)
    (H : ℝ) (hH : 0 < H) {q p : Level}
    (hq : q ∈ Ioo (0:Level) 1 ∩ freeSupport D) (hp : p ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hqp : q ≤ p) :
    H * SKSharp.jointExpect D ht.1 (SKSharp.jointTree (![q], p))
        (timesOverlap (fun w => SKSharp.shortTieClip D H q w / H) (none, false) (none, true)) =
      clippedCovarianceAt D H p q := by
  have hlin : (timesOverlap (fun w => SKSharp.shortTieClip D H q w / H) (none, false) (none, true)) =
      fun w => H⁻¹ * timesOverlap (SKSharp.shortTieClip D H q) (none, false) (none, true) w := by
    funext w
    simp only [timesOverlap]
    ring
  rw [hlin, sx61Smul_jointExpect, ← sx61Joint D ht hN hc hm hClip H hH q p hq hp hqp,
    ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]

private theorem sx61MemV (D : Trial) {q p : Level}
    (hq : q ∈ Ioo (0:Level) 1 ∩ freeSupport D) (hp : p ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hqp : q ≤ p) :
    ((![q], p) : SKSharp.JointTimes 1) ∈ SKSharp.jointDomain D 1 (· ≤ ·) := by
  refine ⟨?_, ?_⟩
  · simp [List.ofFn_succ, hqp]
  · intro x hx
    have hx' : x = q ∨ x = p := by simpa [List.ofFn_succ] using hx
    rcases hx' with rfl | rfl
    · exact hq
    · exact hp

private theorem sx61Sub (D : Trial) :
    SKSharp.jointDomain D 1 (· < ·) ⊆ SKSharp.jointDomain D 1 (· ≤ ·) := by
  intro x hx
  exact ⟨List.Pairwise.imp (fun h => le_of_lt h) hx.1, hx.2⟩

private theorem sx61R (D : Trial) (m : ℕ) (hm : 0 < m) (ht : D.ρ ∈ Ioo (0:ℝ) 1)
    (hc : WeakClock D) (T : SKSharp.ShortTieCharts D)
    (ready : SKSharp.ShortTieReady D m hm ht hc T) (H : ℝ) (hH : 0 < H) {q p : Level}
    (hq : q ∈ Ioo (0:Level) 1 ∩ freeSupport D) (hp : p ∈ Ioo (0:Level) 1 ∩ freeSupport D)
    (hqp : q ≤ p) (i : Fin 8) :
    T.terms 1 ((![q], p), SKSharp.shortTieClip D H q) i =
      H * T.terms 1 ((![q], p), fun w => SKSharp.shortTieClip D H q w / H) i := by
  obtain ⟨hVU, hcont, -, -, -, hid, -, -, -⟩ := ready 0
  have hcont' : ContinuousOn (T.terms 1) (SKSharp.jointDomain D 1 (· ≤ ·) ×ˢ univ) := hcont
  have hVU' : SKSharp.jointDomain D 1 (· ≤ ·) ⊆ closure (SKSharp.jointDomain D 1 (· < ·)) := hVU
  have hH' : H ≠ 0 := hH.ne'
  have hG0 : (fun w => H * (SKSharp.shortTieClip D H q w / H)) = SKSharp.shortTieClip D H q := by
    funext w
    field_simp
  have hc1 : ContinuousOn (fun x => T.terms 1 (x, SKSharp.shortTieClip D H q) i)
      (SKSharp.jointDomain D 1 (· ≤ ·)) := by
    have h1 : ContinuousOn (fun x : SKSharp.JointTimes 1 => (x, SKSharp.shortTieClip D H q))
        (SKSharp.jointDomain D 1 (· ≤ ·)) :=
      ContinuousOn.prodMk continuousOn_id continuousOn_const
    exact (continuous_apply i).comp_continuousOn
      (hcont'.comp h1 (fun x hx => ⟨hx, mem_univ _⟩))
  have hc2 : ContinuousOn (fun x => H * T.terms 1 (x, fun w => SKSharp.shortTieClip D H q w / H) i)
      (SKSharp.jointDomain D 1 (· ≤ ·)) := by
    have h1 : ContinuousOn (fun x : SKSharp.JointTimes 1 =>
        (x, fun w => SKSharp.shortTieClip D H q w / H)) (SKSharp.jointDomain D 1 (· ≤ ·)) :=
      ContinuousOn.prodMk continuousOn_id continuousOn_const
    exact continuousOn_const.mul ((continuous_apply i).comp_continuousOn
      (hcont'.comp h1 (fun x hx => ⟨hx, mem_univ _⟩)))
  have heq : Set.EqOn (fun x => T.terms 1 (x, SKSharp.shortTieClip D H q) i)
      (fun x => H * T.terms 1 (x, fun w => SKSharp.shortTieClip D H q w / H) i)
      (SKSharp.jointDomain D 1 (· < ·)) := by
    intro x hx
    show T.terms 1 (x, SKSharp.shortTieClip D H q) i =
      H * T.terms 1 (x, fun w => SKSharp.shortTieClip D H q w / H) i
    have h0 : T.terms 1 (x, SKSharp.shortTieClip D H q) =
        SKSharp.jointTerms D ht.1 (CompactRow.ofTrial D hm ht hc) SKSharp.shortTiePool 4 x
          (SKSharp.shortTieClip D H q) := (hid x hx _).1
    have h1 : T.terms 1 (x, fun w => SKSharp.shortTieClip D H q w / H) =
        SKSharp.jointTerms D ht.1 (CompactRow.ofTrial D hm ht hc) SKSharp.shortTiePool 4 x
          (fun w => SKSharp.shortTieClip D H q w / H) := (hid x hx _).1
    have hsm := congrFun (sx61Smul_jointTerms D ht.1 (CompactRow.ofTrial D hm ht hc)
      SKSharp.shortTiePool 4 x H (fun w => SKSharp.shortTieClip D H q w / H)) i
    beta_reduce at hsm
    rw [hG0] at hsm
    rw [h0, h1]
    exact hsm
  have hx0 := sx61MemV D hq hp hqp
  exact heq.of_subset_closure hc1 hc2 (sx61Sub D) hVU' hx0

private theorem sx61AeOfLe {α : Type} [MeasurableSpace α] {μ ν : Measure α} {P : α → Prop}
    (h : μ ≤ ν) (hP : ∀ᵐ x ∂ν, P x) : ∀ᵐ x ∂μ, P x := by
  rw [ae_iff] at hP ⊢
  have h1 := Measure.le_iff'.mp h {x | ¬ P x}
  rw [hP] at h1
  exact le_zero_iff.mp h1

private theorem sx61EndMeasurable (b : Bool) : Measurable (SKSharp.shortOrderedEnd b) := by
  cases b
  · exact measurable_snd
  · exact measurable_fst

public theorem ShortOrderedScaled : SKSharp.ShortOrderedScaledStatement := by
  intro _ hE s n d k hg
  have hClip : SKSharp.ClipSeedStatement := hE.2.1
  have hsize : d.D.N = d.f.m + 1 := d.f.size
  have hN : 2 ≤ d.D.N := by
    have h1 := d.f.hm
    omega
  have hmass : SKUpper.VarianceClockMassTransport d.D := d.x.geometry.2.2.1
  have hH : 0 < d.H := by
    have hr : 0 < d.x.r := SKSharp.radius_pos (n := d.D.N) (by omega)
    have hA : 0 < d.x.A := lt_of_lt_of_le one_pos d.x.one
    exact mul_pos hr (Real.rpow_pos_of_pos hA _)
  have hEnd : ∀ b : Bool, ∀ᵐ z ∂d.χ,
      SKSharp.shortOrderedEnd b z ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := by
    intro b
    have h1 : d.χ.map (SKSharp.shortOrderedEnd b) ≤ d.x.η := hg.geom.dom b
    have h2 : ∀ᵐ q ∂d.x.η, q ∈ Ioo (0:Level) 1 ∩ freeSupport d.D :=
      hg.geom.carrier.mono fun q hq => hq.1
    exact ae_of_ae_map (sx61EndMeasurable b).aemeasurable (sx61AeOfLe h1 h2)
  have hle : d.χ ≤ d.π := SKSharp.UpperFlank.selectedPairList_le _ _ _ _ _ _
  have hOrd : ∀ᵐ z ∂d.χ, z.2 ≤ z.1 := by
    have hp := d.pair.actual.pair
    exact (sx61AeOfLe hle hp).mono fun z h => le_of_lt h.1
  unfold SKSharp.ShortOrderedData.Scaled
  intro b
  filter_upwards [hEnd b, hEnd false, hOrd] with z hpb hqz hzle
  have hqp : z.2 ≤ SKSharp.shortOrderedEnd b z := by
    cases b
    · exact le_refl _
    · exact hzle
  dsimp only
  refine ⟨?_, ?_⟩
  · exact (sx61X d.D d.f.ht hN d.f.hc hmass hClip d.H hH (q := z.2) (p := SKSharp.shortOrderedEnd b z)
      hqz hpb hqp).symm
  · intro i
    exact sx61R d.D d.f.m d.f.hm d.f.ht d.f.hc d.f.T d.f.ready d.H hH
      (q := z.2) (p := SKSharp.shortOrderedEnd b z) hqz hpb hqp i

end SKSharp.Short.Proofs
