module
public import SX.Short.Statements.TiesTrace

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open SKSharp SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Cavity
open SKSharp.Scalar SKSharp.Heat.MarkedNames

noncomputable section

local instance decName {O : Type} : DecidableEq (Name O) := Classical.decEq _

private lemma adm_smul {X : Type} (c : ℝ) {g : CompactTree X → ℝ}
    (hg : Sites.Admissible g) : Sites.Admissible (fun U => c * g U) where
  meas t := measurable_const.mul (hg.meas t)
  bdd := by
    obtain ⟨C, hC, hb⟩ := hg.bdd
    exact ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC,
      fun U => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb U) (norm_nonneg _)⟩

private lemma run_lin (μ : Paper.ParisiMeasure) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1)
    {X : Type} (a : ClockLevel) (xs : List X) (T : CompactTree X)
    (f g : CompactTree X → ℝ) (hf : Sites.Admissible f) (hg : Sites.Admissible g) (c : ℝ) :
    T.run (nativeScalarWeights μ s) a xs (fun U => f U - c * g U) =
      T.run (nativeScalarWeights μ s) a xs f - c * T.run (nativeScalarWeights μ s) a xs g := by
  have : IsFiniteMeasure (nativeScalarWeights μ s).free :=
    inferInstanceAs (IsFiniteMeasure (parisiFreeMeasure μ s))
  obtain ⟨A, hA, hAb⟩ := hf.bdd
  obtain ⟨B, hB, hBb⟩ := (adm_smul c hg).bdd
  have h := T.run_static_sub (nativeScalarWeights μ s) (nativeScalarWeights_bounded μ s hs) hA
    (nativeScalarWeights_left_measurable μ s) (nativeScalarWeights_right_measurable μ s) a xs f
    (fun U => c * g U) hf.scalar_treeMeasurable (adm_smul c hg).scalar_treeMeasurable hAb hBb
  rw [Sites.run_mul (nativeScalarWeights μ s) a xs T c g] at h
  exact h

private lemma clipped_lin {O : Type} [Fintype O] (D : Trial) (ht : 0 < D.ρ)
    (G1 G2 : (O → Configuration D.N) → ℝ) (c : ℝ) (i : ℕ) (T : CompactTree (Name O)) :
    Sites.clipped D ht (fun w => G1 w - c * G2 w) i T =
      Sites.clipped D ht G1 i T - c * Sites.clipped D ht G2 i T := by
  unfold Sites.clipped endpointValue
  dsimp only
  let _ := CompactShape.outcomeSingleton (S := Configuration D.N) (CompactShape.shapeOf T).1
  let _ := CompactShape.spinLaw_probability (Thermal.trialCompleted D ht) D.profile.val D.s
    (CompactShape.shapeOf T).1
    (CompactShape.mapClocks id (CompactShape.shapeOf T).1
      (CompactShape.clip 0 (CompactShape.shapeOf T).1 (CompactShape.shapeOf T).2))
  rw [← integral_const_mul, ← integral_sub Integrable.of_finite Integrable.of_finite]
  congr 1
  funext σ
  simp only [Sites.pairObservable]
  ring

private lemma scr_lin {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G1 G2 : (O → Configuration D.N) → ℝ) (c : ℝ) (i : ℕ) (U : CompactTree (Name O)) :
    Sites.scalarClockResponse D clock ht (fun w => G1 w - c * G2 w) i U =
      Sites.scalarClockResponse D clock ht G1 i U - c * Sites.scalarClockResponse D clock ht G2 i U := by
  unfold Sites.scalarClockResponse
  split_ifs with h
  · exact clipped_lin D ht G1 G2 c i _
  · ring

private lemma scr_adm {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (G : (O → Configuration D.N) → ℝ) (i : ℕ) :
    Sites.Admissible (Sites.scalarClockResponse D clock ht G i) := by
  refine ⟨(Sites.scalarClockResponse_ready D clock ht G i).meas.static, ?_⟩
  obtain ⟨C, hC, hF⟩ := (Sites.clipped_admissible D ht G i).bdd
  refine ⟨C, hC, fun U => ?_⟩
  unfold Sites.scalarClockResponse
  split_ifs with h
  · exact hF _
  · simpa only [norm_zero] using hC

private def phiF {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (μ : Paper.ParisiMeasure) (a b : O) (G : (O → Configuration D.N) → ℝ) (i : ℕ) :
    CompactTree (Name O) → ℝ :=
  fun U => Sites.scalarClockResponse D clock ht G i U *
    scalarCovariance (siteScalarBeta D) μ (keepPair (.inl a) (.inl b))
      (keepPair (mark i false) (mark i true)) U

set_option maxHeartbeats 1000000 in
private lemma phi_adm {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (μ : Paper.ParisiMeasure) (a b : O) (G : (O → Configuration D.N) → ℝ) (i : ℕ) :
    Sites.Admissible (phiF D clock ht μ a b G i) := by
  have hB₀ := scr_adm D clock ht G i
  have hcov : Sites.Admissible (fun U => scalarCovariance (siteScalarBeta D) μ
      (keepPair (.inl a) (.inl b)) (keepPair (mark i false) (mark i true)) U) := by
    unfold scalarCovariance scalarSelected
    exact ((admissible_maskedScalarTree (siteScalarBeta D) μ 0
        (fun z => keepPair (.inl a) (.inl b) z || keepPair (mark i false) (mark i true) z) 0).scalar_sub
      ((admissible_maskedScalarTree (siteScalarBeta D) μ 0 (keepPair (.inl a) (.inl b)) 0).scalar_mul
        (admissible_maskedScalarTree (siteScalarBeta D) μ 0 (keepPair (mark i false) (mark i true)) 0)))
  unfold phiF
  exact hB₀.scalar_mul hcov

private lemma phiF_lin {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (μ : Paper.ParisiMeasure) (a b : O) (G1 G2 : (O → Configuration D.N) → ℝ) (c : ℝ) (i : ℕ) :
    phiF D clock ht μ a b (fun w => G1 w - c * G2 w) i =
      fun U => phiF D clock ht μ a b G1 i U - c * phiF D clock ht μ a b G2 i U := by
  funext U
  unfold phiF
  rw [scr_lin]
  ring

private lemma ret_lin (q : ClockLevel) {X : Type} (x y : X) (f g : CompactTree X → ℝ) (c : ℝ) :
    retainedSplitTest q x y (fun U => f U - c * g U) =
      fun U => retainedSplitTest q x y f U - c * retainedSplitTest q x y g U := by
  funext U
  unfold retainedSplitTest
  split_ifs <;> ring

private lemma scalarOff_lin {O : Type} [Fintype O] (D : Trial) (clock : WeakClock D) (ht : 0 < D.ρ)
    (μ : Paper.ParisiMeasure) (hs : D.s ∈ Icc (0:ℝ) 1)
    (G1 G2 : (O → Configuration D.N) → ℝ) (c : ℝ) (a b : O) (i : ℕ)
    (T : CompactTree (Name O)) (q : ClockLevel) :
    scalarLinearOff D clock ht (fun w => G1 w - c * G2 w) a b i μ T q =
      scalarLinearOff D clock ht G1 a b i μ T q - c * scalarLinearOff D clock ht G2 a b i μ T q := by
  have hform (G : (O → Configuration D.N) → ℝ) :
      scalarLinearOff D clock ht G a b i μ T q =
        T.run (nativeScalarWeights μ D.s) 0 (marks i) (phiF D clock ht μ a b G i) -
          T.run (nativeScalarWeights μ D.s) 0 (marks i)
            (retainedSplitTest q (mark i false) (mark i true) (phiF D clock ht μ a b G i)) := by
    rw [scalarLinearOff_eq_full_sub_tie]
    rfl
  rw [hform, hform, hform, phiF_lin, ret_lin]
  rw [run_lin μ D.s hs 0 (marks i) T _ _ (phi_adm D clock ht μ a b G1 i)
    (phi_adm D clock ht μ a b G2 i) c]
  rw [run_lin μ D.s hs 0 (marks i) T _ _
    ((phi_adm D clock ht μ a b G1 i).scalar_retained q (mark i false) (mark i true))
    ((phi_adm D clock ht μ a b G2 i).scalar_retained q (mark i false) (mark i true)) c]
  ring

private lemma lro_lin {n : ℕ} {O : Type} [Fintype O] (D : Trial) (hn : 0 < n) (hN : D.N = n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (mass : VarianceClockMassTransport D)
    (Q : CompactRow n) (hQ : Q = CompactRow.ofTrial D hn hρ clock)
    (G1 G2 G3 : (O → Configuration D.N) → ℝ) (c : ℝ) (hG3 : ∀ w, G3 w = G1 w - c * G2 w)
    (a b : O) (hab : a ≠ b) (i : ℕ) (T : CompactTree (Name O)) (hO : T.orderedForks)
    (hPre : Sites.Before 0 T) (hL : T.labels = (active ∅).val) (p : ClockLevel) :
    linearResponseOff D hρ.1 Q G3 a b T i p =
      linearResponseOff D hρ.1 Q G1 a b T i p - c * linearResponseOff D hρ.1 Q G2 a b T i p := by
  have hss : D.s ∈ Icc (0:ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have e : G3 = fun w => G1 w - c * G2 w := funext hG3
  subst e
  subst hQ
  rw [linearResponseOff_eq_scalarLinearOff D hn hN hρ clock mass _ a b hab i T hO hPre hL p,
    linearResponseOff_eq_scalarLinearOff D hn hN hρ clock mass G1 a b hab i T hO hPre hL p,
    linearResponseOff_eq_scalarLinearOff D hn hN hρ clock mass G2 a b hab i T hO hPre hL p]
  exact scalarOff_lin D clock hρ.1 (imageProfile D) hss G1 G2 c a b i _ _

private lemma collapse_pool (α : ℝ) (f : ℕ → ℝ) (v : ℝ) (h : ∀ i, α * f i = v) :
    α * poolAverage shortTiePool 1 (fun A => f (combMark A)) = v := by
  by_cases hα : α = 0
  · have h0 := h 0
    rw [hα, zero_mul] at h0
    rw [hα, zero_mul]
    exact h0
  · have hf : ∀ i, f i = f 0 := fun i => mul_left_cancel₀ hα ((h i).trans (h 0).symm)
    have hpool : 1 ≤ shortTiePool.card := by simp [shortTiePool]
    rw [combPool_congr shortTiePool 1 (f := fun A => f (combMark A)) (g := fun _ => f 0)
      (fun A _ => hf (combMark A)), poolAverage_const shortTiePool hpool (f 0)]
    exact h 0

private lemma first_pos {n : ℕ} (D : Trial) (x : JointTimes (n+1))
    (hx : x ∈ jointDomain D (n+1) (· < ·)) : 0 < x.1 0 := by
  have hts : ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D := hx.2
  exact (hts (x.1 0) (by simp)).1.1

private lemma before_joint {n : ℕ} (x : JointTimes (n+1)) (h0 : 0 < x.1 0) :
    Sites.Before 0 (jointTree x) := by
  unfold jointTree jointPast
  simp only [List.ofFn_succ, comb_cons]
  unfold Sites.Before
  intro p cs h
  injection h with h1 _
  rw [← h1]
  exact h0

end

public theorem ShortTieOff : SKSharp.ShortTieOffStatement := by
  intro hS d T n hcore x hx hxc hlt G hG
  have hG' : IgnoresMovingPair (D := d.D) G (none,false) (none,true) := hG
  have hcard : shortTiePool.card = 4 + 1 := by simp [shortTiePool]
  have hSx := hS d.D d.m d.hm d.hN d.ht d.hc d.mass (n+1) 4 shortTiePool (by norm_num) hcard x hx
    (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => (1:ℝ)) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => rfl)
  have hO : (jointTree x).orderedForks := hSx.1
  have hL : (jointTree x).labels = (active ∅).val := hSx.2.2.1
  have hR1 : jointTerms d.D d.ht.1 d.row shortTiePool 4 x (fun _ => (1:ℝ)) 1 = 0 :=
    hSx.2.2.2.2.2.1 (fun _ => rfl)
  have hPre : Sites.Before 0 (jointTree x) := before_joint x (first_pos d.D x hx)
  have hTerm : ∀ G' : JointTest (n+1) d.D.N, T.terms (n+1) (x,G') 1 =
      d.row.alpha/2 * poolAverage shortTiePool 1 (fun A =>
        linearResponseOff d.D d.ht.1 d.row G' (none,false) (none,true) (jointTree x) (combMark A) x.2) :=
    fun G' => congrFun (hcore.termsEq x hx G') 1
  have hOff : ∀ G' : JointTest (n+1) d.D.N, shortTieIgnores d.D G' → ∀ i : ℕ,
      T.off (n+1) (x,G') = d.row.alpha/2 *
        linearResponseOff d.D d.ht.1 d.row G' (none,false) (none,true) (jointTree x) i x.2 :=
    fun G' hG'' i => (hcore.strict x hxc hlt G' hG'' i (i+1) (by omega)).1
  have hColl : ∀ G' : JointTest (n+1) d.D.N, shortTieIgnores d.D G' →
      T.terms (n+1) (x,G') 1 = T.off (n+1) (x,G') := by
    intro G' hG''
    rw [hTerm G']
    exact collapse_pool _ (fun i => linearResponseOff d.D d.ht.1 d.row G' (none,false) (none,true)
      (jointTree x) i x.2) _ (fun i => (hOff G' hG'' i).symm)
  have hK0 : T.off (n+1) (x, fun _ => (1:ℝ)) = 0 := by
    rw [← hColl (fun _ => (1:ℝ)) (fun _ _ _ => rfl), congrFun (hcore.termsEq x hx (fun _ => (1:ℝ))) 1]
    exact hR1
  have hKlro : d.row.alpha/2 * linearResponseOff d.D d.ht.1 d.row (fun _ => (1:ℝ)) (none,false)
      (none,true) (jointTree x) 0 x.2 = 0 :=
    ((hOff (fun _ => (1:ℝ)) (fun _ _ _ => rfl) 0).symm).trans hK0
  have hz : linearResponseOff d.D d.ht.1 d.row (fun _ => (0:ℝ)) (none,false) (none,true)
      (jointTree x) 0 x.2 = 0 := by
    have h := lro_lin d.D d.hm d.hN d.ht d.hc d.mass d.row rfl (fun _ => (0:ℝ)) (fun _ => (0:ℝ))
      (fun _ => (0:ℝ)) 1 (fun w => by show (0:ℝ) = 0 - 1 * 0; ring) (none,false) (none,true)
      (by simp) 0 (jointTree x) hO hPre hL x.2
    linarith
  unfold ShortTieOffAt
  refine ⟨hColl G hG, ?_, ?_⟩
  · intro c
    have hign : shortTieIgnores d.D (fun w => G w - c) := fun z z' h => by
      show G z - c = G z' - c
      rw [hG' z z' h]
    have hlin := lro_lin d.D d.hm d.hN d.ht d.hc d.mass d.row rfl G (fun _ => (1:ℝ)) (fun w => G w - c) c
      (fun w => by show G w - c = G w - c * 1; ring) (none,false) (none,true) (by simp) 0
      (jointTree x) hO hPre hL x.2
    rw [hOff _ hign 0, hOff G hG 0, hlin]
    linear_combination (-c) * hKlro
  · intro c
    have hign : shortTieIgnores d.D (fun w => c * G w) := fun z z' h => by
      show c * G z = c * G z'
      rw [hG' z z' h]
    have hw := lro_lin d.D d.hm d.hN d.ht d.hc d.mass d.row rfl (fun _ => (0:ℝ)) G (fun w => c * G w) (-c)
      (fun w => by show c * G w = 0 - (-c) * G w; ring) (none,false) (none,true) (by simp) 0
      (jointTree x) hO hPre hL x.2
    rw [hOff _ hign 0, hOff G hG 0, hw, hz]
    ring

end SKSharp.Short.Proofs
