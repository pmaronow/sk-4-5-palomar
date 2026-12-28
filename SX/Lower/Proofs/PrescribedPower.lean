module
public import SX.Lower.Statements.Prescribed

namespace SKSharp.Lower.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames
open SKSharp.Heat.CompactShape SKSharp.Thermal QuantitativePaper
open SKSharp.Low SKSharp.LowerFork

set_option maxHeartbeats 1000000

private theorem pow_le_one_add_pow (a : ℝ) (ha : 0 ≤ a) (n : ℕ) :
    a ^ n ≤ 1 + a ^ (2 * n) := by
  rcases le_total a 1 with h | h
  · exact (pow_le_one₀ ha h).trans (le_add_of_nonneg_right (pow_nonneg ha _))
  · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)

private theorem one_add_pow_le (h : ℝ) (hh : 0 ≤ h) (n : ℕ) :
    (1 + h) ^ n ≤ (2:ℝ) ^ n * (1 + h ^ (2 * n)) := by
  have hmax : (max 1 h) ^ n ≤ 1 + h ^ (2 * n) := by
    rcases le_total 1 h with H | H
    · rw [max_eq_right H]
      exact pow_le_one_add_pow h hh n
    · rw [max_eq_left H, one_pow]
      exact le_add_of_nonneg_right (pow_nonneg hh _)
  have hsum : 1 + h ≤ 2 * max 1 h := by
    have := le_max_left 1 h
    have := le_max_right 1 h
    linarith
  calc (1 + h) ^ n ≤ (2 * max 1 h) ^ n := pow_le_pow_left₀ (by positivity) hsum n
    _ = (2:ℝ) ^ n * (max 1 h) ^ n := by rw [mul_pow]
    _ ≤ (2:ℝ) ^ n * (1 + h ^ (2 * n)) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)

private theorem summand_le (m : ℕ) (a y : ℝ) (h : Fin m → ℝ) (ha : 0 ≤ a) (hy : 0 ≤ y)
    (hh : ∀ t, 0 ≤ h t) :
    a ^ (m+1) * y + ∑ t, |1 + h t| ^ (m+1) * y ≤
      (2:ℝ) ^ (m+1) * ((m+1:ℝ) * y + a ^ (2*(m+1)) * y + ∑ t, h t ^ (2*(m+1)) * y) := by
  have hp : (1:ℝ) ≤ 2 ^ (m+1) := one_le_pow₀ (by norm_num)
  have h1 : a ^ (m+1) * y ≤ y + a ^ (2*(m+1)) * y := by
    have := mul_le_mul_of_nonneg_right (pow_le_one_add_pow a ha (m+1)) hy
    linarith
  have h2 : ∑ t, |1 + h t| ^ (m+1) * y ≤
      ∑ t, (2:ℝ) ^ (m+1) * (y + h t ^ (2*(m+1)) * y) := by
    apply Finset.sum_le_sum
    intro t _
    rw [abs_of_nonneg (by linarith [hh t])]
    have := mul_le_mul_of_nonneg_right (one_add_pow_le (h t) (hh t) (m+1)) hy
    linarith
  have h3 : ∑ t, (2:ℝ) ^ (m+1) * (y + h t ^ (2*(m+1)) * y) =
      (2:ℝ) ^ (m+1) * ((m:ℝ) * y + ∑ t, h t ^ (2*(m+1)) * y) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  have hB : 0 ≤ a ^ (2*(m+1)) * y := mul_nonneg (pow_nonneg ha _) hy
  rw [h3] at h2
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) hy, mul_nonneg (sub_nonneg.mpr hp) hB]

private theorem two_mul_le_pow (k : ℕ) : 2 * (k+1) ≤ 2 ^ (k+1) := by
  induction k with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

private theorem core {O : Type} (D : Trial) (ht : 0 < D.ρ) {m : ℕ}
    (L R : Fin m → O) (lev : Fin m → Level) (wid : Fin m → ℝ)
    (G : (O → Configuration D.N) → ℝ) {P0 : ℝ} (hP0 : 0 ≤ P0)
    (hG : ∀ g, |G g| ≤ P0 * ∏ t, (1 + |(overlap D.N (g (L t)) (g (R t)) -
        expectedSelfOverlap D (lev t)) / wid t|))
    (U : CompactTree (Name O)) (A : Cavity.Labels) (hA : A.card = 3) (j : ℕ) (hj : j ∈ A)
    {w : ℝ} (hw : 0 < w) (hne : ∀ i ∈ A, ¬ U.shareLeaf (mark i false) (mark i true)) :
    |productMoment D ht G A U| ≤ P0 * (w/2) * 2^(m+1) * ∑ i ∈ A.erase j,
      ((m+1:ℝ) * U.namedEval (trialCompleted D ht) D.profile.val D.s
          (fun v => SKSharp.Heat.Spine.localPower D
            (U.sharedLevel (mark i false) (mark i true)) 1 2
            (v (mark i false), v (mark i true))) +
        SKSharp.Heat.Spine.weightedPair D ht w (2*(m+1)) 2 (mark j false) (mark j true)
          (mark i false) (mark i true) (U.sharedLevel (mark j false) (mark j true)) U +
        ∑ t, SKSharp.Heat.Spine.weightedPair D ht (wid t) (2*(m+1)) 2
          (.inl (L t)) (.inl (R t)) (mark i false) (mark i true) (lev t) U) := by
  let t := (shapeOf U).1
  let P := spinLaw (trialCompleted D ht) D.profile.val D.s t (shapeOf U).2
  let _ := outcomeSingleton (S := Configuration D.N) t
  let _ : IsProbabilityMeasure P := spinLaw_probability _ _ _ _ _
  let ξ := readName t (S := Configuration D.N)
  let LP (q : Level) (u : ℝ) (k : ℕ) (a b : Name O) (z : Outcome (Configuration D.N) t) :=
    SKSharp.Heat.Spine.localPower D q u k (ξ z a, ξ z b)
  let K (z : Outcome (Configuration D.N) t) := P0 * (w/2) * 2^(m+1) * ∑ i ∈ A.erase j,
      ((m+1:ℝ) * LP (U.sharedLevel (mark i false) (mark i true)) 1 2
          (mark i false) (mark i true) z +
        LP (U.sharedLevel (mark j false) (mark j true)) w (2*(m+1))
            (mark j false) (mark j true) z *
          LP (U.sharedLevel (mark i false) (mark i true)) 1 2 (mark i false) (mark i true) z +
        ∑ r, LP (lev r) (wid r) (2*(m+1)) (.inl (L r)) (.inl (R r)) z *
          LP (U.sharedLevel (mark i false) (mark i true)) 1 2 (mark i false) (mark i true) z)
  have hK : ∫ z, K z ∂P = P0 * (w/2) * 2^(m+1) * ∑ i ∈ A.erase j,
      ((m+1:ℝ) * U.namedEval (trialCompleted D ht) D.profile.val D.s
          (fun v => SKSharp.Heat.Spine.localPower D
            (U.sharedLevel (mark i false) (mark i true)) 1 2
            (v (mark i false), v (mark i true))) +
        SKSharp.Heat.Spine.weightedPair D ht w (2*(m+1)) 2 (mark j false) (mark j true)
          (mark i false) (mark i true) (U.sharedLevel (mark j false) (mark j true)) U +
        ∑ t, SKSharp.Heat.Spine.weightedPair D ht (wid t) (2*(m+1)) 2
          (.inl (L t)) (.inl (R t)) (mark i false) (mark i true) (lev t) U) := by
    unfold K
    rw [integral_const_mul, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    rfl
  change |∫ z, G (old (ξ z)) * ∏ i ∈ A, markedFluctuation D i U (ξ z) ∂P| ≤ _
  rw [← hK]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) Integrable.of_finite (.of_forall fun z => ?_))
  let v := ξ z
  let Xf (i : ℕ) := markedFluctuation D i U v
  let c (r : Fin m) := (overlap D.N (v (.inl (L r))) (v (.inl (R r))) -
    expectedSelfOverlap D (lev r)) / wid r
  let H (r : Fin m) := 1 + |c r|
  have eY : ∀ i ∈ A, |Xf i| ^ 2 =
      LP (U.sharedLevel (mark i false) (mark i true)) 1 2 (mark i false) (mark i true) z := by
    intro i hi
    simp only [Xf, LP, markedFluctuation, ite_eq_right (hne i hi), SKSharp.Heat.Spine.localPower,
      atPair, div_one]
    rfl
  have eJ : |Xf j / w| ^ (2*(m+1)) =
      LP (U.sharedLevel (mark j false) (mark j true)) w (2*(m+1))
        (mark j false) (mark j true) z := by
    simp only [Xf, LP, markedFluctuation, ite_eq_right (hne j hj), SKSharp.Heat.Spine.localPower,
      atPair]
    rfl
  have hb : ∀ i ∈ A.erase j,
      (|Xf j / w| ^ (m+1) * |Xf i| ^ 2 + ∑ r, |H r| ^ (m+1) * |Xf i| ^ 2) ≤
        2^(m+1) * ((m+1:ℝ) * LP (U.sharedLevel (mark i false) (mark i true)) 1 2
            (mark i false) (mark i true) z +
          LP (U.sharedLevel (mark j false) (mark j true)) w (2*(m+1))
              (mark j false) (mark j true) z *
            LP (U.sharedLevel (mark i false) (mark i true)) 1 2 (mark i false) (mark i true) z +
          ∑ r, LP (lev r) (wid r) (2*(m+1)) (.inl (L r)) (.inl (R r)) z *
            LP (U.sharedLevel (mark i false) (mark i true)) 1 2
              (mark i false) (mark i true) z) := by
    intro i hi
    have := summand_le m (|Xf j / w|) (|Xf i| ^ 2) (fun r => |c r|) (abs_nonneg _)
      (sq_nonneg _) (fun _ => abs_nonneg _)
    rw [eY i (Finset.mem_of_mem_erase hi), eJ] at this
    rw [eY i (Finset.mem_of_mem_erase hi)]
    exact this
  have hprod : 0 ≤ ∏ r, H r := Finset.prod_nonneg fun r _ => by positivity
  have h1 : |G (old v) * ∏ i ∈ A, Xf i| ≤ P0 * |(∏ r, H r) * ∏ i ∈ A, Xf i| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hprod, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hG _) (abs_nonneg _)
  have h2 := local_cubic_AMGM (fun r => H r) (fun i => Xf i) A hA j hj hw
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hP0).trans ?_)
  have hs := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at hs
  calc P0 * ((w/2) * ∑ i ∈ A.erase j,
        (|Xf j / w| ^ (m+1) * |Xf i| ^ 2 + ∑ r, |H r| ^ (m+1) * |Xf i| ^ 2))
      ≤ P0 * ((w/2) * (2^(m+1) * ∑ i ∈ A.erase j,
        ((m+1:ℝ) * LP (U.sharedLevel (mark i false) (mark i true)) 1 2
            (mark i false) (mark i true) z +
          LP (U.sharedLevel (mark j false) (mark j true)) w (2*(m+1))
              (mark j false) (mark j true) z *
            LP (U.sharedLevel (mark i false) (mark i true)) 1 2 (mark i false) (mark i true) z +
          ∑ r, LP (lev r) (wid r) (2*(m+1)) (.inl (L r)) (.inl (R r)) z *
            LP (U.sharedLevel (mark i false) (mark i true)) 1 2
              (mark i false) (mark i true) z))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) hP0
    _ = K z := by unfold K; ring

private theorem namedEval_bridge {O : Type} (D : SKUpper.Trial) (ht : 0 < D.ρ)
    (T : SKSharp.Heat.CompactTree (Name O))
    (ho : T.orderedForks) (M : Finset (Name O)) {x y : Name O}
    (hx : x ∈ M) (hy : y ∈ M) (F : SKSharp.Path.PairSpin D → ℝ) :
    T.namedEval (SKSharp.Thermal.trialCompleted D ht) D.profile.val D.s
      (fun z => F (z x, z y)) =
      SKSharp.Heat.Spine.namedTrialEndpoint D ht M
        (fun a => F (readAssignment a x, readAssignment a y)) T := by
  unfold SKSharp.Heat.CompactTree.namedEval
    SKSharp.Heat.Spine.namedTrialEndpoint SKSharp.Heat.endpointValue
  dsimp only
  rw [SKSharp.Heat.CompactShape.clip_eq _ _ _
    (SKSharp.Heat.Sites.forward 0 T
      (SKSharp.Heat.Deletion.from_strict ho)),
    SKSharp.Heat.CompactShape.mapClocks_id]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hx, read_mem _ hy]

private theorem namedEval_pair {O : Type} [Fintype O] (D : SKUpper.Trial)
    {n : ℕ} (hn : 0 < n) (hN : D.N = n + 1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : SKSharp.WeakClock D)
    (hν : ∀ q, SKUpper.freeMeasure D {q} = 0)
    (T : SKSharp.Heat.CompactTree (Name O)) (ho : T.orderedForks)
    (hd : T.labels.Nodup) {x y : Name O} (hxy : x ≠ y)
    (hx : x ∈ T.labels) (hy : y ∈ T.labels) (hs : ¬ T.shareLeaf x y)
    (F : SKSharp.Path.PairSpin D → ℝ) :
    T.namedEval (SKSharp.Thermal.trialCompleted D hρ.1) D.profile.val D.s
      (fun z => F (z x, z y)) =
      ∫ ω, F ω.2 ∂SKUpper.replicaLaw D (T.sharedLevel x y) := by
  have hp := SKSharp.Heat.Spine.trialNamedEndpoint_pair D hn hN hρ clock hν
    T ho hd hxy hx hy hs F
  dsimp only at hp
  exact (namedEval_bridge D hρ.1 T ho _ (by simp) (by simp) F).trans hp

private theorem joint_fork_iff {j : ℕ} (τ : SKSharp.JointTimes j)
    (q : SKSharp.Heat.ClockLevel) :
    q ∈ (SKSharp.jointTree τ).forkNodes ↔ (∃ i, τ.1 i = q) ∨ τ.2 = q := by
  unfold SKSharp.jointTree
  rw [SKSharp.Heat.Placement.comb_forks]
  simp [SKSharp.jointPast, eq_comm]

private theorem price_key (Cm d k : ℕ) (hk : k ≤ d + 1) :
    (2:ℝ)^16 * Sides.price d Cm * Sides.price d 16 * ((2:ℝ)^(k+1) * (2*(k+1))) ≤
      Sides.price d (Cm + 36) := by
  unfold Sides.price
  generalize hN : (d+1)^2 = N
  have hN1 : d + 1 ≤ N := by rw [← hN]; exact Nat.le_self_pow two_ne_zero _
  have e1 : (2:ℝ)^16 ≤ 2^(16*N) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e2 : (2:ℝ)^(k+1) * (2*(k+1)) ≤ 2^(4*N) := by
    have h := two_mul_le_pow k
    have h' : ((2*(k+1) : ℕ) : ℝ) ≤ ((2^(k+1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    calc (2:ℝ)^(k+1) * (2*(k+1)) ≤ 2^(k+1) * 2^(k+1) :=
          mul_le_mul_of_nonneg_left h' (by positivity)
      _ = 2^(2*k+2) := by rw [← pow_add]; ring_nf
      _ ≤ 2^(4*N) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e3 : (2:ℝ)^((Cm+36)*N) = 2^(Cm*N) * 2^(16*N) * 2^(16*N) * 2^(4*N) := by
    rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  rw [e3]
  have p1 : (0:ℝ) ≤ 2^(Cm*N) := by positivity
  have p2 : (0:ℝ) ≤ 2^(16*N) := by positivity
  calc (2:ℝ)^16 * 2^(Cm*N) * 2^(16*N) * ((2:ℝ)^(k+1) * (2*(k+1)))
      = 2^(Cm*N) * 2^(16*N) * 2^16 * ((2:ℝ)^(k+1) * (2*(k+1))) := by ring
    _ ≤ 2^(Cm*N) * 2^(16*N) * 2^(16*N) * 2^(4*N) := by
        apply mul_le_mul _ e2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left e1 (by positivity)

private theorem mark_ne {O : Type} {i j : ℕ} (h : i ≠ j) (b c : Bool) :
    (mark i b : Name O) ≠ mark j c := by
  simp [mark, h]

private theorem mark_ne_self {O : Type} (i : ℕ) :
    (mark i false : Name O) ≠ mark i true := by
  simp [mark]

private theorem inl_ne_mark {O : Type} (o : O) (i : ℕ) (b : Bool) :
    (Sum.inl o : Name O) ≠ mark i b := by
  simp [mark]

public theorem PrescribedPower : SKSharp.Low.PrescribedPowerStatement := by
  unfold SKSharp.Low.PrescribedPowerStatement SKSharp.Low.Uniform
  intro hInputs P
  obtain ⟨Cg, hGeo⟩ := hInputs.geo P
  obtain ⟨Cm, hMom⟩ := hInputs.moments P
  have hCharts := hInputs.charts P
  refine ⟨Cm + 36, ?_⟩
  unfold SKSharp.Low.Along at hGeo hMom hCharts ⊢
  filter_upwards [hGeo, hMom, hCharts] with b hGb hMb hCb
  filter_upwards [hGb, hMb, hCb] with n hGn hMn hCn
  intro X hbX hnX
  have G : X.Geo Cg := hGn X hbX hnX
  have M : X.Moments Cm := hMn X hbX hnX
  have Ch : X.Charts := hCn X hbX hnX
  have hr : 0 < X.r := SKSharp.radius_pos (by have := X.hn; omega)
  intro s hs e x hx A hA U F hFrame
  have hdep : SKSharp.Low.depth s ≤ X.d := by
    unfold SKSharp.Low.depth
    omega
  have hnpos : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by
    rw [X.hN]
    omega
  have hfits : SKSharp.Sides.Fits X.r (SKSharp.Low.depth s) P.η := by
    obtain ⟨h0, h1⟩ := G.fits
    exact ⟨h0, fun i hi => h1 i (hi.trans hdep)⟩
  have hstage : ∀ i : SKSharp.Low.Index s,
      ∃ u : ℝ, SKSharp.Sides.Stage X.r (SKSharp.Low.depth s) u (X.oldWidth s i) := by
    intro i
    cases i with
    | none => exact ⟨X.offset s e, (Ch.stages s hdep).2 e⟩
    | some k => exact ⟨X.offsets s k, (Ch.stages s hdep).1 k⟩
  obtain ⟨B, M0, hd⟩ := G.design
  have hν : ∀ q, SKUpper.freeMeasure X.D {q} = 0 := by
    exact fun q => SKSharp.WeakClock.signed_atomless P.hβ hd X.formula q
  have hlabels : U.labels.Nodup := by
    rw [hFrame.names]
    exact Finset.nodup _
  have hmark_mem (i : ℕ) (b0 : Bool) (hi : i ∈ A) :
      MarkedNames.mark i b0 ∈ U.labels := by
    rw [hFrame.names]
    exact (MarkedNames.active_mark A i b0).2 hi
  have hinl_mem (o : SKSharp.JointName s.length) : (Sum.inl o : PName s) ∈ U.labels := by
    rw [hFrame.names]
    exact MarkedNames.active_original A o
  by_cases hhit : X.pHit s e x A U
  swap
  · left
    simp only [Sample.pTest, hhit, ↓reduceIte]
  by_cases hshare : ∃ i ∈ A, U.shareLeaf (MarkedNames.mark i false) (MarkedNames.mark i true)
  · obtain ⟨i, hi, his⟩ := hshare
    left
    simp only [Sample.pTest, hhit, ↓reduceIte,
      productMoment_shareLeaf_zero X.D X.ht.1 (X.test s x) U A hi his, mul_zero]
  have hne : ∀ i ∈ A, ¬ U.shareLeaf (MarkedNames.mark i false) (MarkedNames.mark i true) :=
    fun i hi hs0 => hshare ⟨i, hi, hs0⟩
  obtain ⟨j, hj, hqFork⟩ := hhit
  have hqOld : ∃ i : SKSharp.Low.Index s,
      U.sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true) =
        X.oldLevel s e x i := by
    have hiff := joint_fork_iff (X.times s e x)
      (U.sharedLevel (MarkedNames.mark j false) (MarkedNames.mark j true))
    rcases hiff.mp hqFork with ⟨i, hi⟩ | hm
    · exact ⟨some i, by simpa [Sample.times, Sample.past, Sample.oldLevel] using hi.symm⟩
    · exact ⟨none, by simpa [Sample.times, Sample.mark, Sample.oldLevel] using hm.symm⟩
  obtain ⟨idx, hqeq⟩ := hqOld
  obtain ⟨u0, hst⟩ := hstage idx
  have hw0 : X.r ≤ X.oldWidth s idx ∧
      X.oldWidth s idx ≤ X.r * Sides.price (SKSharp.Low.depth s) 16 :=
    ⟨(hst.admissible hr hfits).1, hst.top hr⟩
  have hw : 0 < X.oldWidth s idx := lt_of_lt_of_le hr hw0.1
  have hP0 : 0 ≤ Sides.price (SKSharp.Low.depth s) Cm := (Sides.price_pos _ _).le

  have hcore := core X.D X.ht.1 (m := s.length) (fun t => (some t, false))
    (fun t => (some t, true)) (X.past s x) (X.widths s) (X.test s x) hP0
    (fun g => M.envelope s hdep x hx g) U A hA j hj hw hne
  rw [hqeq] at hcore

  let k := s.length
  let bare (i : ℕ) : ℝ := Path.replicaMoment X.D
    (U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)) 1 2
  let piv (i : ℕ) : ℝ := SKSharp.Heat.Spine.weightedPair X.D X.ht.1 (X.oldWidth s idx)
    (2*(k+1)) 2 (MarkedNames.mark j false) (MarkedNames.mark j true)
    (MarkedNames.mark i false) (MarkedNames.mark i true) (X.oldLevel s e x idx) U
  let oldT (i : ℕ) (t : Fin k) : ℝ := SKSharp.Heat.Spine.weightedPair X.D X.ht.1
    (X.oldWidth s (some t)) (2*(k+1)) 2 (.inl (some t, false)) (.inl (some t, true))
    (MarkedNames.mark i false) (MarkedNames.mark i true) (X.oldLevel s e x (some t)) U
  have hbare : ∀ i ∈ A, U.namedEval (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
      (fun v => SKSharp.Heat.Spine.localPower X.D
        (U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)) 1 2
        (v (MarkedNames.mark i false), v (MarkedNames.mark i true))) = bare i := by
    intro i hi
    rw [namedEval_pair X.D hnpos hN X.ht X.hc hν U hFrame.ordered hlabels
      (mark_ne_self i) (hmark_mem i false hi) (hmark_mem i true hi) (hne i hi)]
    rfl
  let ι := {i : ℕ // i ∈ A.erase j} × Option (Option (Fin k))
  let f : ι → ℝ := fun z => z.2.elim (bare z.1.1)
    (fun o => o.elim (piv z.1.1) (fun t => oldT z.1.1 t))
  have hcharge : ∀ z : ι, X.PCharge s e x U (f z) := by
    rintro ⟨⟨i, hi⟩, o⟩
    have hiA := Finset.mem_of_mem_erase hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    refine ⟨MarkedNames.mark i false, MarkedNames.mark i true, hmark_mem i false hiA,
      hmark_mem i true hiA, mark_ne_self i, hne i hiA, ?_⟩
    rcases o with _ | _ | t
    · exact Or.inl rfl
    · refine Or.inr ⟨idx, MarkedNames.mark j false, MarkedNames.mark j true, ?_, hqeq, rfl⟩
      exact
        { distinct := ⟨mark_ne_self j, mark_ne (Ne.symm hij) _ _, mark_ne (Ne.symm hij) _ _,
            mark_ne (Ne.symm hij) _ _, mark_ne (Ne.symm hij) _ _, mark_ne_self i⟩
          nodup := hlabels
          left := hmark_mem j false hj
          right := hmark_mem j true hj
          first := hmark_mem i false hiA
          second := hmark_mem i true hiA
          localPair := hne j hj
          charged := hne i hiA }
    · refine Or.inr ⟨some t, .inl (some t, false), .inl (some t, true), ?_,
        (hFrame.old t).2, rfl⟩
      exact
        { distinct := ⟨by simp, inl_ne_mark _ _ _, inl_ne_mark _ _ _,
            inl_ne_mark _ _ _, inl_ne_mark _ _ _, mark_ne_self i⟩
          nodup := hlabels
          left := hinl_mem _
          right := hinl_mem _
          first := hmark_mem i false hiA
          second := hmark_mem i true hiA
          localPair := (hFrame.old t).1
          charged := hne i hiA }
  have hne2 : (A.erase j).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hj, hA]; norm_num
  obtain ⟨i0, hi0⟩ := hne2
  have : Nonempty ι := ⟨(⟨i0, hi0⟩, none)⟩
  obtain ⟨z0, hz0⟩ := Finite.exists_max f
  let bm := f z0
  have hfle : ∀ z, f z ≤ bm := hz0
  have hbm0 : 0 ≤ bm := le_trans
    (SKSharp.Heat.Spine.weightedPair_nonneg _ _ _ _ _ _ _ _ _ _ _) (hfle (⟨i0, hi0⟩, some none))

  have hS : ∑ i ∈ A.erase j,
      ((k+1:ℝ) * U.namedEval (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
          (fun v => SKSharp.Heat.Spine.localPower X.D
            (U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)) 1 2
            (v (MarkedNames.mark i false), v (MarkedNames.mark i true))) +
        SKSharp.Heat.Spine.weightedPair X.D X.ht.1 (X.oldWidth s idx) (2*(k+1)) 2
          (MarkedNames.mark j false) (MarkedNames.mark j true)
          (MarkedNames.mark i false) (MarkedNames.mark i true) (X.oldLevel s e x idx) U +
        ∑ t, SKSharp.Heat.Spine.weightedPair X.D X.ht.1 (X.widths s t) (2*(k+1)) 2
          (.inl (some t, false)) (.inl (some t, true))
          (MarkedNames.mark i false) (MarkedNames.mark i true) (X.past s x t) U) ≤
      4 * (k+1) * bm := by
    have hterm : ∀ i ∈ A.erase j,
        ((k+1:ℝ) * U.namedEval (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s
          (fun v => SKSharp.Heat.Spine.localPower X.D
            (U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true)) 1 2
            (v (MarkedNames.mark i false), v (MarkedNames.mark i true))) +
        SKSharp.Heat.Spine.weightedPair X.D X.ht.1 (X.oldWidth s idx) (2*(k+1)) 2
          (MarkedNames.mark j false) (MarkedNames.mark j true)
          (MarkedNames.mark i false) (MarkedNames.mark i true) (X.oldLevel s e x idx) U +
        ∑ t, SKSharp.Heat.Spine.weightedPair X.D X.ht.1 (X.widths s t) (2*(k+1)) 2
          (.inl (some t, false)) (.inl (some t, true))
          (MarkedNames.mark i false) (MarkedNames.mark i true) (X.past s x t) U) ≤
        2 * (k+1) * bm := by
      intro i hi
      rw [hbare i (Finset.mem_of_mem_erase hi)]
      have h1 : bare i ≤ bm := hfle (⟨i, hi⟩, none)
      have h2 : piv i ≤ bm := hfle (⟨i, hi⟩, some none)
      have h3 : ∑ t : Fin k, oldT i t ≤ ∑ _t : Fin k, bm :=
        Finset.sum_le_sum fun t _ => hfle (⟨i, hi⟩, some (some t))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      change (k+1:ℝ) * bare i + piv i + ∑ t : Fin k, oldT i t ≤ _
      have hk : (0:ℝ) ≤ k+1 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hk]
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_erase_of_mem hj, hA, nsmul_eq_mul]
    norm_num
    linarith
  right
  refine ⟨bm, hcharge z0, ?_⟩
  have hpm := hcore.trans (mul_le_mul_of_nonneg_left hS (by positivity))
  have hscal : |scalarFactor X.Q X.D.profile.val (pair (none,false) (none,true)) A U| ≤ 2^16 := by
    have := abs_scalarFactor X.Q X.D.profile.val (pair (none,false) (none,true))
      (fun z => (pair_abs (none,false) (none,true) z).le) A U
    rw [cumulantBound, hA] at this
    norm_num at this ⊢
    exact this
  have hkey := price_key Cm (SKSharp.Low.depth s) k (by unfold SKSharp.Low.depth; omega)
  have hpt : X.pTest s e x A U = scalarFactor X.Q X.D.profile.val (pair (none,false) (none,true))
      A U * productMoment X.D X.ht.1 (X.test s x) A U := by
    simp only [Sample.pTest, ite_eq_left (show X.pHit s e x A U from ⟨j, hj, hqFork⟩)]
  rw [hpt, abs_mul]
  set P0 := Sides.price (SKSharp.Low.depth s) Cm
  set p16 := Sides.price (SKSharp.Low.depth s) 16
  set w := X.oldWidth s idx
  have hp16 : 0 ≤ p16 := (Sides.price_pos _ _).le
  calc |scalarFactor X.Q X.D.profile.val (pair (none,false) (none,true)) A U| *
        |productMoment X.D X.ht.1 (X.test s x) A U|
      ≤ 2^16 * (P0 * (w/2) * 2^(k+1) * (4*(k+1)*bm)) :=
        mul_le_mul hscal hpm (abs_nonneg _) (by norm_num)
    _ = w * (2^16 * P0 * 2^(k+1) * (2*(k+1)) * bm) := by ring
    _ ≤ (X.r * p16) * (2^16 * P0 * 2^(k+1) * (2*(k+1)) * bm) :=
        mul_le_mul_of_nonneg_right hw0.2 (by positivity)
    _ = (2^16 * P0 * p16 * (2^(k+1) * (2*(k+1)))) * X.r * bm := by ring
    _ ≤ Sides.price (SKSharp.Low.depth s) (Cm + 36) * X.r * bm :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkey hr.le) hbm0

end SKSharp.Lower.Proofs
