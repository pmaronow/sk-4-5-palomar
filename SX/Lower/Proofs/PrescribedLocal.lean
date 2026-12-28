module
public import SX.Lower.Statements.Prescribed

namespace SKSharp.Lower.Proofs

private theorem nat_le_two_pow_real (n : ℕ) : (n : ℝ) ≤ (2:ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1:ℝ) ≤ (2:ℝ) ^ k := one_le_pow₀ (by norm_num)
    push_cast
    rw [pow_succ]
    linarith

private theorem sqrt_le_of_sq_le {x A : ℝ} (hA : 0 ≤ A) (h : x ≤ A ^ 2) :
    Real.sqrt x ≤ A :=
  (Real.sqrt_le_sqrt h).trans (le_of_eq (Real.sqrt_sq hA))

private theorem arith_bare (Cg N : ℕ) (hN : 1 ≤ N) :
    ((2:ℝ) ^ (16 * N ^ 2)) ^ 2 * ((2:ℝ) ^ Cg * ((2:ℕ):ℝ) ^ 7) ^ 2 ≤
      (2:ℝ) ^ ((300 + 6 * Cg) * N ^ 2) := by
  have h2 : ((2:ℕ):ℝ) = 2 := by norm_num
  rw [h2]
  have hQ : ((2:ℝ) ^ Cg * 2 ^ 7) ^ 2 = (2:ℝ) ^ (2 * Cg + 14) := by ring
  rw [hQ, ← pow_mul, ← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  have h4 : 1 ≤ N ^ 2 := by nlinarith
  have h3 : Cg ≤ Cg * N ^ 2 := by nlinarith
  nlinarith

private theorem arith_local (Cg len N : ℕ) (hlen : len ≤ N) (hN : 1 ≤ N) :
    ((2:ℝ) ^ Cg * ((2 * (2 * (len + 1)) : ℕ) : ℝ) ^ 7) ^ (2 * (len + 1)) *
      ((2:ℝ) ^ (16 * N ^ 2)) ^ 2 * ((2:ℝ) ^ Cg * ((2 * 2 : ℕ) : ℝ) ^ 7) ^ 2 ≤
      (2:ℝ) ^ ((300 + 6 * Cg) * N ^ 2) := by
  have hK8 : 2 * (2 * (len + 1)) ≤ 8 * N := by omega
  have hm4 : 2 * (len + 1) ≤ 4 * N := by omega
  have hKr : ((2 * (2 * (len + 1)) : ℕ) : ℝ) ^ 7 ≤ (2:ℝ) ^ (56 * N) := by
    have h1 : ((2 * (2 * (len + 1)) : ℕ) : ℝ) ≤ (2:ℝ) ^ (8 * N) :=
      (nat_le_two_pow_real _).trans (pow_le_pow_right₀ (by norm_num) hK8)
    have h0 : (0:ℝ) ≤ ((2 * (2 * (len + 1)) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc ((2 * (2 * (len + 1)) : ℕ) : ℝ) ^ 7 ≤ ((2:ℝ) ^ (8 * N)) ^ 7 :=
          pow_le_pow_left₀ h0 h1 7
      _ = (2:ℝ) ^ (56 * N) := by
          rw [← pow_mul]
          congr 1
          ring
  have hA : (2:ℝ) ^ Cg * ((2 * (2 * (len + 1)) : ℕ) : ℝ) ^ 7 ≤ (2:ℝ) ^ (Cg + 56 * N) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left hKr (by positivity)
  have hA' : ((2:ℝ) ^ Cg * ((2 * (2 * (len + 1)) : ℕ) : ℝ) ^ 7) ^ (2 * (len + 1)) ≤
      (2:ℝ) ^ ((Cg + 56 * N) * (4 * N)) := by
    calc ((2:ℝ) ^ Cg * ((2 * (2 * (len + 1)) : ℕ) : ℝ) ^ 7) ^ (2 * (len + 1))
        ≤ ((2:ℝ) ^ (Cg + 56 * N)) ^ (2 * (len + 1)) :=
          pow_le_pow_left₀ (by positivity) hA _
      _ = (2:ℝ) ^ ((Cg + 56 * N) * (2 * (len + 1))) := by rw [← pow_mul]
      _ ≤ (2:ℝ) ^ ((Cg + 56 * N) * (4 * N)) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (le_refl _) hm4)
  have hP : ((2:ℝ) ^ (16 * N ^ 2)) ^ 2 = (2:ℝ) ^ (32 * N ^ 2) := by
    rw [← pow_mul]
    congr 1
    ring
  have hQ : ((2:ℝ) ^ Cg * ((2 * 2 : ℕ) : ℝ) ^ 7) ^ 2 = (2:ℝ) ^ (2 * Cg + 28) := by
    have h4 : ((2 * 2 : ℕ) : ℝ) = (2:ℝ) ^ 2 := by norm_num
    rw [h4]
    ring
  have hfin : ((2:ℝ) ^ Cg * ((2 * (2 * (len + 1)) : ℕ) : ℝ) ^ 7) ^ (2 * (len + 1)) *
      ((2:ℝ) ^ (16 * N ^ 2)) ^ 2 * ((2:ℝ) ^ Cg * ((2 * 2 : ℕ) : ℝ) ^ 7) ^ 2 ≤
      (2:ℝ) ^ ((Cg + 56 * N) * (4 * N)) * (2:ℝ) ^ (32 * N ^ 2) * (2:ℝ) ^ (2 * Cg + 28) := by
    rw [hP, hQ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by positivity))
      (by positivity)
  have hexp : (Cg + 56 * N) * (4 * N) + 32 * N ^ 2 + (2 * Cg + 28) ≤ (300 + 6 * Cg) * N ^ 2 := by
    have h1 : N ≤ N ^ 2 := by nlinarith
    have h2 : Cg * N ≤ Cg * N ^ 2 := Nat.mul_le_mul (le_refl _) h1
    have h3 : Cg ≤ Cg * N ^ 2 := by nlinarith
    have h4 : 1 ≤ N ^ 2 := by nlinarith
    nlinarith
  calc ((2:ℝ) ^ Cg * ((2 * (2 * (len + 1)) : ℕ) : ℝ) ^ 7) ^ (2 * (len + 1)) *
        ((2:ℝ) ^ (16 * N ^ 2)) ^ 2 * ((2:ℝ) ^ Cg * ((2 * 2 : ℕ) : ℝ) ^ 7) ^ 2
      ≤ (2:ℝ) ^ ((Cg + 56 * N) * (4 * N)) * (2:ℝ) ^ (32 * N ^ 2) * (2:ℝ) ^ (2 * Cg + 28) := hfin
    _ = (2:ℝ) ^ ((Cg + 56 * N) * (4 * N) + 32 * N ^ 2 + (2 * Cg + 28)) := by
        rw [← pow_add, ← pow_add]
    _ ≤ (2:ℝ) ^ ((300 + 6 * Cg) * N ^ 2) := pow_le_pow_right₀ (by norm_num) hexp

set_option maxHeartbeats 1000000 in
public theorem PrescribedLocal : SKSharp.Low.PrescribedLocalStatement := by
  unfold SKSharp.Low.PrescribedLocalStatement SKSharp.Low.Uniform
  intro hI P
  obtain ⟨Cg, hG⟩ := hI.geo P
  have hC := hI.charts P
  refine ⟨300 + 6 * Cg, ?_⟩
  unfold SKSharp.Low.Along at hG hC ⊢
  filter_upwards [hG, hC] with b hGb hCb
  filter_upwards [hGb, hCb] with n hGn hCn
  intro X hbX hnX
  have G : X.Geo Cg := hGn X hbX hnX
  have Ch : X.Charts := hCn X hbX hnX
  intro s hs e x hx A _hA U F hF b hb
  have hdep : SKSharp.Low.depth s ≤ X.d := by
    unfold SKSharp.Low.depth
    omega
  have hD2 : 2 ≤ X.D.N := by
    have := X.hN
    have := X.hn
    omega
  have hr : 0 < X.r := by
    show 0 < SKSharp.radius X.n
    exact SKSharp.radius_pos (by have := X.hn; omega)
  have hNeq : X.D.N = X.n - 1 + 1 := by
    have := X.hN
    have := X.hn
    omega
  have hnpos : 0 < X.n - 1 := by
    have := X.hn
    omega
  have hN1 : 1 ≤ SKSharp.Low.depth s + 1 := by omega
  have hlenN : s.length ≤ SKSharp.Low.depth s + 1 := by
    unfold SKSharp.Low.depth
    omega
  have hfits : SKSharp.Sides.Fits X.r (SKSharp.Low.depth s) P.η := by
    obtain ⟨g1, g2⟩ := G.fits
    unfold SKSharp.Sides.Fits
    exact ⟨g1, fun i hi => g2 i (hi.trans hdep)⟩

  have hstg : ∀ i : SKSharp.Low.Index s,
      ∃ u : ℝ, SKSharp.Sides.Stage X.r (SKSharp.Low.depth s) u (X.oldWidth s i) := by
    intro i
    cases i with
    | none => exact ⟨X.offset s e, (Ch.stages s hdep).2 e⟩
    | some j => exact ⟨X.offsets s j, (Ch.stages s hdep).1 j⟩
  have hWb : ∀ i : SKSharp.Low.Index s, X.r ≤ X.oldWidth s i ∧
      X.oldWidth s i ≤ X.r * (2:ℝ) ^ (16 * (SKSharp.Low.depth s + 1) ^ 2) := by
    intro i
    obtain ⟨u, hu⟩ := hstg i
    exact ⟨(hu.admissible hr hfits).1, hu.top hr⟩
  have hpos : ∀ i : SKSharp.Low.Index s, 0 < X.oldWidth s i := fun i =>
    lt_of_lt_of_le hr (hWb i).1

  have hmom : ∀ (i : SKSharp.Low.Index s) (k : ℕ), 2 ≤ k →
      SKSharp.Path.replicaMoment X.D (X.oldLevel s e x i) (X.oldWidth s i) k ≤
        ((2:ℝ) ^ Cg * (k:ℝ) ^ 7) ^ k := by
    intro i k hk
    cases i with
    | none =>
      exact G.localMoment (SKSharp.Low.depth s) hdep (X.offset s e) (X.width s)
        ((Ch.stages s hdep).2 e) x hx k hk
    | some j =>
      exact G.localMoment (SKSharp.Low.depth s) hdep (X.offsets s j) (X.widths s j)
        ((Ch.stages s hdep).1 j) x hx k hk

  have hscaled : ∀ (i : SKSharp.Low.Index s) (k : ℕ), 2 ≤ k →
      SKSharp.Path.replicaMoment X.D (X.oldLevel s e x i) 1 k ≤
        (X.r * (2:ℝ) ^ (16 * (SKSharp.Low.depth s + 1) ^ 2)) ^ k *
          ((2:ℝ) ^ Cg * (k:ℝ) ^ 7) ^ k := by
    intro i k hk
    rw [SKSharp.Energy.replicaMoment_scale X.D (X.oldLevel s e x i) (hpos i) k]
    exact mul_le_mul (pow_le_pow_left₀ (hpos i).le (hWb i).2 k) (hmom i k hk)
      (SKSharp.Energy.replicaMoment_nonneg' _ _ _ _)
      (pow_nonneg (mul_nonneg hr.le (by positivity)) _)

  have hnn : ∀ (i k : SKSharp.Low.Index s) (q z : SKUpper.Level),
      0 ≤ SKSharp.Heat.Spine.farEnvelope X.D X.ht.1 (X.oldWidth s i) (2 * (s.length + 1)) 2
        (X.oldLevel s e x i) (X.oldLevel s e x k) q z := fun i k q z =>
    SKSharp.Heat.Spine.farEnvelope_nonneg X.D hD2 X.ht.1 _ _ _ _ _ _ _
  have hcovT : ∀ (i k : SKSharp.Low.Index s) (q z : SKUpper.Level),
      SKSharp.Heat.Spine.farEnvelope X.D X.ht.1 (X.oldWidth s i) (2 * (s.length + 1)) 2
        (X.oldLevel s e x i) (X.oldLevel s e x k) q z ≤ X.cover s e x q z := by
    intro i k q z
    unfold SKSharp.Low.Sample.cover
    have h2 : SKSharp.Heat.Spine.farEnvelope X.D X.ht.1 (X.oldWidth s i) (2 * (s.length + 1)) 2
        (X.oldLevel s e x i) (X.oldLevel s e x k) q z ≤
        ∑ k' : SKSharp.Low.Index s, SKSharp.Heat.Spine.farEnvelope X.D X.ht.1
          (X.oldWidth s i) (2 * (s.length + 1)) 2 (X.oldLevel s e x i) (X.oldLevel s e x k') q z :=
      Finset.single_le_sum (f := fun k' => SKSharp.Heat.Spine.farEnvelope X.D X.ht.1
        (X.oldWidth s i) (2 * (s.length + 1)) 2 (X.oldLevel s e x i) (X.oldLevel s e x k') q z)
        (fun k' _ => hnn i k' q z) (Finset.mem_univ k)
    have h3 : ∑ k' : SKSharp.Low.Index s, SKSharp.Heat.Spine.farEnvelope X.D X.ht.1
          (X.oldWidth s i) (2 * (s.length + 1)) 2 (X.oldLevel s e x i) (X.oldLevel s e x k') q z ≤
        ∑ i' : SKSharp.Low.Index s, ∑ k' : SKSharp.Low.Index s,
          SKSharp.Heat.Spine.farEnvelope X.D X.ht.1 (X.oldWidth s i') (2 * (s.length + 1)) 2
            (X.oldLevel s e x i') (X.oldLevel s e x k') q z :=
      Finset.single_le_sum (f := fun i' => ∑ k' : SKSharp.Low.Index s,
          SKSharp.Heat.Spine.farEnvelope X.D X.ht.1 (X.oldWidth s i') (2 * (s.length + 1)) 2
            (X.oldLevel s e x i') (X.oldLevel s e x k') q z)
        (fun i' _ => Finset.sum_nonneg fun k' _ => hnn i' k' q z) (Finset.mem_univ i)
    have hM := SKSharp.Energy.replicaMoment_nonneg' X.D q 1 2
    linarith
  have hcovD : ∀ q z : SKUpper.Level,
      SKSharp.Path.replicaMoment X.D q 1 2 ≤ X.cover s e x q z := by
    intro q z
    unfold SKSharp.Low.Sample.cover
    exact le_add_of_nonneg_right
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hnn i k q z)

  obtain ⟨u, v, hu, hv, huv, hnot, hcase⟩ := hb
  have hnodup : U.labels.Nodup := by
    rw [hF.names]
    exact Finset.nodup _
  have hq1 : U.sharedLevel u v ∈ U.forkNodes :=
    SKSharp.Heat.CompactTree.sharedLevel_mem hnodup hu hv hnot
  rcases hcase with hb1 | ⟨i, a, c, hpair, hac, hbeq⟩
  ·
    subst hb1
    rcases hF.subset _ hq1 with ⟨j, hj⟩ | hfr
    · left
      rw [← hj]
      refine le_trans (hscaled j 2 le_rfl) ?_
      show _ ≤ (2:ℝ) ^ ((300 + 6 * Cg) * (SKSharp.Low.depth s + 1) ^ 2) * X.r ^ 2
      have hb2 := arith_bare Cg (SKSharp.Low.depth s + 1) hN1
      calc _ = X.r ^ 2 * (((2:ℝ) ^ (16 * (SKSharp.Low.depth s + 1) ^ 2)) ^ 2 *
            ((2:ℝ) ^ Cg * ((2:ℕ):ℝ) ^ 7) ^ 2) := by ring
        _ ≤ X.r ^ 2 * (2:ℝ) ^ ((300 + 6 * Cg) * (SKSharp.Low.depth s + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
        _ = (2:ℝ) ^ ((300 + 6 * Cg) * (SKSharp.Low.depth s + 1) ^ 2) * X.r ^ 2 := mul_comm _ _
    · right
      exact ⟨U.sharedLevel u v, hfr, U.sharedLevel u v, hfr, hcovD _ _⟩
  ·
    subst hbeq
    have hν : ∀ q, SKUpper.freeMeasure X.D {q} = 0 := by
      obtain ⟨B, M, hd⟩ := G.design
      exact fun q => SKSharp.WeakClock.signed_atomless P.hβ hd X.formula q
    by_cases hqold : ∃ j : SKSharp.Low.Index s, X.oldLevel s e x j = U.sharedLevel u v
    · obtain ⟨j, hj⟩ := hqold
      left
      have hloc := SKSharp.Heat.Spine.weightedPair_local X.D (n := X.n - 1) hnpos hNeq X.ht
        X.hc hν hpair hF.ordered (X.oldWidth s i) (2 * (s.length + 1)) 2 hac rfl
      rw [← hj] at hloc
      have hsT : Real.sqrt (SKSharp.Path.replicaMoment X.D (X.oldLevel s e x i)
          (X.oldWidth s i) (2 * (2 * (s.length + 1)))) ≤
          ((2:ℝ) ^ Cg * ((2 * (2 * (s.length + 1)) : ℕ) : ℝ) ^ 7) ^ (2 * (s.length + 1)) := by
        apply sqrt_le_of_sq_le (by positivity)
        have e2 : (((2:ℝ) ^ Cg * ((2 * (2 * (s.length + 1)) : ℕ) : ℝ) ^ 7) ^
            (2 * (s.length + 1))) ^ 2 =
            ((2:ℝ) ^ Cg * ((2 * (2 * (s.length + 1)) : ℕ) : ℝ) ^ 7) ^
              (2 * (2 * (s.length + 1))) := by
          rw [← pow_mul]
          congr 1
          ring
        rw [e2]
        exact hmom i _ (by omega)
      have hsQ : Real.sqrt (SKSharp.Path.replicaMoment X.D (X.oldLevel s e x j) 1 (2 * 2)) ≤
          (X.r * (2:ℝ) ^ (16 * (SKSharp.Low.depth s + 1) ^ 2)) ^ 2 *
            ((2:ℝ) ^ Cg * ((2 * 2 : ℕ) : ℝ) ^ 7) ^ 2 := by
        apply sqrt_le_of_sq_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        refine le_trans (hscaled j (2 * 2) (by norm_num)) (le_of_eq ?_)
        ring
      have hprod := mul_le_mul hsT hsQ (Real.sqrt_nonneg _) (by positivity)
      have hA := arith_local Cg s.length (SKSharp.Low.depth s + 1) hlenN hN1
      show _ ≤ (2:ℝ) ^ ((300 + 6 * Cg) * (SKSharp.Low.depth s + 1) ^ 2) * X.r ^ 2
      refine le_trans hloc (le_trans hprod ?_)
      calc _ = X.r ^ 2 * (((2:ℝ) ^ Cg * ((2 * (2 * (s.length + 1)) : ℕ) : ℝ) ^ 7) ^
              (2 * (s.length + 1)) * ((2:ℝ) ^ (16 * (SKSharp.Low.depth s + 1) ^ 2)) ^ 2 *
              ((2:ℝ) ^ Cg * ((2 * 2 : ℕ) : ℝ) ^ 7) ^ 2) := by ring
        _ ≤ X.r ^ 2 * (2:ℝ) ^ ((300 + 6 * Cg) * (SKSharp.Low.depth s + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hA (sq_nonneg _)
        _ = (2:ℝ) ^ ((300 + 6 * Cg) * (SKSharp.Low.depth s + 1) ^ 2) * X.r ^ 2 := mul_comm _ _
    ·
      right
      have hfr : U.sharedLevel u v ∈ F := by
        rcases hF.subset _ hq1 with ⟨j, hj⟩ | h
        · exact absurd ⟨j, hj⟩ hqold
        · exact h
      have hne : X.oldLevel s e x i ≠ U.sharedLevel u v := fun h => hqold ⟨i, h⟩
      obtain ⟨v', hv'mem, hv'eq⟩ := SKSharp.Heat.Spine.weightedPair_far X.D (n := X.n - 1)
        hnpos hNeq X.ht X.hc hν hpair hF.ordered (X.oldWidth s i) (2 * (s.length + 1)) 2
        hac rfl hne
      cases v' with
      | none =>
        refine ⟨U.sharedLevel u v, hfr, U.sharedLevel u v, hfr, ?_⟩
        rw [hv'eq]
        refine le_trans (SKSharp.Heat.Spine.optionalMoment_le_farEnvelope X.D hD2 X.ht.1
          _ _ _ _ _ _ _ _ ?_) (hcovT i i _ _)
        intro w hw
        simp at hw
      | some s0 =>
        have hs0 : s0 ∈ U.forkNodes := hv'mem s0 (Option.mem_some_self s0)
        rcases hF.subset s0 hs0 with ⟨k, hk⟩ | hfr0
        · refine ⟨U.sharedLevel u v, hfr, U.sharedLevel u v, hfr, ?_⟩
          rw [hv'eq]
          refine le_trans (SKSharp.Heat.Spine.optionalMoment_le_farEnvelope X.D hD2 X.ht.1
            _ _ _ _ _ _ _ _ ?_) (hcovT i k _ _)
          intro w hw
          simp only [Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact Or.inr (Or.inl hk.symm)
        · refine ⟨U.sharedLevel u v, hfr, s0, hfr0, ?_⟩
          rw [hv'eq]
          refine le_trans (SKSharp.Heat.Spine.optionalMoment_le_farEnvelope X.D hD2 X.ht.1
            _ _ _ _ _ _ _ _ ?_) (hcovT i i _ _)
          intro w hw
          simp only [Option.mem_def, Option.some.injEq] at hw
          subst hw
          exact Or.inr (Or.inr (Or.inr rfl))

end SKSharp.Lower.Proofs
