module
public import SX.Lower.Statements.MeanOff

namespace SKSharp.Lower.Proofs

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
open SKSharp.Low SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.Placement SKSharp.Heat.MarkedNames

noncomputable section

variable {i j : ℕ}

private theorem base_fork_iff (B : MeanPanel i j) (q : ClockLevel) :
    q ∈ B.base.forkNodes ↔ q = B.p := by
  unfold MeanPanel.base
  rw [comb_forks]
  simp

private theorem atTime_apply (B : MeanPanel i j) (p : Level) (σ : Times) (q : ClockLevel) :
    B.atTime p σ q = if q = B.p then p else Function.update (Function.update σ 0 0) 1 1 q := by
  unfold MeanPanel.atTime rootPanelAt panelAt patchTimes
  by_cases hq : q = B.p
  · subst hq
    simp [(base_fork_iff B B.p).mpr rfl]
  · have hf : q ∉ B.base.forkNodes := fun h => hq ((base_fork_iff B q).mp h)
    simp [hf, hq]

private theorem atTime_pivot (B : MeanPanel i j) (p : Level) (σ : Times) :
    B.atTime p σ B.p = p := by
  rw [atTime_apply, ite_eq_left (rfl : B.p = B.p)]

private theorem atTime_zero (B : MeanPanel i j) (p : Level) (σ : Times) :
    B.atTime p σ 0 = 0 := by
  have h0 : (0 : ClockLevel) ≠ B.p := fun h => B.comb.root ((base_fork_iff B 0).mpr h)
  rw [atTime_apply, ite_eq_right h0, Function.update_of_ne B.comb.root_top, Function.update_self]

private theorem atTime_one (B : MeanPanel i j) (p : Level) (σ : Times) :
    B.atTime p σ 1 = 1 := by
  have h1 : (1 : ClockLevel) ≠ B.p := fun h => B.comb.top ((base_fork_iff B 1).mpr h)
  rw [atTime_apply, ite_eq_right h1, Function.update_self]

private theorem atTime_free (B : MeanPanel i j) (p : Level) (σ : Times) {q : ClockLevel}
    (h0 : q ≠ 0) (h1 : q ≠ 1) (hp : q ≠ B.p) : B.atTime p σ q = σ q := by
  rw [atTime_apply, ite_eq_right hp, Function.update_of_ne h1, Function.update_of_ne h0]

private theorem atTime_update (B : MeanPanel i j) (p p' : Level) (σ : Times) :
    B.atTime p σ = Function.update (B.atTime p' σ) B.p p := by
  funext q
  by_cases hq : q = B.p
  · subst hq
    rw [Function.update_self, atTime_pivot]
  · rw [Function.update_of_ne hq]
    simp [atTime_apply, hq]

private theorem free_facts (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base)
    {q : ClockLevel} (hq : q ∈ R.freeSlots) : q ≠ 0 ∧ q ≠ 1 ∧ q ≠ B.p := by
  have hU : Unused 0 B.base B.slots := B.comb.fresh
  have hd := freeSlots_disjoint hU hR hq
  have h1 : (1 : ClockLevel) ∉ R.freeSlots := B.comb.route_top hR
  refine ⟨fun h => hd (by rw [h]; exact Finset.mem_insert_self _ _),
    fun h => h1 (by rw [← h]; exact hq),
    fun h => hd (Finset.mem_insert_of_mem ((base_fork_iff B q).mpr h))⟩

private theorem valid_iff (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base)
    (σ : Times) {lo hi : Level} (hlo : 0 < lo) (hhi : 0 < hi) (hle : lo ≤ hi)
    (hnear : ¬ shiftNear R.freeSlots σ lo hi) : B.valid R lo σ ↔ B.valid R hi σ := by
  have hO : SameOrder (B.atTime lo σ) (B.atTime hi σ) (insert 0 B.base.forkNodes) := by
    intro p hp q hq
    have hp2 : p = 0 ∨ p = B.p := by
      rcases Finset.mem_insert.mp hp with h | h
      · exact Or.inl h
      · exact Or.inr ((base_fork_iff B p).mp h)
    have hq2 : q = 0 ∨ q = B.p := by
      rcases Finset.mem_insert.mp hq with h | h
      · exact Or.inl h
      · exact Or.inr ((base_fork_iff B q).mp h)
    rcases hp2 with rfl | rfl <;> rcases hq2 with rfl | rfl <;>
      simp [atTime_zero, atTime_pivot, hlo, hhi, not_lt.mpr hlo.le, not_lt.mpr hhi.le]
  have hOut : ∀ q ∈ R.freeSlots,
      Outside (insert 0 B.base.forkNodes) (B.atTime lo σ) (B.atTime hi σ) q := by
    intro q hq
    obtain ⟨h0, h1, hp⟩ := free_facts B hR hq
    have hlq := atTime_free B lo σ h0 h1 hp
    have hhq := atTime_free B hi σ h0 h1 hp
    refine ⟨hlq.trans hhq.symm, fun p hpI => ?_⟩
    have hp2 : p = 0 ∨ p = B.p := by
      rcases Finset.mem_insert.mp hpI with h | h
      · exact Or.inl h
      · exact Or.inr ((base_fork_iff B p).mp h)
    rcases hp2 with rfl | rfl
    · left
      rw [atTime_zero, atTime_zero]
    · right
      rw [atTime_pivot, atTime_pivot, hlq, hhq]
      by_cases hn : σ q ∈ Icc lo hi
      · exact absurd ⟨q, hq, hn⟩ hnear
      · rw [mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with h | h
        · exact Or.inl ⟨h, lt_of_lt_of_le h hle⟩
        · exact Or.inr ⟨lt_of_le_of_lt hle h, h⟩
  have hord := order_mask hR hO hOut
  rw [atTime_zero, atTime_zero] at hord
  exact hord

private theorem frozen_le (D : Trial) (ht : 0 < D.ρ) (V : CompactTree (Name (JointName 0)))
    (σ : Times) (m : ℕ) :
    frozenReplicaCharge D V σ 1 m ≤ replicaVariance D (σ (V.sharedLevel (markLeft m) (markRight m))) := by
  unfold frozenReplicaCharge
  split_ifs
  · exact replicaVariance_nonneg D _
  · unfold evenReplicaCharge
    rw [Nat.mul_one]
    exact le_of_eq (replica_centered_second D ht _)

private theorem moment_le {P : Parameters} (X : Sample P) (hij : i ≠ j) (B : MeanPanel i j)
    {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base)
    (hfresh : ∀ m ∈ ({i, j} : Finset ℕ), R.tree.sharedLevel (markLeft m) (markRight m) ∈ R.freeSlots)
    (σ : Times) (p : Level) (hv : B.valid R p σ) :
    |B.moment X R p σ| ≤ meanCharge X i j R σ := by
  have hn : 0 < X.n - 1 := by have := X.hn; omega
  have hN : X.D.N = X.n - 1 + 1 := by have := X.hn; have := X.hN; omega
  have hν : ∀ q, freeMeasure X.D {q} = 0 :=
    trialFree_atomless X.D (SKSharp.Heat.CompactRow.trialVarianceClock_properties X.D X.hc).2.1 X.mass
  have hT : (R.tree.retimeClocks (B.atTime p σ)).labels
      = (active (O := JointName 0) ({i, j} : Finset ℕ)).val :=
    (CompactTree.retime_labels _ _).trans (B.comb.route_labels hR)
  have hA : ({i, j} : Finset ℕ).Nonempty := ⟨i, by simp⟩
  have hb := productMoment_abs_le_replicaPowers (C := 1) X.D hn hN X.ht X.hc hν
    (fun _ => (1:ℝ)) zero_le_one (fun _ => by norm_num) _ hv.2 hT hA
  rw [Finset.card_pair hij, Finset.sum_pair hij, one_mul] at hb
  have hfr : ∀ m ∈ ({i, j} : Finset ℕ),
      productReplicaPower X.D 2 (R.tree.retimeClocks (B.atTime p σ)) m
        ≤ replicaVariance X.D (σ (R.tree.sharedLevel (markLeft m) (markRight m))) := by
    intro m hm
    obtain ⟨h0, h1, hp⟩ := free_facts B hR (hfresh m hm)
    have he := atTime_free B p σ h0 h1 hp
    refine le_trans (le_of_eq ?_) (frozen_le X.D X.ht.1 R.tree σ m)
    exact frozenReplicaCharge_eq X.D R.tree σ (B.atTime p σ) (atTime_one B p σ) 1 m he
  unfold MeanPanel.moment meanCharge meanLevel
  exact hb.trans (add_le_add (hfr i (by simp)) (hfr j (by simp)))

private theorem coef_bound {P : Parameters} (X : Sample P) (hij : i ≠ j) (B : MeanPanel i j)
    {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base) (γ : Times) :
    |panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R γ| ≤ (25:ℝ) ^ 4 * 512 := by
  have hc := panelCoefficient_cap X.D X.Q (none, false) (none, true) {i, j} hR γ
  dsimp only at hc
  have hsize : B.base.size = 3 := by
    unfold MeanPanel.base
    simp [comb_size]
  rw [hsize, B.arity] at hc
  have hs : ‖X.D.s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos X.D.floorRange.1]
    linarith [X.D.floorRange.2]
  have hm : (freeMeasure X.D).real univ ≤ 1 := SKSharp.Heat.Spine.freeReal_mass X.D (le_refl _)
  have hWb : (1 + (1 + ((3 + 2 * 4 : ℕ) : ℝ)) * (‖X.D.s‖ + (freeMeasure X.D).real univ)) ^ 4
      ≤ (25:ℝ) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hcb : cumulantBound ({i, j} : Finset ℕ) = 512 := by
    unfold cumulantBound
    rw [Finset.card_pair hij]
    norm_num
  rw [hcb] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right hWb (by norm_num))

private theorem smc_mono {b b' : ℝ} (hb' : 0 ≤ b') (hbb : b' ≤ b) {n m N M : ℕ}
    (hn : n ≤ N) (hm : m ≤ M) :
    SKSharp.Scalar.scalarMovingSlopeCap b' n m ≤ SKSharp.Scalar.scalarMovingSlopeCap b N M := by
  unfold SKSharp.Scalar.scalarMovingSlopeCap SKSharp.Scalar.scalarTreeSlopeCap
  have hsq : b' ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hb' hbb 2
  have hee : Real.exp (b' ^ 2) ≤ Real.exp (b ^ 2) := Real.exp_le_exp.mpr hsq
  have he'pos : 0 ≤ Real.exp (b' ^ 2) := (Real.exp_pos _).le
  have he1 : 1 ≤ Real.exp (b' ^ 2) := Real.one_le_exp (sq_nonneg _)
  have hT1 : (m:ℝ) * Real.exp (b' ^ 2) ^ m * Real.exp (b' ^ 2)
      ≤ (M:ℝ) * Real.exp (b ^ 2) ^ M * Real.exp (b ^ 2) := by
    have hp1 : Real.exp (b' ^ 2) ^ m ≤ Real.exp (b ^ 2) ^ M :=
      (pow_le_pow_left₀ he'pos hee m).trans (pow_le_pow_right₀ (by linarith [Real.exp_pos (b ^ 2)]) hm)
    have hmM : (m:ℝ) ≤ M := by exact_mod_cast hm
    have hnn : (0:ℝ) ≤ m := Nat.cast_nonneg m
    exact mul_le_mul (mul_le_mul hmM hp1 (by positivity) (by positivity)) hee he'pos
      (by positivity)
  have hT0 : 0 ≤ (m:ℝ) * Real.exp (b' ^ 2) ^ m * Real.exp (b' ^ 2) := by positivity
  have hsz : (n:ℝ) ^ 2 ≤ (N:ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast hn) 2
  have hTsq : ((m:ℝ) * Real.exp (b' ^ 2) ^ m * Real.exp (b' ^ 2)) ^ 2
      ≤ ((M:ℝ) * Real.exp (b ^ 2) ^ M * Real.exp (b ^ 2)) ^ 2 := pow_le_pow_left₀ hT0 hT1 2
  have hfac : b' ^ 2 / 2 ≤ b ^ 2 / 2 := by linarith
  exact mul_le_mul hfac (mul_le_mul hsz hTsq (by positivity) (by positivity))
    (by positivity) (by positivity)

private noncomputable def K1 (β : ℝ) : ℝ :=
  512 * (4 * (12 * (25:ℝ) ^ 4))
    + (25:ℝ) ^ 4 * (SKSharp.Cavity.cumulantMoveCap 2 * SKSharp.Scalar.scalarMovingSlopeCap β 11 11)

private theorem K1_nonneg (β : ℝ) : 0 ≤ K1 β := by
  unfold K1
  have h1 := mul_nonneg (SKSharp.Cavity.cumulantMoveCap_nonneg 2)
    (SKSharp.Scalar.scalarMovingSlopeCap_nonneg β 11 11)
  exact add_nonneg (by positivity) (mul_nonneg (by positivity) h1)

private theorem coef_arith (β W smc ΔL E : ℝ) (hW' : W ≤ (25:ℝ) ^ 4)
    (hsm : 0 ≤ smc) (hsmc : smc ≤ SKSharp.Scalar.scalarMovingSlopeCap β 11 11)
    (hΔ : 0 ≤ ΔL) (hΔE : ΔL ≤ E) :
    512 * (((4:ℕ):ℝ) * ((1 + ((3 + 2 * 4 : ℕ) : ℝ)) * E) * W)
      + W * (SKSharp.Cavity.cumulantMoveCap 2 * (smc * ΔL)) ≤ K1 β * E := by
  have hK : (1 + ((3 + 2 * 4 : ℕ) : ℝ)) = 12 := by norm_num
  have hL4 : ((4:ℕ):ℝ) = 4 := by norm_num
  rw [hK, hL4]
  unfold K1
  have hcm := SKSharp.Cavity.cumulantMoveCap_nonneg 2
  have hE0 : 0 ≤ E := le_trans hΔ hΔE
  have hE12 : 0 ≤ 4 * (12 * E) := by linarith
  have hsA : smc * ΔL ≤ SKSharp.Scalar.scalarMovingSlopeCap β 11 11 * E :=
    mul_le_mul hsmc hΔE hΔ (le_trans hsm hsmc)
  have h1 : 512 * (4 * (12 * E) * W) ≤ 512 * (4 * (12 * E) * (25:ℝ) ^ 4) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW' hE12) (by norm_num)
  have h2 : W * (SKSharp.Cavity.cumulantMoveCap 2 * (smc * ΔL))
      ≤ (25:ℝ) ^ 4 * (SKSharp.Cavity.cumulantMoveCap 2
          * (SKSharp.Scalar.scalarMovingSlopeCap β 11 11 * E)) :=
    mul_le_mul hW' (mul_le_mul_of_nonneg_left hsA hcm)
      (mul_nonneg hcm (mul_nonneg hsm hΔ)) (by positivity)
  calc _ ≤ 512 * (4 * (12 * E) * (25:ℝ) ^ 4)
        + (25:ℝ) ^ 4 * (SKSharp.Cavity.cumulantMoveCap 2
          * (SKSharp.Scalar.scalarMovingSlopeCap β 11 11 * E)) := add_le_add h1 h2
    _ = _ := by ring

private noncomputable def boundC (β : ℝ) (w : ℕ) : ℕ := ⌈(25:ℝ) ^ 4 * 512 + K1 β * 2 ^ w⌉₊

private theorem boundC_spec (β : ℝ) (w : ℕ) :
    (25:ℝ) ^ 4 * 512 + K1 β * 2 ^ w ≤ (2:ℝ) ^ boundC β w := by
  have hK := K1_nonneg β
  have h1 : (25:ℝ) ^ 4 * 512 + K1 β * 2 ^ w ≤ ((boundC β w : ℕ) : ℝ) := Nat.le_ceil _
  have h3 : boundC β w < 2 ^ boundC β w := Nat.lt_two_pow_self
  have h2 : ((boundC β w : ℕ) : ℝ) < (2:ℝ) ^ boundC β w := by exact_mod_cast h3
  linarith

private theorem coef_change {P : Parameters} (X : Sample P) (w : ℕ) (hij : i ≠ j)
    (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base)
    {lo hi : Level} (σ : Times)
    (hvl : B.valid R lo σ) (hvh : B.valid R hi σ)
    (hLf : |X.meanWeights.left hi - X.meanWeights.left lo| ≤ 2 ^ w * X.L)
    (hRt : |X.meanWeights.right hi - X.meanWeights.right lo| ≤ 2 ^ w * X.L)
    (hLv : |(X.Q.levelClock hi : ℝ) - X.Q.levelClock lo| ≤ 2 ^ w * X.L)
    (hL0 : 0 ≤ X.L) :
    |panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime hi σ)
      - panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime lo σ)|
      ≤ K1 P.β * (2 ^ w * X.L) := by
  have hab : ((none, false) : JointName 0) ≠ (none, true) := by simp
  have : IsFiniteMeasure (freeMeasure X.D) := by unfold freeMeasure; infer_instance
  have hw := CompactWeights.ofFree_bounded X.D.s (freeMeasure X.D)
  have hε : 0 ≤ 2 ^ w * X.L := mul_nonneg (by positivity) hL0
  have hOrd : (R.tree.retimeClocks (B.atTime lo σ)).orderedForks := hvl.2
  have hOrd' : (R.tree.retimeClocks (Function.update (B.atTime lo σ) B.p hi)).orderedForks := by
    rw [← atTime_update]
    exact hvh.2
  have hLeft : ∀ q, |(CompactWeights.ofFree X.D.s (freeMeasure X.D)).left
      (Function.update (B.atTime lo σ) B.p hi q)
      - (CompactWeights.ofFree X.D.s (freeMeasure X.D)).left (B.atTime lo σ q)| ≤ 2 ^ w * X.L := by
    intro q
    by_cases hq : q = B.p
    · subst hq
      rw [Function.update_self, atTime_pivot]
      exact hLf
    · rw [Function.update_of_ne hq, sub_self, abs_zero]
      exact hε
  have hRight : ∀ q, |(CompactWeights.ofFree X.D.s (freeMeasure X.D)).right
      (Function.update (B.atTime lo σ) B.p hi q)
      - (CompactWeights.ofFree X.D.s (freeMeasure X.D)).right (B.atTime lo σ q)| ≤ 2 ^ w * X.L := by
    intro q
    by_cases hq : q = B.p
    · subst hq
      rw [Function.update_self, atTime_pivot]
      exact hRt
    · rw [Function.update_of_ne hq, sub_self, abs_zero]
      exact hε
  have hP : R.tree.windowForks {B.p} = B.p ::ₘ 0 := by
    have hU : Unused 0 B.base B.slots := B.comb.fresh
    have hbase : (B.base.windowForks univ).Nodup := by
      unfold MeanPanel.base
      rw [comb_clocks]
      simp
    have hnd := route_unique_clocks hU hR hbase
    have hmem : B.p ∈ R.tree.forkNodes :=
      (route_has_slot hR B.p).mpr (Or.inr ((base_fork_iff B B.p).mpr rfl))
    exact unique_slot hnd hmem
  have hNames := B.comb.route_labels hR
  have key := panel_coeff_change X.Q X.D.profile.val
    (CompactWeights.ofFree X.D.s (freeMeasure X.D)) hw hε (none, false) (none, true) hab
    {i, j} hR B.p hP hNames (B.atTime lo σ) hi hOrd hOrd' hLeft hRight
  dsimp only at key
  rw [← atTime_update, atTime_pivot] at key
  have hcb : cumulantBound ({i, j} : Finset ℕ) = 512 := by
    unfold cumulantBound
    rw [Finset.card_pair hij]
    norm_num
  have hsize : B.base.size = 3 := by
    unfold MeanPanel.base
    simp [comb_size]
  rw [hsize, B.arity, Finset.card_pair hij, hcb] at key
  refine le_trans key ?_

  have hs : ‖X.D.s‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos X.D.floorRange.1]
    linarith [X.D.floorRange.2]
  have hm : (freeMeasure X.D).real univ ≤ 1 := SKSharp.Heat.Spine.freeReal_mass X.D (le_refl _)
  have hc2 : ‖X.D.s‖ + (freeMeasure X.D).real univ ≤ 2 := by linarith
  have hc0 : 0 ≤ ‖X.D.s‖ + (freeMeasure X.D).real univ := by positivity
  have hW : (1 + (1 + ((3 + 2 * 4 : ℕ) : ℝ)) * (‖X.D.s‖ + (freeMeasure X.D).real univ)) ^ 4
      ≤ (25:ℝ) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have hrate : X.Q.scalarRate ≤ P.β ^ 2 := by
    have h := scalarRate_le X.Q
    have hb : X.Q.beta = P.β := X.hβ
    rw [hb] at h
    exact h
  have hsqrt : Real.sqrt X.Q.scalarRate ≤ P.β :=
    (Real.sqrt_le_sqrt hrate).trans_eq (Real.sqrt_sq (by linarith [P.hβ]))
  have hsz := (route_size hR).1
  rw [hsize, B.arity] at hsz
  have hsmc : SKSharp.Scalar.scalarMovingSlopeCap (Real.sqrt X.Q.scalarRate) R.tree.size R.tree.size
      ≤ SKSharp.Scalar.scalarMovingSlopeCap P.β 11 11 :=
    smc_mono (Real.sqrt_nonneg _) hsqrt (by omega) (by omega)
  have hsm : 0 ≤ SKSharp.Scalar.scalarMovingSlopeCap (Real.sqrt X.Q.scalarRate) R.tree.size R.tree.size :=
    SKSharp.Scalar.scalarMovingSlopeCap_nonneg _ _ _
  exact coef_arith P.β _ _ _ _ hW hsm hsmc (abs_nonneg _) hLv

private theorem control_at {P : Parameters} (X : Sample P) (w C : ℕ)
    (hC : (25:ℝ) ^ 4 * 512 + K1 P.β * 2 ^ w ≤ (2:ℝ) ^ C)
    (hij : i ≠ j) (B : MeanPanel i j) {R : MeanRoute} (hR : R ∈ routes 0 B.slots B.base)
    (hfresh : ∀ m ∈ ({i, j} : Finset ℕ), R.tree.sharedLevel (markLeft m) (markRight m) ∈ R.freeSlots)
    (z : ℝ × ℝ)
    (hz : (meanLo z ∈ Ioo (0:Level) 1 ∧ meanHi z ∈ Ioo (0:Level) 1) ∧
      |X.meanWeights.left (meanHi z) - X.meanWeights.left (meanLo z)| ≤ 2 ^ w * X.L ∧
      |X.meanWeights.right (meanHi z) - X.meanWeights.right (meanLo z)| ≤ 2 ^ w * X.L ∧
      |(X.Q.levelClock (meanHi z) : ℝ) - X.Q.levelClock (meanLo z)| ≤ 2 ^ w * X.L)
    (hsort : meanLo z ≤ meanHi z) (hL0 : 0 ≤ X.L) (σ : Times) :
    |B.change X R z σ| ≤ 2 ^ C * ((if shiftNear R.freeSlots σ (meanLo z) (meanHi z)
      then meanCharge X i j R σ else 0) + X.L * meanCharge X i j R σ + |B.motion X R z σ|) := by
  obtain ⟨⟨hlo1, hhi1⟩, hLf, hRt, hLv⟩ := hz
  have hlo : 0 < meanLo z := hlo1.1
  have hhi : 0 < meanHi z := hhi1.1
  have hmc0 : 0 ≤ meanCharge X i j R σ := by
    unfold meanCharge meanLevel
    exact add_nonneg (replicaVariance_nonneg _ _) (replicaVariance_nonneg _ _)
  have hite0 : 0 ≤ (if shiftNear R.freeSlots σ (meanLo z) (meanHi z)
      then meanCharge X i j R σ else 0) := by
    split_ifs
    · exact hmc0
    · exact le_rfl
  have hLmc : 0 ≤ X.L * meanCharge X i j R σ := mul_nonneg hL0 hmc0
  have hC0 : (0:ℝ) ≤ 2 ^ C := by positivity
  have hK1 := K1_nonneg P.β
  have hKc : (25:ℝ) ^ 4 * 512 ≤ 2 ^ C := by
    have : 0 ≤ K1 P.β * 2 ^ w := mul_nonneg hK1 (by positivity)
    linarith
  have hKK : K1 P.β * 2 ^ w ≤ 2 ^ C := by
    have : 0 ≤ (25:ℝ) ^ 4 * 512 := by positivity
    linarith
  have hmot0 : 0 ≤ |B.motion X R z σ| := abs_nonneg _
  have hRHS0 : 0 ≤ 2 ^ C * ((if shiftNear R.freeSlots σ (meanLo z) (meanHi z)
      then meanCharge X i j R σ else 0) + X.L * meanCharge X i j R σ + |B.motion X R z σ|) := by
    apply mul_nonneg hC0
    linarith
  unfold MeanPanel.change MeanPanel.term
  by_cases hvl : B.valid R (meanLo z) σ <;> by_cases hvh : B.valid R (meanHi z) σ
  ·
    have hmot : B.motion X R z σ = B.moment X R (meanHi z) σ - B.moment X R (meanLo z) σ := by
      unfold MeanPanel.motion
      rw [ite_eq_left (show B.valid R (meanLo z) σ ∧ B.valid R (meanHi z) σ from ⟨hvl, hvh⟩)]
    rw [ite_eq_left hvh, ite_eq_left hvl]
    have hΔ := coef_change X w hij B hR σ hvl hvh hLf hRt hLv hL0
    have hcl := coef_bound X hij B hR (B.atTime (meanLo z) σ)
    have hmh := moment_le X hij B hR hfresh σ (meanHi z) hvh
    have hdiff : panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanHi z) σ)
        * B.moment X R (meanHi z) σ
        - panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ)
          * B.moment X R (meanLo z) σ
        = (panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanHi z) σ)
          - panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ))
            * B.moment X R (meanHi z) σ
          + panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ)
            * (B.moment X R (meanHi z) σ - B.moment X R (meanLo z) σ) := by ring
    rw [hdiff]
    have hT1 : |(panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanHi z) σ)
        - panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ))
          * B.moment X R (meanHi z) σ|
        ≤ (K1 P.β * (2 ^ w * X.L)) * meanCharge X i j R σ := by
      rw [abs_mul]
      exact mul_le_mul hΔ hmh (abs_nonneg _) (mul_nonneg (hK1) (mul_nonneg (by positivity) hL0))
    have hT2 : |panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ)
          * (B.moment X R (meanHi z) σ - B.moment X R (meanLo z) σ)|
        ≤ (25:ℝ) ^ 4 * 512 * |B.motion X R z σ| := by
      rw [abs_mul, ← hmot]
      exact mul_le_mul hcl le_rfl (abs_nonneg _) (by positivity)
    have hA : (K1 P.β * (2 ^ w * X.L)) * meanCharge X i j R σ ≤ 2 ^ C * (X.L * meanCharge X i j R σ) := by
      have e : (K1 P.β * (2 ^ w * X.L)) * meanCharge X i j R σ
          = (K1 P.β * 2 ^ w) * (X.L * meanCharge X i j R σ) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hKK hLmc
    have hB : (25:ℝ) ^ 4 * 512 * |B.motion X R z σ| ≤ 2 ^ C * |B.motion X R z σ| :=
      mul_le_mul_of_nonneg_right hKc hmot0
    have hT : 2 ^ C * ((if shiftNear R.freeSlots σ (meanLo z) (meanHi z)
        then meanCharge X i j R σ else 0) + X.L * meanCharge X i j R σ + |B.motion X R z σ|)
        = 2 ^ C * (if shiftNear R.freeSlots σ (meanLo z) (meanHi z)
          then meanCharge X i j R σ else 0) + 2 ^ C * (X.L * meanCharge X i j R σ)
          + 2 ^ C * |B.motion X R z σ| := by ring
    have hite : 0 ≤ 2 ^ C * (if shiftNear R.freeSlots σ (meanLo z) (meanHi z)
        then meanCharge X i j R σ else 0) := mul_nonneg hC0 hite0
    rw [hT]
    calc _ ≤ |(panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanHi z) σ)
          - panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ))
            * B.moment X R (meanHi z) σ|
          + |panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ)
            * (B.moment X R (meanHi z) σ - B.moment X R (meanLo z) σ)| := abs_add_le _ _
      _ ≤ _ := by linarith
  ·
    have hnear : shiftNear R.freeSlots σ (meanLo z) (meanHi z) := by
      by_contra hn
      exact hvh ((valid_iff B hR σ hlo hhi hsort hn).mp hvl)
    have hmot : B.motion X R z σ = 0 := by
      unfold MeanPanel.motion
      rw [ite_eq_right (show ¬(B.valid R (meanLo z) σ ∧ B.valid R (meanHi z) σ) from fun h => hvh h.2)]
    rw [ite_eq_left hvl, ite_eq_right hvh, hmot, ite_eq_left hnear]
    have hcl := coef_bound X hij B hR (B.atTime (meanLo z) σ)
    have hml := moment_le X hij B hR hfresh σ (meanLo z) hvl
    have hbound : |panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ)
        * B.moment X R (meanLo z) σ| ≤ (25:ℝ) ^ 4 * 512 * meanCharge X i j R σ := by
      rw [abs_mul]
      exact mul_le_mul hcl hml (abs_nonneg _) (by positivity)
    have hmul : (25:ℝ) ^ 4 * 512 * meanCharge X i j R σ ≤ 2 ^ C * meanCharge X i j R σ :=
      mul_le_mul_of_nonneg_right hKc hmc0
    have hLm : 0 ≤ 2 ^ C * (X.L * meanCharge X i j R σ) := mul_nonneg hC0 hLmc
    have hrw : (0:ℝ) - panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ)
        * B.moment X R (meanLo z) σ
        = -(panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanLo z) σ)
        * B.moment X R (meanLo z) σ) := by ring
    rw [hrw, abs_neg]
    rw [abs_zero, add_zero, mul_add]
    linarith
  ·
    have hnear : shiftNear R.freeSlots σ (meanLo z) (meanHi z) := by
      by_contra hn
      exact hvl ((valid_iff B hR σ hlo hhi hsort hn).mpr hvh)
    have hmot : B.motion X R z σ = 0 := by
      unfold MeanPanel.motion
      rw [ite_eq_right (show ¬(B.valid R (meanLo z) σ ∧ B.valid R (meanHi z) σ) from fun h => hvl h.1)]
    rw [ite_eq_right hvl, ite_eq_left hvh, hmot, ite_eq_left hnear]
    have hcl := coef_bound X hij B hR (B.atTime (meanHi z) σ)
    have hmh := moment_le X hij B hR hfresh σ (meanHi z) hvh
    have hbound : |panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanHi z) σ)
        * B.moment X R (meanHi z) σ| ≤ (25:ℝ) ^ 4 * 512 * meanCharge X i j R σ := by
      rw [abs_mul]
      exact mul_le_mul hcl hmh (abs_nonneg _) (by positivity)
    have hmul : (25:ℝ) ^ 4 * 512 * meanCharge X i j R σ ≤ 2 ^ C * meanCharge X i j R σ :=
      mul_le_mul_of_nonneg_right hKc hmc0
    have hLm : 0 ≤ 2 ^ C * (X.L * meanCharge X i j R σ) := mul_nonneg hC0 hLmc
    have hrw : (panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanHi z) σ)
        * B.moment X R (meanHi z) σ) - 0
        = panelCoefficient X.D X.Q (none, false) (none, true) {i, j} R (B.atTime (meanHi z) σ)
        * B.moment X R (meanHi z) σ := by ring
    rw [hrw]
    rw [abs_zero, add_zero, mul_add]
    linarith
  ·
    rw [ite_eq_right hvl, ite_eq_right hvh, sub_self, abs_zero]
    exact hRHS0

public theorem MeanCoefficient : SKSharp.Low.MeanCoefficientStatement := by
  intro _ P w
  refine ⟨boundC P.β w, fun X win i j hij B hs R hR => ?_⟩
  have hR' : R ∈ routes 0 B.slots B.base := (List.mem_filter.mp hR).1
  have hL0 : 0 ≤ X.L := by
    have hr : 0 < X.r := radius_pos (by have := X.hn; omega)
    have hb : 0 ≤ X.b ^ 4 := by positivity
    unfold Sample.L
    exact mul_nonneg hr.le hb
  unfold MeanControl
  filter_upwards [win.variation] with z hz
  intro σ
  exact control_at X w (boundC P.β w) (boundC_spec P.β w) hij B hR'
    (fun m hm => hs.fresh R hR m hm) z hz (win.sorted z) hL0 σ

end

end SKSharp.Lower.Proofs
