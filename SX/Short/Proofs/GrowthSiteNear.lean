module
public import SX.Short.Statements.GrowthCut

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology
open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity
open Heat.Placement

private lemma cast_cancel_aux {N n : ℕ} (h : N = n) (u : Configuration N) :
    castConfiguration h.symm (castConfiguration h u) = u := by
  subst h
  rfl

private lemma strict_le_weak {j : ℕ} (D : Trial) (y : JointTimes j)
    (hy : y ∈ jointDomain D j (· < ·)) : y ∈ jointDomain D j (· ≤ ·) := by
  simp only [jointDomain, Set.mem_ofPred_eq] at hy ⊢
  exact ⟨hy.1.imp (fun h => h.le), hy.2⟩

private lemma joint_strict_ordered {j : ℕ} (D : Trial) (y : JointTimes j)
    (hy : y ∈ jointDomain D j (· < ·)) : (jointTree y).orderedForks := by
  simp only [jointDomain, Set.mem_ofPred_eq] at hy
  obtain ⟨hp, hmem⟩ := hy
  have hmap : (jointPast y.1).map Prod.fst = List.ofFn y.1 := by
    rw [jointPast, List.map_ofFn]
    rfl
  have hpos : ∀ t ∈ List.ofFn y.1 ++ [y.2], (0:ℝ) < t := fun t ht => (hmem t ht).1.1
  have hpair : List.Pairwise (· < ·) (0 :: ((jointPast y.1).map Prod.fst ++ [y.2])) := by
    rw [hmap, List.pairwise_cons]
    exact ⟨hpos, hp⟩
  unfold jointTree
  exact ((comb_order _ _ _ 0 y.2).2 hpair).2

private lemma site_identity {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) {y : JointTimes w.h}
    (hy : y ∈ jointDomain R.D w.h (· < ·)) :
    siteError w.Q R.D.profile.val (w.cut z) (w.castFull z) (jointTree y) =
      jointExpect R.D w.ht.1 (jointTree y)
        (fun t => |w.cut z (w.rest t) - w.full z t| + w.Q.alpha / (R.D.N : ℝ) * |w.full z t|) := by
  have hR : ((R.D.N : ℕ) : ℝ) = (w.n : ℝ) + 1 := by
    rw [w.hN]
    push_cast
    ring
  have hcast : ∀ t : JointName w.h → Configuration R.D.N,
      errorTest w.Q (w.cut z) (w.castFull z) (castConfiguration w.hN ∘ t) =
        |w.cut z (w.rest t) - w.full z t| + w.Q.alpha / (R.D.N : ℝ) * |w.full z t| := by
    intro t
    have hc : castConfiguration w.hN.symm ∘ (castConfiguration w.hN ∘ t) = t := by
      funext i
      exact cast_cancel_aux w.hN (t i)
    have hG : w.castFull z (castConfiguration w.hN ∘ t) = w.full z t := by
      show w.full z (castConfiguration w.hN.symm ∘ (castConfiguration w.hN ∘ t)) = w.full z t
      rw [hc]
    unfold errorTest
    rw [hG, hR]
    rfl
  have hG : Casts R.D w.hN (errorTest w.Q (w.cut z) (w.castFull z))
      (fun t => |w.cut z (w.rest t) - w.full z t| + w.Q.alpha / (R.D.N : ℝ) * |w.full z t|) :=
    fun t => hcast t
  unfold siteError
  exact original_named R.D w.hn w.ht w.hc w.hN _ _ hG (jointTree y) (joint_strict_ordered R.D y hy)

private lemma joint_near {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N}
    (w : GrowthInput R) (z : p.T) (g : JointTest w.h R.D.N)
    (hdom : w.times z ∈ jointDomain R.D w.h (· ≤ ·))
    (hcont : ContinuousOn
      (fun q : JointTimes w.h × JointTest w.h R.D.N => jointExpect R.D w.ht.1 (jointTree q.1) q.2)
      (jointDomain R.D w.h (· ≤ ·) ×ˢ univ))
    (hr : 0 < R.r) :
    ∀ᶠ y in 𝓝[w.strict] (w.times z),
      jointExpect R.D w.ht.1 (jointTree y) g <
        jointExpect R.D w.ht.1 (jointTree (w.times z)) g + R.r ^ 4 := by
  have hc1 : ContinuousWithinAt
      (fun q : JointTimes w.h × JointTest w.h R.D.N => jointExpect R.D w.ht.1 (jointTree q.1) q.2)
      (jointDomain R.D w.h (· ≤ ·) ×ˢ univ) (w.times z, g) :=
    hcont.continuousWithinAt (show (w.times z, g) ∈ jointDomain R.D w.h (· ≤ ·) ×ˢ univ from
      mem_prod.2 ⟨hdom, Set.mem_univ _⟩)
  have hc2 : ContinuousWithinAt (fun y : JointTimes w.h => (y, g))
      (jointDomain R.D w.h (· ≤ ·)) (w.times z) :=
    continuousWithinAt_id.prodMk continuousWithinAt_const
  have hc3 : MapsTo (fun y : JointTimes w.h => (y, g))
      (jointDomain R.D w.h (· ≤ ·)) (jointDomain R.D w.h (· ≤ ·) ×ˢ univ) :=
    fun y hy => mem_prod.2 ⟨hy, Set.mem_univ _⟩
  have h1 : ContinuousWithinAt (fun y => jointExpect R.D w.ht.1 (jointTree y) g)
      (jointDomain R.D w.h (· ≤ ·)) (w.times z) :=
    ContinuousWithinAt.comp (f := fun y : JointTimes w.h => (y, g)) (x := w.times z) hc1 hc2 hc3
  have h2 : ContinuousWithinAt (fun y => jointExpect R.D w.ht.1 (jointTree y) g)
      (w.strict) (w.times z) :=
    h1.mono (fun y hy => strict_le_weak R.D y hy)
  exact Filter.Tendsto.eventually_lt_const (lt_add_of_pos_right _ (pow_pos hr 4)) h2

private lemma exp_bound (C j k a : ℕ) (ha : 1 ≤ a) (hk : 9 * C + j + 1 ≤ k) :
    (2:ℝ) ^ (9 * C * a) * ((2:ℝ) ^ (j * a) + 1) ≤ (2:ℝ) ^ (k * a) := by
  have hY : (2:ℝ) ≤ (2:ℝ) ^ a := by
    calc (2:ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hX : (1:ℝ) ≤ (2:ℝ) ^ (j * a) := one_le_pow₀ (by norm_num)
  have h1 : (2:ℝ) ^ (j * a) * 2 ≤ (2:ℝ) ^ (j * a) * (2:ℝ) ^ a :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : (2:ℝ) ^ (9 * C * a) * ((2:ℝ) ^ (j * a) + 1) ≤
      (2:ℝ) ^ (9 * C * a) * ((2:ℝ) ^ (j * a) * (2:ℝ) ^ a) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h3 : (2:ℝ) ^ (9 * C * a) * ((2:ℝ) ^ (j * a) * (2:ℝ) ^ a) =
      (2:ℝ) ^ ((9 * C + j + 1) * a) := by
    rw [← pow_add, ← pow_add]
    congr 1
    ring
  have h4 : (2:ℝ) ^ ((9 * C + j + 1) * a) ≤ (2:ℝ) ^ (k * a) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right a hk)
  linarith

public theorem GrowthSiteNear : SKSharp.GrowthSiteNearStatement := by
  intro hOrd hJoint p j
  obtain ⟨C, hC⟩ := hJoint p.β p.hβ 4 (by norm_num)
  refine Filter.eventually_atTop.2 ⟨9 * C + j + 1, fun k hk => ?_⟩
  refine Filter.Eventually.of_forall (fun N R hF => ?_)
  have hA : growthData R j ∧ growthSiteMass R j := hF
  have hB : ((growthScales R j ∧ growthRanks R j) ∧ (growthOrders R j ∧ growthMoments R j))
      ∧ growthBlocks R j := hA.1
  have hS : growthScales R j := hB.1.1.1
  obtain ⟨-, -, hβR, -, -, hr, -, -, -, -, -, -, -, -, -, hV, -⟩ := hS
  have hM : ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ,
      w.ev z (fun t => |w.cut z (w.rest t) - w.full z t| + w.Q.alpha / (R.D.N : ℝ) * |w.full z t|)
        ≤ R.price j * R.r ^ 4 := hA.2
  intro w
  filter_upwards [hM w, w.domain] with z hm hdom
  obtain ⟨-, hcont, -⟩ := hOrd R.D w.n w.hn w.hN w.ht w.hc hV w.h 3 ({0, 1, 2, 3} : Finset ℕ)
    (by norm_num) (by decide)
  filter_upwards [joint_near w z
    (fun t => |w.cut z (w.rest t) - w.full z t| + w.Q.alpha / (R.D.N : ℝ) * |w.full z t|)
    hdom hcont hr, eventually_mem_nhdsWithin] with y hy1 hy2
  have hE := site_identity w z hy2
  have hEnn := siteError_nonneg w.Q R.D.profile.val (w.cut z) (w.castFull z) (jointTree y)
  have hb := (hC R.D w.n w.hn w.hN hβR w.ht w.hc w.h y).2.2.2 _ hEnn
  have hm' : jointExpect R.D w.ht.1 (jointTree (w.times z))
      (fun t => |w.cut z (w.rest t) - w.full z t| + w.Q.alpha / (R.D.N : ℝ) * |w.full z t|)
        ≤ R.price j * R.r ^ 4 := hm
  have hE2 : siteError w.Q R.D.profile.val (w.cut z) (w.castFull z) (jointTree y) ≤
      R.price j * R.r ^ 4 + R.r ^ 4 := by
    rw [hE]
    linarith
  have hpj : R.price j = (2:ℝ) ^ (j * (R.m + 1) ^ 2) := rfl
  have hpk : R.price k = (2:ℝ) ^ (k * (R.m + 1) ^ 2) := rfl
  have hs : w.seed ≤ 2 := by
    rcases w.kind with h | ⟨h, _⟩ <;> omega
  have hle : R.m + w.seed + 1 ≤ 3 * (R.m + 1) := by omega
  have hexp : C * (w.h + 1) ^ 2 ≤ 9 * C * (R.m + 1) ^ 2 := by
    calc C * (w.h + 1) ^ 2 ≤ C * (3 * (R.m + 1)) ^ 2 :=
          Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle 2)
      _ = 9 * C * (R.m + 1) ^ 2 := by ring
  have ha : 1 ≤ (R.m + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hB2 : (2:ℝ) ^ (C * (w.h + 1) ^ 2) ≤ (2:ℝ) ^ (9 * C * (R.m + 1) ^ 2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hX := exp_bound C j k ((R.m + 1) ^ 2) ha hk
  have hBig : (2:ℝ) ^ (C * (w.h + 1) ^ 2) * (R.price j + 1) ≤ R.price k := by
    calc (2:ℝ) ^ (C * (w.h + 1) ^ 2) * (R.price j + 1)
        ≤ (2:ℝ) ^ (9 * C * (R.m + 1) ^ 2) * (R.price j + 1) :=
          mul_le_mul_of_nonneg_right hB2 (by rw [hpj]; positivity)
      _ = (2:ℝ) ^ (9 * C * (R.m + 1) ^ 2) * ((2:ℝ) ^ (j * (R.m + 1) ^ 2) + 1) := by
          rw [hpj]
      _ ≤ (2:ℝ) ^ (k * (R.m + 1) ^ 2) := hX
      _ = R.price k := hpk.symm
  unfold GrowthInput.payment
  refine hb.trans ?_
  have hBnn : (0:ℝ) ≤ (2:ℝ) ^ (C * (w.h + 1) ^ 2) := by positivity
  calc (2:ℝ) ^ (C * (w.h + 1) ^ 2) *
        siteError w.Q R.D.profile.val (w.cut z) (w.castFull z) (jointTree y)
      ≤ (2:ℝ) ^ (C * (w.h + 1) ^ 2) * (R.price j * R.r ^ 4 + R.r ^ 4) :=
        mul_le_mul_of_nonneg_left hE2 hBnn
    _ = ((2:ℝ) ^ (C * (w.h + 1) ^ 2) * (R.price j + 1)) * R.r ^ 4 := by ring
    _ ≤ R.price k * R.r ^ 4 := mul_le_mul_of_nonneg_right hBig (by positivity)

end SKSharp.Short.Proofs
