module
public import SX.Short.Statements.GrowthCut
public import PlacementComb
public import HeatWeightLimit

namespace SKSharp.Short.Proofs

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open UpperFlank BudgetScale Heat Heat.Placement Heat.CompactRow Heat.Sites Heat.MarkedNames Cavity
open scoped Classical ENNReal Topology

private theorem comb_tree_occupied {X : Type} (x y : X) (p : Level)
    (b : Observations X) : (combTree x y p b).occupied := by
  induction b with
  | nil =>
      simp [comb_empty, SKSharp.Scalar.scalarPairTree, CompactTree.occupied,
        CompactForest.occupied, CompactForest.length, CompactTree.twig]
  | cons z b ih =>
      obtain ⟨q, c, d⟩ := z
      rw [comb_cons]
      simp [CompactTree.occupied, CompactForest.occupied, CompactForest.length,
        CompactTree.twig, ih]

private abbrev FifthName (h : ℕ) := Name (JointName h)

private def fifthPastLabels {h : ℕ} (y : JointTimes h) : List (FifthName h) :=
  (jointPast y.1).flatMap fun z => [z.2.1, z.2.2]

private theorem fifth_mem_pastLabels {h : ℕ} (y : JointTimes h) (a : FifthName h) :
    a ∈ fifthPastLabels y ↔
      ∃ i : Fin h, a = Sum.inl (some i, false) ∨ a = Sum.inl (some i, true) := by
  unfold fifthPastLabels jointPast
  simp [List.mem_flatMap, List.mem_ofFn]

private theorem fifth_nodup_pastLabels {h : ℕ} (y : JointTimes h) :
    (fifthPastLabels y).Nodup := by
  unfold fifthPastLabels jointPast
  refine List.nodup_flatMap.mpr ⟨fun z hz => ?_, ?_⟩
  · rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    simp
  · rw [List.pairwise_ofFn]
    intro i k hik a ha hb
    simp at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h <;> simp at h <;>
      exact absurd h (ne_of_lt hik)

private theorem fifth_nodup_labels {h : ℕ} (y : JointTimes h) :
    (fifthPastLabels y ++ [Sum.inl (none, false), Sum.inl (none, true)]).Nodup := by
  refine List.nodup_append.mpr ⟨fifth_nodup_pastLabels y, by simp, ?_⟩
  intro a ha b hb
  obtain ⟨i, hi⟩ := (fifth_mem_pastLabels y a).mp ha
  simp at hb
  rintro rfl
  rcases hi with rfl | rfl <;> rcases hb with h | h <;> simp at h

private theorem fifth_mem_labels_iff {h : ℕ} (y : JointTimes h) (a : FifthName h) :
    a ∈ fifthPastLabels y ++ [Sum.inl (none, false), Sum.inl (none, true)] ↔
      a ∈ (active (O := JointName h) ∅ : Finset (FifthName h)) := by
  rcases a with o | ⟨k, b⟩
  · refine iff_of_true ?_ (active_original _ _)
    obtain ⟨o, b⟩ := o
    cases o with
    | none => exact List.mem_append.mpr (Or.inr (by simp))
    | some i =>
        exact List.mem_append.mpr (Or.inl ((fifth_mem_pastLabels y
          (Sum.inl (some i, b))).mpr ⟨i, by cases b <;> simp⟩))
  · refine iff_of_false ?_ ?_
    · intro hmem
      rcases List.mem_append.mp hmem with hpast | htail
      · obtain ⟨i, hi⟩ := (fifth_mem_pastLabels y _).mp hpast
        rcases hi with hi | hi <;> cases hi
      · simp at htail
    · intro hact
      have h' := (active_mark (O := JointName h) (∅ : Finset ℕ) k b).mp hact
      simp at h'

private theorem fifth_coe_append_pair {α : Type} (L : List α) (a b : α) :
    (↑L : Multiset α) + (a ::ₘ b ::ₘ 0) = ↑(L ++ [a, b]) := by
  rw [← Multiset.coe_add]
  rfl

private theorem joint_tree_geometry {D : Trial} {h : ℕ} (y : JointTimes h)
    (hy : y ∈ jointDomain D h (· < ·)) :
    (jointTree y).labels = (active (O := JointName h) ∅).val ∧
      (jointTree y).orderedForks ∧ (jointTree y).occupied := by
  classical
  simp only [jointDomain, Set.mem_ofPred_eq] at hy
  obtain ⟨hpw, hmem⟩ := hy
  have hlist : (jointPast y.1).map Prod.fst ++ [y.2] = List.ofFn y.1 ++ [y.2] := by
    unfold jointPast
    rw [List.map_ofFn]
    rfl
  have hs : StrictAt 0 (jointTree y) := by
    unfold jointTree
    rw [comb_order, hlist]
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hpw⟩
    exact (hmem q hq).1.1
  have ho : (jointTree y).orderedForks := hs.2
  have hl : (jointTree y).labels = (active (O := JointName h) ∅).val := by
    unfold jointTree
    rw [comb_labels, fifth_coe_append_pair]
    refine (Multiset.Nodup.ext (Multiset.coe_nodup.mpr (fifth_nodup_labels y))
      (active (O := JointName h) ∅).nodup).mpr ?_
    intro a
    simpa only [Multiset.mem_coe, Finset.mem_val] using fifth_mem_labels_iff y a
  have hocc : (jointTree y).occupied := by
    exact comb_tree_occupied (.inl (none, false)) (.inl (none, true)) y.2 (jointPast y.1)
  exact ⟨hl, ho, hocc⟩

private theorem cut_singlePrice_le (D : Trial) {n h : ℕ} (hn : 0 < n)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D)
    (hν : ∀ q, freeMeasure D {q} = 0)
    (T : CompactTree (Name (JointName h))) (i : ℕ) (c : ℝ)
    (hlabels : T.labels = (active (O := JointName h) ∅).val)
    (hordered : T.orderedForks) (hoccupied : T.occupied)
    (F : (JointName h → Configuration n) → ℝ)
    (hF : ∀ w, |F w| ≤ c) :
    let Q := ofTrial D hn hρ clock
    singlePrice D Q F T i 5 ≤ c * singlePrice D Q (fun _ => 1) T i 5 := by
  classical
  let Q := ofTrial D hn hρ clock
  let G : Unit → (JointName h → Configuration n) → ℝ := fun _ _ => 1
  let d : Unit → ℝ := fun _ => c
  have hν' : ∀ q, parisiFreeMeasure D.profile.val Q.floor {q} = 0 := by
    simpa [SKUpper.freeMeasure, Q, ofTrial] using hν
  have hdom := Q.jointWeight_dom D.profile.val D.profile.property hν' (fun w => |F w|) G d
    (fun _ => abs_nonneg _) (fun w => by
      simpa [G, d] using hF w)
    {i} (singlePower i 5) T hlabels hordered hoccupied
  simpa [singlePrice, G, d, Q, ofTrial, SKUpper.freeMeasure] using hdom

private theorem price_power_absorb (m j C k : ℕ) (hk : 2*j + 9*C + 3 ≤ k)
    (h : ℕ) (hh : h + 1 ≤ 3*(m+1)) :
    5 * (2:ℝ)^(C*(h+1)^2) * ((2:ℝ)^(j*(m+1)^2))^2 ≤
      (2:ℝ)^(k*(m+1)^2) := by
  have hn : 1 ≤ (m+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos m)
  have hsq : (h+1)^2 ≤ (3*(m+1))^2 := Nat.pow_le_pow_left hh 2
  have hexp : C*(h+1)^2 ≤ (9*C)*(m+1)^2 := by
    calc C*(h+1)^2 ≤ C*(3*(m+1))^2 := Nat.mul_le_mul_left C hsq
      _ = (9*C)*(m+1)^2 := by ring
  have h5 : (5:ℝ) ≤ (2:ℝ)^(3*(m+1)^2) := by
    calc (5:ℝ) ≤ (2:ℝ)^3 := by norm_num
      _ ≤ (2:ℝ)^(3*(m+1)^2) :=
        pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hE : (2:ℝ)^(C*(h+1)^2) ≤ (2:ℝ)^((9*C)*(m+1)^2) :=
    pow_le_pow_right₀ (by norm_num) hexp
  have hK : (2*j + 9*C + 3)*(m+1)^2 ≤ k*(m+1)^2 :=
    Nat.mul_le_mul_right _ hk
  calc 5 * (2:ℝ)^(C*(h+1)^2) * ((2:ℝ)^(j*(m+1)^2))^2
      ≤ (2:ℝ)^(3*(m+1)^2) * (2:ℝ)^((9*C)*(m+1)^2) *
          ((2:ℝ)^(j*(m+1)^2))^2 := by gcongr
    _ = (2:ℝ)^((2*j + 9*C + 3)*(m+1)^2) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      ring
    _ ≤ (2:ℝ)^(k*(m+1)^2) := pow_le_pow_right₀ (by norm_num) hK

public theorem GrowthFifthNear : SKSharp.GrowthFifthNearStatement := by
  intro hJG p j
  obtain ⟨C, hGrowth⟩ := hJG p.β p.hβ 4 (by norm_num)
  have hAbs := BudgetScale.large_power_negligible (A := (1:ℝ)) (J := (12:ℝ))
    (γ := (3/400:ℝ)) (by norm_num) (by norm_num) (by norm_num) 32
  have hK : ∀ᶠ k : ℕ in atTop, 2*j + 9*C + 3 ≤ k :=
    Filter.eventually_ge_atTop _
  filter_upwards [hK] with k hk
  filter_upwards [hAbs] with N hAbsN
  intro R hR
  rcases hR with ⟨hData, hRest⟩
  rcases hRest with ⟨hConst, hEighth⟩
  rcases hData with ⟨hBase, hBlocks⟩
  rcases hBase with ⟨⟨hScales, _hRanks⟩, ⟨hOrders, _hMoments⟩⟩
  rcases hBlocks with ⟨⟨_hExpansion, _hChart⟩,
    ⟨_hInvariant, ⟨_hSlotMoments, hCoefficients⟩⟩⟩
  rcases hScales with ⟨_hN, hDN, hBeta, _hRho, _hTrial, hr, hr1, _hA, _hv,
    _hH, _hHW, hM, _hMdef, _hPressure, _hClock, _hVariance, hFree, _rest⟩
  have hm6 : (R.m:ℝ)+1 ≤ 6*(ell N)^(1/3:ℝ) := by
    unfold growthOrders at hOrders
    dsimp only at hOrders
    exact hOrders.2.2.2.1
  have hEll : 1 ≤ ell N := BudgetScale.ell_ge_one (by omega)
  have hLpos : 0 < R.L := by
    unfold GrowthRow.L
    rw [hDN]
    exact pow_pos (lt_of_lt_of_le zero_lt_one hEll) 32
  have hPj : 0 < R.price j := Sides.price_pos R.m j
  have hMpos : 0 < R.M := hM
  unfold growthFifthNear
  intro w
  filter_upwards [hCoefficients w, hEighth w] with z hzCoeff hzEighth
  have hCcut : 0 ≤ R.price j * R.L^w.h :=
    mul_nonneg hPj.le (pow_nonneg hLpos.le _)
  filter_upwards [hzEighth, eventually_mem_nhdsWithin] with y hyEighth hyStrict
  have hgeom := joint_tree_geometry y hyStrict
  obtain ⟨hlabels, hordered, hoccupied⟩ := hgeom
  have hJGdata := hGrowth R.D w.n w.hn w.hN hBeta w.ht w.hc w.h y
  rcases hJGdata with ⟨_hleaves, _hsize, hExpansion, _hBudget⟩
  have hCcoeff : ∀ t, |w.cut z t| ≤ R.price j * R.L^w.h := hzCoeff.2.2.1
  have hcut (i : ℕ) := cut_singlePrice_le R.D w.hn w.ht w.hc hFree (jointTree y) i
    (R.price j * R.L^w.h) hlabels hordered hoccupied (w.cut z) (fun t => hCcoeff t)
  have hconst (i : ℕ) :
      singlePrice R.D w.Q (fun _ => 1) (jointTree y) i 5 ≤
        R.price j * R.r^(11/400:ℝ) / R.M := hConst w y hyStrict hyEighth i
  have hsum : (∑ i ∈ Finset.range 5,
      singlePrice R.D w.Q (w.cut z) (jointTree y) i 5) ≤
        5 * (R.price j * R.L^w.h) * (R.price j * R.r^(11/400:ℝ) / R.M) := by
    calc
      _ ≤ ∑ i ∈ Finset.range 5,
          (R.price j * R.L^w.h) * (R.price j * R.r^(11/400:ℝ) / R.M) := by
            apply Finset.sum_le_sum
            intro i hi
            exact le_trans (hcut i) (mul_le_mul_of_nonneg_left (hconst i) hCcut)
      _ = 5 * (R.price j * R.L^w.h) * (R.price j * R.r^(11/400:ℝ) / R.M) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
  have hseed : w.seed ≤ 2 := by
    rcases w.kind with h | ⟨h, _⟩ <;> omega
  have hhNat : w.h + 1 ≤ 3*(R.m+1) := by
    change R.m + w.seed + 1 ≤ 3*(R.m+1)
    omega
  have hcoeff := price_power_absorb R.m j C k hk w.h hhNat
  have hpricej : R.price j = (2:ℝ)^(j*(R.m+1)^2) := rfl
  have hpricek : R.price k = (2:ℝ)^(k*(R.m+1)^2) := rfl
  have hExpCoeff : 5 * expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
      (R.price j)^2 ≤ R.price k := by
    rw [hpricej, hpricek]
    have hExp := hExpansion
    calc
      5 * expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
          ((2:ℝ)^(j*(R.m+1)^2))^2
        ≤ 5 * (2:ℝ)^(C*(w.h+1)^2) * ((2:ℝ)^(j*(R.m+1)^2))^2 := by gcongr
      _ ≤ (2:ℝ)^(k*(R.m+1)^2) := hcoeff
  have hAbsR : R.L^w.h ≤ R.r^(-(3/400:ℝ)) := by
    have hh : (w.h:ℝ) ≤ 12*(ell N)^(1/3:ℝ) := by
      have hh' : (w.h:ℝ) ≤ 2*((R.m:ℝ)+1) := by
        have hnat : w.h ≤ 2*(R.m+1) := by
          change R.m + w.seed ≤ 2*(R.m+1)
          omega
        exact_mod_cast hnat
      nlinarith
    have h0 := hAbsN w.h hh
    simpa [GrowthRow.L, hDN, GrowthRow.r, hDN] using h0
  have hpow11 : 0 ≤ R.r^(11/400:ℝ) := Real.rpow_nonneg hr.le _
  have hpowNeg : 0 ≤ R.r^(-(3/400:ℝ)) := Real.rpow_nonneg hr.le _
  have hM0 : 0 < R.M := hM
  have hmain : 5 * expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
      (R.price j * R.L^w.h) * (R.price j * R.r^(11/400:ℝ) / R.M) ≤
        R.price k * R.r^(1/50:ℝ) / R.M := by
    have hprod : R.L^w.h * R.r^(11/400:ℝ) ≤
        R.r^(-(3/400:ℝ)) * R.r^(11/400:ℝ) :=
      mul_le_mul_of_nonneg_right hAbsR hpow11
    have hpow : R.r^(-(3/400:ℝ)) * R.r^(11/400:ℝ) = R.r^(1/50:ℝ) := by
      rw [← Real.rpow_add hr]
      norm_num
    have hExp0 : 0 ≤ expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount := by
      unfold expansionFactor jointRemainderFactor SKRow.Schedule.partitionLoss retention
      positivity
    have hfactor : 0 ≤ 5 * expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
        (R.price j)^2 :=
      mul_nonneg (mul_nonneg (by norm_num) hExp0) (sq_nonneg (R.price j))
    calc
      _ = (5 * expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
          (R.price j)^2) * (R.L^w.h * R.r^(11/400:ℝ)) / R.M := by ring
      _ ≤ (5 * expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
          (R.price j)^2) * (R.r^(-(3/400:ℝ)) * R.r^(11/400:ℝ)) / R.M := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod hfactor) hM.le
      _ = (5 * expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
          (R.price j)^2) * R.r^(1/50:ℝ) / R.M := by rw [hpow]
      _ ≤ R.price k * R.r^(1/50:ℝ) / R.M := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hExpCoeff (Real.rpow_nonneg hr.le _)) hM.le
  unfold GrowthInput.fifth
  calc
    expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
        (∑ i ∈ Finset.range 5, singlePrice R.D w.Q (w.cut z) (jointTree y) i 5)
      ≤ expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
          (5 * (R.price j * R.L^w.h) * (R.price j * R.r^(11/400:ℝ) / R.M)) :=
        mul_le_mul_of_nonneg_left hsum (by
          unfold expansionFactor jointRemainderFactor retention SKRow.Schedule.partitionLoss
          positivity)
    _ ≤ R.price k * R.r^(1/50:ℝ) / R.M := by
      calc
        _ = 5 * expansionFactor (scalarSpeed R.D) 4 (jointTree y).leafCount *
            (R.price j * R.L^w.h) * (R.price j * R.r^(11/400:ℝ) / R.M) := by ring
        _ ≤ R.price k * R.r^(1/50:ℝ) / R.M := hmain

end SKSharp.Short.Proofs
