module
public import HeatPairMarginal
public import HeatWeightedExpansion

@[expose] public section

open Set MeasureTheory Filter Multiset
open scoped Classical Topology BigOperators Nat

namespace SKSharp.Heat
noncomputable section

open QuantitativePaper QuantitativeFollowup CompactShape SKSharp.Thermal Signed MarkedNames Cavity SKRow.Schedule

local instance {O : Type} : DecidableEq (Name O) := Classical.decEq _

theorem prod_le_sum_powers {J : Type} (A : Finset J) (hA : A.Nonempty) {a : J → ℝ} (ha : ∀ j ∈ A, 0 ≤ a j) :
    ∏ j ∈ A, a j ≤ ∑ j ∈ A, a j^A.card := by
  obtain ⟨j,hj,hMax⟩ := A.exists_max_image a hA
  have h := Finset.prod_le_prod₀ ha (fun i hi => hMax i hi)
  rw [Finset.prod_const] at h
  exact h.trans (Finset.single_le_sum (f := fun i => a i^A.card) (fun i hi => pow_nonneg (ha i hi) _) hj)

namespace CompactRow

variable {n : ℕ} (Q : CompactRow n) (G : GridLaw) {O : Type} [Fintype O]

abbrev pairNames (i : ℕ) : Finset (Name O) := {mark i false,mark i true}

theorem pairNames_subset {A : Labels} {i : ℕ} (hi : i∈A) : pairNames (O := O) i ⊆ active A := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact (active_mark A i false).mpr hi
  · rw [Finset.mem_singleton] at hx
    rw [hx]
    exact (active_mark A i true).mpr hi

omit [Fintype O] in
abbrev finitePairTest (B : (Q.schedule G).MarkTree O) (i m : ℕ)
    (a : Assignment (Configuration (n+1)) (pairNames (O := O) i)) : ℝ :=
  |(Q.schedule G).restPair B i (fun z => SKRow.restConfiguration (readAssignment a z))|^m

theorem finitePairTest_restrict {A : Labels} (B : (Q.schedule G).MarkTree O) {i : ℕ} (hi : i ∈ A) (m : ℕ)
    (a : Assignment (Configuration (n+1)) (active (O := O) A)) :
    Q.finitePairTest G B i m (restrictAssignment (pairNames_subset hi) a) =
      |(Q.schedule G).restPair B i (fun z => SKRow.restConfiguration (readAssignment a z))|^m := by
  simp only [finitePairTest,restPair]
  rw [read_restrict _ _ (show mark i false ∈ pairNames i by simp only [pairNames,Finset.mem_insert_self]),
    read_restrict _ _ (show mark i true ∈ pairNames i by simp [pairNames])]

set_option backward.isDefEq.respectTransparency false in
theorem finitePair_endpoint_le (hFloor : G.floor=Q.floor) (B : (Q.schedule G).MarkTree O) {A : Labels}
    (hvalid : valid (Q.schedule G).rootIndex A B) (hLive : Live (Q.schedule G).rootIndex B)
    {i : ℕ} (hi : i ∈ A) (m : ℕ) (hm : 0 < m) :
    let P := Q.schedule G
    let f := fun j => Q.pairCost G.profile m (G.clock (j+1))
    P.jointValue (fun _ _ => 1) (pairNames i) (Q.finitePairTest G B i m) 1 B 0 ≤
      P.normalizer (O := O) 1 * charge f P.rootIndex B := by
  let P := Q.schedule G
  let f := fun j => Q.pairCost G.profile m (G.clock (j+1))
  let x : Name O := mark i false
  let y : Name O := mark i true
  have hx := count_valid hvalid ((active_mark A i false).mpr hi)
  have hy := count_valid hvalid ((active_mark A i true).mpr hi)
  obtain ⟨j,hp⟩ := pairAt_exists P.rootIndex B hx hy
  have hj : P.markHeight B i = j := hp.pairHeight_eq
  change P.jointValue (fun _ _ => 1) (pairNames i) (Q.finitePairTest G B i m) 1 B 0 ≤ _
  by_cases he : j=0
  · have htest : Q.finitePairTest G B i m = fun _ => 0 := by
      funext a
      have hj' : (Q.schedule G).markHeight B i = 0 := hj.trans he
      simp [finitePairTest,restPair,hj',zero_pow hm.ne']
    rw [htest]
    have heq : P.jointValue (fun _ _ => 1) (pairNames i) (fun _ => 0) 1 B 0 = 0 := by
      unfold jointValue
      simp
    rw [heq]
    exact mul_nonneg (Cascade.rootNormalizer_pos _ _).le
      (charge_nonneg f (fun j => Q.pairCost_nonneg G.profile m _) hLive)
  have hj₀ := Nat.pos_of_ne_zero he
  have hc := hp.charge_le hj₀ hLive f (fun j => Q.pairCost_nonneg G.profile m _)
  have htest : Q.finitePairTest G B i m =
      fun a => |Q.pairCharge (G.clock j) (readAssignment a x) (readAssignment a y)|^m := by
    funext a
    have hj' : (Q.schedule G).markHeight B i = j := hj
    dsimp only [finitePairTest,restPair,pairCharge]
    rw [hj',ite_eq_right he,show (Q.schedule G).level j = (G.clock j : ℝ) from G.rowSchedule_level ..]
    rfl
  rw [htest]
  have h := Q.grid_pair_jointValue G hFloor (mark_distinct i) B hx hy hj₀ hp
    (fun u v => |Q.pairCharge (G.clock j) u v|^m)
  have h' : P.jointValue (fun _ _ => 1) (pairNames i) (fun a =>
    |Q.pairCharge (G.clock j) (readAssignment a x) (readAssignment a y)|^m) 1 B 0 =
      P.normalizer (O := O) 1 * Q.pairCost G.profile m (G.clock j) := h
  rw [h']
  apply mul_le_mul_of_nonneg_left _ (Cascade.rootNormalizer_pos _ _).le
  simpa only [f,show j-1+1=j from Nat.sub_add_cancel hj₀] using hc

omit [Fintype O] in
theorem tags_card (A : Labels) : (tags (marks (O := O)) A).length = 2*A.card := by
  simp [tags,marks,List.length_flatMap,List.sum_replicate,mul_comm]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem finitePhysicalPrice (hFloor : G.floor=Q.floor)
    (F : (O → Configuration n) → ℝ) (L : (O → Bool) → ℝ) {C : ℝ} (hC : 0≤C)
    (hF : ∀ w, |F w| ≤ C) (hL : ∀ w, |L w| ≤ 1)
    (base : (Q.schedule G).MarkTree O) (hBase : valid (Q.schedule G).rootIndex ∅ base)
    (hLive : Live (Q.schedule G).rootIndex base) (r : ℕ) :
    let P := Q.schedule G
    P.FinitePrice F L base r (fun j => Q.pairCost G.profile (r+1) (G.clock (j+1)))
      (C*(r+1:ℝ)*partitionLoss Q.scalarRate (leaves P.rootIndex base+2*(r+1))) := by
  let P := Q.schedule G
  let f := fun j => Q.pairCost G.profile (r+1) (G.clock (j+1))
  change P.FinitePrice F L base r f _
  intro A hA B hReach b U _ ζ hζ
  let M : Finset (Name O) := active A
  let K := partitionLoss Q.scalarRate (leaves P.rootIndex base+2*(r+1))
  let Z := P.normalizer (O := O) 1
  have hZ : 0 < Z := Cascade.rootNormalizer_pos _ _
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hvalid := reach_valid hBase hReach
  have hBLive := hReach.live hLive
  have hsize := hReach.leaves_le
  rw [tags_card,hA] at hsize
  have hLoss : partitionLoss P.scalarRate (leaves P.rootIndex B) ≤ K := by
    unfold partitionLoss K
    apply Real.exp_le_exp.mpr
    change Q.scalarRate * _ ≤ Q.scalarRate * _
    gcongr
    exact Q.scalarRate_pos.le
  have hocc (x : Name O) (hx : x∈M) : (labels P.rootIndex B).count x=1 := count_valid hvalid hx
  have hmem (x : Name O) (hx : x∈M) : x ∈ labels P.rootIndex B := count_pos.mp (by rw [hocc x hx]; omega)
  let iFresh := A.sup id+1
  have hFresh : iFresh ∉ A := fun hi => by
    have h := Finset.le_sup (f := id) hi
    dsimp [iFresh] at h
    omega
  have hxF : mark (O := O) iFresh false ∉ labels P.rootIndex B := by
    rw [show labels P.rootIndex B = M.val from hvalid]
    simpa only [M,Finset.mem_val,active_mark] using hFresh
  have hyF : mark (O := O) iFresh true ∉ labels P.rootIndex B := by
    rw [show labels P.rootIndex B = M.val from hvalid]
    simpa only [M,Finset.mem_val,active_mark] using hFresh
  let J (i : ℕ) (a : Assignment (Configuration (n+1)) M) :=
    |P.restPair B i (fun x => SKRow.restConfiguration (readAssignment a x))|^(r+1)
  have hJ (i : ℕ) (hi : i∈A) :
      P.jointValue (fun _ _ => 1) M (J i) ζ B 0 ≤ K*(Z*charge f P.rootIndex B) := by
    let S : Finset (Name O) := pairNames i
    let Gtest := Q.finitePairTest G B i (r+1)
    have hS : S ⊆ M := pairNames_subset hi
    have he : (fun a => Gtest (restrictAssignment hS a)) = J i := funext fun a => Q.finitePairTest_restrict G B hi _ a
    rw [← he,P.jointValue_restrict hS Gtest B hocc]
    refine (P.jointValue_transfer Q.n_pos Q.alpha_pos.ne' Gtest
      (fun a => pow_nonneg (abs_nonneg _) _) (mark_distinct iFresh) B hBLive hxF hyF
        (fun x hx => hmem x (hS hx)) hζ).trans ?_
    exact mul_le_mul hLoss (Q.finitePair_endpoint_le G hFloor B hvalid hBLive hi _ (by omega))
      (P.one_jointValue_nonneg (fun _ => pow_nonneg (abs_nonneg _) _) 1 B) hK
  have htest (a : Assignment (Configuration (n+1)) M) :
      |P.markedJointTest F L b A U B a| ≤ C*∑ i ∈ A, J i a := by
    unfold markedJointTest markedJointTestOn restPart
    rw [abs_mul,abs_mul,Finset.abs_prod]
    have hpos : A.Nonempty := Finset.card_pos.mp (by rw [hA]; omega)
    have hP := prod_le_sum_powers A hpos
      (fun i _ => abs_nonneg (P.restPair B i (fun x => SKRow.restConfiguration (readAssignment a x))))
    rw [hA] at hP
    have hcf := hF (fun x => SKRow.restConfiguration (readAssignment a (Sum.inl x)))
    have hcL := abs_lastPart L b U (fun x => readAssignment a x (Fin.last n)) le_rfl hL
    calc
      _ ≤ (C*(∑ i ∈ A, J i a))*1 := by
        apply mul_le_mul _ hcL (abs_nonneg _) (mul_nonneg hC (Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) _))
        exact mul_le_mul hcf hP (Finset.prod_nonneg fun _ _ => abs_nonneg _) hC
      _ = _ := mul_one _
  have h := P.one_jointValue_abs_le htest ζ B
  rw [P.jointValue_const_mul,P.jointValue_finsetSum] at h
  have hh := h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hJ) hC)
  rw [Finset.sum_const,nsmul_eq_mul,hA,Nat.cast_add,Nat.cast_one] at hh
  have hI : 0≤gridIntegral P.mass f P.rootIndex (P.mass P.rootIndex) :=
    gridIntegral_nonneg f P.signedGrid (fun j => Q.pairCost_nonneg G.profile (r+1) _)
  change |Z⁻¹*P.W F L b A U B ζ| ≤ (C*(r+1:ℝ)*K)*_
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr hZ.le)]
  calc
    _ ≤ Z⁻¹*(C*((r+1:ℝ)*(K*(Z*charge f P.rootIndex B)))) := by
      exact mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hZ.le)
    _ = (C*(r+1:ℝ)*K)*charge f P.rootIndex B := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hI) (by positivity)

end CompactRow
end
end SKSharp.Heat
