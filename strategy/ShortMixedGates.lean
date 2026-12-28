module
public import WeakClock
public import ShortMixedProductOrder
public import ShortThermalPrefixGates
public import KScalarPairMarginal
public import KCompactRunLinearSized
public import HeatDummyVariation

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp.Heat.Sites
noncomputable section

open CompactShape CompactRow MarkedNames Cavity SKRow.Schedule Thermal

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} [Fintype O] {n : ℕ}

def pairClockGate (i : ℕ) (b : Bool) : ClockGate (Name O) :=
  (mark i false,mark i true,b)

theorem pairClockGate_admissible {X : Type} (q : Level) (gs : List (ClockGate X)) {f : CompactTree X → ℝ}
    (hf : Admissible f) : Admissible (fun U => clockGateProduct (hardClockGate q) gs U*f U) := by
  constructor
  · intro t
    exact (measurable_clockGateProduct (measurable_hardClockGate q) gs t).mul (hf.meas t)
  · obtain ⟨C,hC,hb⟩ := hf.bdd
    refine ⟨C,hC,fun U => ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_clockGateProduct_le_one (hardClockGate_range q) gs U)).trans (hb U)

omit [Fintype O] in
theorem gate_partition (q : Level) (i j : ℕ) (U : CompactTree (Name O)) (c : ℝ) :
    c = (clockGateProduct (hardClockGate q) [pairClockGate i false,pairClockGate j false] U*c +
      clockGateProduct (hardClockGate q) [pairClockGate i false,pairClockGate j true] U*c) +
      (clockGateProduct (hardClockGate q) [pairClockGate i true,pairClockGate j false] U*c +
       clockGateProduct (hardClockGate q) [pairClockGate i true,pairClockGate j true] U*c) := by
  unfold clockGateProduct clockGateFactor pairClockGate
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Bool.false_eq_true,ite_false,ite_true]
  ring

omit [Fintype O] in
theorem productResponse_partition (D : Trial) (ht : 0 < D.ρ) (Q : CompactRow n)
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (T : CompactTree (Name O)) (ho : T.orderedForks)
    (q : Level) (i j : ℕ) :
    let A := ({i,j} : Labels)
    let R (a b : Bool) := gatedProductRun D ht Q G L A q [pairClockGate i a,pairClockGate j b] T (tags marks A)
    productResponse D ht Q G L T A = (R false false + R false true)+(R true false + R true true) := by
  intro A R
  let ν := freeMeasure D
  let w := CompactWeights.ofFree D.s ν
  let _ : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  let f (U : CompactTree (Name O)) := scalarFactor Q D.profile.val L A U*clippedProductMoment D ht D.profile.val G A U
  let g (a b : Bool) (U : CompactTree (Name O)) := clockGateProduct (hardClockGate q) [pairClockGate i a,pairClockGate j b] U*f U
  have hf : Admissible f := (scalar_admissible Q D.profile.val L hL A).mul
    (clippedProductMoment_admissible D ht D.profile.val G hC hG A)
  have hg (a b : Bool) : Admissible (g a b) := pairClockGate_admissible q _ hf
  have hSum (a b c d : Bool) : Admissible (fun U => g a b U+g c d U) := by
    constructor
    · intro z
      exact ((hg a b).meas z).add ((hg c d).meas z)
    · obtain ⟨M,hM,hm⟩ := (hg a b).bdd
      obtain ⟨N,hN,hn⟩ := (hg c d).bdd
      exact ⟨M+N,add_nonneg hM hN,fun U => (norm_add_le _ _).trans (add_le_add (hm U) (hn U))⟩
  have hClipped : productResponse D ht Q G L T A = T.run w 0 (tags marks A) f := by
    unfold productResponse
    apply run_congr (keep := fun _ => False) _ (fun _ _ => id) 0 _ ho
    intro U hU _ _
    unfold f
    rw [clippedProductMoment_eq D ht G A U (forward 0 U (Deletion.from_strict hU))]
  have hGate (a b : Bool) : R a b = T.run w 0 (tags marks A) (g a b) :=
    gatedProductRun_clipped D ht Q G L A q _ T ho _
  rw [hClipped,hGate,hGate,hGate,hGate,
    show f = fun U => (g false false U+g false true U)+(g true false U+g true true U) from
      funext fun U => gate_partition q i j U (f U),
    admissible_run_add (hSum false false false true) (hSum true false true true) D.s ν,
    admissible_run_add (hg false false) (hg false true) D.s ν,
    admissible_run_add (hg true false) (hg true true) D.s ν]

omit [Fintype O] in
theorem tags_pair_perm (i j : ℕ) (hij : i≠j) :
    (tags (marks (O := O)) ({i,j}:Labels)).Perm (marks i ++ marks j) := by
  have hi : i∈({i,j}:Labels) := Finset.mem_insert_self _ _
  have hj : i ∉ ({j} : Labels) := by simpa using hij
  simpa only [Finset.erase_insert hj,tags,Finset.toList_singleton,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    using (tags_erase_perm (O := O) hi)

theorem gates_pair_mem (i j : ℕ) (a b : Bool) :
    ∀ g ∈ [pairClockGate (O := O) i a,pairClockGate (O := O) j b],
      g.1 ∈ active ({i,j}:Labels) ∧ g.2.1 ∈ active ({i,j}:Labels) := by
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl <;> simp [pairClockGate]

theorem productResponse_partition_ordered (D : Trial) (hn : 0<n) (hN : D.N=n+1)
    (hρ : D.ρ ∈ Ioo (0:ℝ) 1) (clock : WeakClock D) (hν : ∀ r, freeMeasure D {r}=0)
    (G : (O → Configuration D.N) → ℝ) {C : ℝ} (hC : 0 ≤ C) (hG : ∀ w, ‖G w‖ ≤ C)
    (L : (O → Bool) → ℝ) (hL : ∀ w, |L w| ≤ 1) (T : CompactTree (Name O)) (ho : T.orderedForks)
    (hT : T.labels=(active (O := O) ∅).val)
    (q : Level) (hq₀ : 0 < q) (hq₁ : q < 1) (i j : ℕ) (hij : i≠j) :
    let Q := ofTrial D hn hρ clock
    let A := ({i,j} : Labels)
    let R (a b : Bool) (xs : List (Name O)) := gatedProductRun D hρ.1 Q G L A q [pairClockGate i a,pairClockGate j b] T xs
    productResponse D hρ.1 Q G L T A =
      (R false false (marks i ++ marks j)+R false true (marks i ++ marks j))+
        (R true false (marks j ++ marks i)+R true true (marks i ++ marks j)) := by
  intro Q A R
  have hOrd (a b : Bool) {xs : List (Name O)} (hx : (tags marks A).Perm xs) :
      R a b (tags marks A) = R a b xs :=
    gatedProductRun_perm D hn hN hρ clock hν G hC hG L hL A q hq₀ hq₁ _ (gates_pair_mem (O := O) i j a b) T ho hT rfl hx
  have hP : (tags (marks (O := O)) A).Perm (marks i ++ marks j) := tags_pair_perm i j hij
  have hQ : (tags (marks (O := O)) A).Perm (marks j ++ marks i) := hP.trans (List.perm_append_comm)
  rw [productResponse_partition D hρ.1 Q G hC hG L hL T ho q i j]
  change (R false false (tags marks A)+R false true (tags marks A))+
    (R true false (tags marks A)+R true true (tags marks A)) = _
  rw [hOrd false false hP,hOrd false true hP,hOrd true false hQ,hOrd true true hP]

end
end SKSharp.Heat.Sites
