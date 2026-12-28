module
public import SKUpper.Assemblies.VI.ReservedScalarPaidIntervalV1
public import SKUpper.Assemblies.VI.ReservedScalarPairCutV1

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon

namespace SKUpper.Route.ScalarOccupiedForkTree

def evalPaidInterval (D : Trial) (g : Couplings 1) (ref : ℕ → Level)
    (lo hi : ℕ) (q : Level) : ScalarOccupiedForkTree → Level → ℝ → ℝ
  | .terminal n, a => (ScalarOccupiedForkTree.terminal n).eval D g ref a
  | .fork d U V, a =>
      if hi < d then scalarCutTransition D g a (ref d) (fun x =>
        U.evalPaidInterval D g ref lo hi q (ref d) x * V.evalPaidInterval D g ref lo hi q (ref d) x)
      else if lo ≤ d then
        let T := ScalarOccupiedForkTree.fork d U V
        let b := T.fixedUpperCut ref lo
        let front := T.simultaneousFactors (fun j => decide (lo ≤ j))
        scalarCutTransition D g a q (fun x =>
          (front.map (fun W => scalarCutTransition D g q b (W.eval D g ref b) x)).prod)
      else (ScalarOccupiedForkTree.fork d U V).eval D g ref a

def paidFactorCount (lo hi : ℕ) : ScalarOccupiedForkTree → ℕ
  | .terminal _ => 0
  | .fork d U V =>
      if hi < d then U.paidFactorCount lo hi + V.paidFactorCount lo hi
      else if lo ≤ d then
        ((ScalarOccupiedForkTree.fork d U V).simultaneousFactors (fun j => decide (lo ≤ j))).length
      else 0

theorem paidFactorCount_le_occurrences (T : ScalarOccupiedForkTree) (occ : T.FullyOccupied)
    (lo hi : ℕ) : T.paidFactorCount lo hi ≤ T.occurrences := by
  induction T with
  | terminal n => exact Nat.zero_le _
  | fork d U V hU hV =>
    have h₁ := hU occ.2.2.1
    have h₂ := hV occ.2.2.2
    simp only [paidFactorCount]
    split_ifs
    · exact Nat.add_le_add h₁ h₂
    · exact (ScalarOccupiedForkTree.fork d U V).simultaneousFactors_length _ occ
    · exact Nat.zero_le _

theorem eval_eq_evalPaidInterval
    (D : Trial) (hR : AdmissibleRow (responseScalarRow D)) (g : Couplings 1) (Q ref : ℕ → Level)
    (T : ScalarOccupiedForkTree) (ord : T.OrderedDepths) (a q : Level) (lo hi : ℕ) (lo_le_hi : lo ≤ hi)
    (mono : Antitone Q)
    (paid : ∀ d, lo ≤ d → d ≤ hi → Q d = q)
    (fixed : ∀ d ∈ T.depths, (d < lo ∨ hi < d) → Q d = ref d)
    (valid : T.ValidAt Q a) (x : ℝ) :
    T.eval D g Q a x = T.evalPaidInterval D g ref lo hi q a x := by
  induction T generalizing a x with
  | terminal _ => rfl
  | fork d U V hU hV =>
    have root : d ∈ (ScalarOccupiedForkTree.fork d U V).depths :=
      List.mem_cons.mpr (Or.inl rfl)
    have leftDepth (j : ℕ) (hj : j ∈ U.depths) :
        j ∈ (ScalarOccupiedForkTree.fork d U V).depths :=
      List.mem_cons.mpr (Or.inr (List.mem_append_left _ hj))
    have rightDepth (j : ℕ) (hj : j ∈ V.depths) :
        j ∈ (ScalarOccupiedForkTree.fork d U V).depths :=
      List.mem_cons.mpr (Or.inr (List.mem_append_right _ hj))
    simp only [evalPaidInterval]
    split_ifs with hhi hlo
    · have he := fixed d root (Or.inr hhi)
      rw [eval]
      congr 1
      funext y
      rw [hU ord.2.1 (Q d) (fun j hj => fixed j (leftDepth j hj)) valid.2.1 y,
          hV ord.2.2 (Q d) (fun j hj => fixed j (rightDepth j hj)) valid.2.2 y,he]
    · have htime := paid d hlo (Nat.le_of_not_gt hhi)
      have all (j : ℕ) (hj : j ∈ (ScalarOccupiedForkTree.fork d U V).depths) : j ≤ hi := by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Nat.le_of_not_gt hhi
        · exact (ord.1 j hj).trans (Nat.le_of_not_gt hhi)
      exact (ScalarOccupiedForkTree.fork d U V).eval_paidInterval_between D hR g Q ref ord a q lo hi
        (valid.1.trans_eq htime) mono (paid lo le_rfl lo_le_hi)
        (fun j hj h => fixed j hj (Or.inl h)) all paid (htime ▸ ⟨le_rfl,valid.2⟩) x
    · have all (j : ℕ) (hj : j ∈ (ScalarOccupiedForkTree.fork d U V).depths) : Q j = ref j := by
        apply fixed j hj
        apply Or.inl
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Nat.lt_of_not_ge hlo
        · exact (ord.1 j hj).trans_lt (Nat.lt_of_not_ge hlo)
      rw [eval_congr D g Q ref _ all a]

end SKUpper.Route.ScalarOccupiedForkTree

namespace SKUpper

theorem scalarPairMoment_globalPaidFactors_card_le_six {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3)) (lo hi : ℕ) :
    (Route.scalarOccupiedForkTree X.history.original.tree
      (reservedScalarPairOccurrences X left right B)).paidFactorCount lo hi ≤ 6 := by
  let T := X.history.original.tree
  let L := reservedScalarPairOccurrences X left right B
  let C := Route.scalarOccupiedForkTree T L
  have h := C.paidFactorCount_le_occurrences (Route.scalarOccupiedForkTree_fullyOccupied T L) lo hi
  change C.paidFactorCount lo hi ≤ 6
  apply h.trans
  rw [show C.occurrences = L.length from Route.scalarOccupiedForkTree_occurrences T L,
    show L.length = 2 * B.card from reservedScalarPairOccurrences_length X left right B]
  have hcard : B.card ≤ 3 := by simpa using Finset.card_le_univ B
  omega

theorem scalarPairMoment_eq_evalPaidInterval
    (rows : RowKernelStatement) (D : Trial) (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) {k : ℕ} {H : HistoryTree k}
    (X : ConnectedSummand H) (left right : Fin k) (B : Finset (Fin 3))
    (ref : ℕ → Level) (lo hi : ℕ) (q : Level) (lo_le_hi : lo ≤ hi)
    (paid : ∀ d, lo ≤ d → d ≤ hi → varianceMap D (X.history.original.level d) = q)
    (fixed : ∀ d ∈ (Route.scalarOccupiedForkTree X.history.original.tree
        (reservedScalarPairOccurrences X left right B)).depths,
      (d < lo ∨ hi < d) → varianceMap D (X.history.original.level d) = ref d) :
    scalarPairMoment D X left right B =
      (Route.scalarOccupiedForkTree X.history.original.tree
        (reservedScalarPairOccurrences X left right B)).evalPaidInterval D 0 ref lo hi q 0 0 := by
  let G := X.history.original
  let Q := varianceMap D ∘ G.level
  let L := reservedScalarPairOccurrences X left right B
  let T := Route.scalarOccupiedForkTree G.tree L
  have mono : Antitone Q := clock.2.2.2.2.1.monotone.comp_antitone G.schedule.1
  have hbot : Q G.depth = 0 := by
    change varianceMap D (G.level G.depth) = 0
    rw [G.schedule.2.2,clock.2.2.2.2.2.1]
  have hv : T.ValidAt Q 0 := hbot ▸ Route.scalarOccupiedForkTree_validAt Q mono G.tree L
  rw [scalarPairMoment_eq_occupiedForkTree rows D clock mass]
  exact T.eval_eq_evalPaidInterval D (responseScalarRow_admissibleV5 D clock mass) 0 Q ref
    (Route.scalarOccupiedForkTree_orderedDepths G.tree L) 0 q lo hi lo_le_hi mono paid fixed hv 0

end SKUpper
