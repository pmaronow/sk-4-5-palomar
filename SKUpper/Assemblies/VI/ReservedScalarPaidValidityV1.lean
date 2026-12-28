module
public import SKUpper.Assemblies.VI.ReservedScalarPaidTreeV1
import all SKUpper.Assemblies.VI.ReservedScalarPaidIntervalV1

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon

namespace SKUpper.Route.ScalarOccupiedForkTree

def PaidIntervalValid (ref : ℕ → Level) (lo hi : ℕ) (q : Level) :
    ScalarOccupiedForkTree → Level → Prop
  | .terminal _, _ => True
  | .fork d U V, a =>
      if hi < d then a ≤ ref d ∧ U.PaidIntervalValid ref lo hi q (ref d) ∧
        V.PaidIntervalValid ref lo hi q (ref d)
      else if lo ≤ d then
        let T := ScalarOccupiedForkTree.fork d U V
        let b := T.fixedUpperCut ref lo
        a ≤ q ∧ q ≤ b ∧ ∀ W ∈ T.simultaneousFactors (fun j => decide (lo ≤ j)), W.ValidAt ref b
      else (ScalarOccupiedForkTree.fork d U V).ValidAt ref a

theorem validAt_iff_of_depth_eq {Q R : ℕ → Level} (T : ScalarOccupiedForkTree)
    (eq : ∀ j ∈ T.depths, Q j = R j) (a : Level) :
    T.ValidAt Q a ↔ T.ValidAt R a := by
  induction T generalizing a with
  | terminal _ => rfl
  | fork d U V hU hV =>
    have root := eq d (List.mem_cons.mpr (Or.inl rfl))
    have eqU (j : ℕ) (hj : j ∈ U.depths) : Q j = R j :=
      eq _ (List.mem_cons.mpr (Or.inr (List.mem_append_left _ hj)))
    have eqV (j : ℕ) (hj : j ∈ V.depths) : Q j = R j :=
      eq _ (List.mem_cons.mpr (Or.inr (List.mem_append_right _ hj)))
    change (a ≤ Q d ∧ U.ValidAt Q (Q d) ∧ V.ValidAt Q (Q d)) ↔
      (a ≤ R d ∧ U.ValidAt R (R d) ∧ V.ValidAt R (R d))
    rw [hU eqU,hV eqV,root]

private theorem paidIntervalValid_block
    (Q ref : ℕ → Level) (T : ScalarOccupiedForkTree) (ord : T.OrderedDepths)
    (a q : Level) (lo hi : ℕ) (ha : a ≤ q) (mono : Antitone Q) (loTime : Q lo = q)
    (below : ∀ d ∈ T.depths, d < lo → Q d = ref d)
    (allBeforeEnd : ∀ d ∈ T.depths, d ≤ hi)
    (paid : ∀ d, lo ≤ d → d ≤ hi → Q d = q) (valid : T.ValidAt Q q) :
    let b := T.fixedUpperCut ref lo
    a ≤ q ∧ q ≤ b ∧ ∀ W ∈ T.simultaneousFactors (fun j => decide (lo ≤ j)), W.ValidAt ref b := by
  intro b
  have times (d : ℕ) (hd : d ∈ T.depths) (hpd : decide (lo ≤ d) = true) : Q d = q :=
    paid d (of_decide_eq_true hpd) (allBeforeEnd d hd)
  have hb : q ≤ b := le_cut ref _ q (fun d hd => by
    obtain ⟨hmem,hlo⟩ := List.mem_filter.mp hd
    have hlt : d < lo := of_decide_eq_true hlo
    rw [← below d hmem hlt,← loTime]
    exact mono hlt.le)
  refine ⟨ha,hb,fun U hU => ?_⟩
  have localDepth := T.simultaneousFactors_below lo ord hU
  have hUq := validAt_simultaneousFactors Q _ T q times valid hU
  have he (d : ℕ) (hd : d ∈ U.depths) : Q d = ref d := below d (localDepth d hd).1 (localDepth d hd).2
  apply (U.validAt_iff_of_depth_eq he b).1
  apply validAt_of_le_retainedDepths hUq
  intro j hj
  obtain ⟨hmem,hlt⟩ := localDepth j hj
  rw [he j hj]
  exact cut_le_mem ref _ j (List.mem_filter.mpr ⟨hmem,decide_eq_true hlt⟩)

theorem paidIntervalValid_of_schedule
    (Q ref : ℕ → Level) (T : ScalarOccupiedForkTree) (ord : T.OrderedDepths)
    (a q : Level) (lo hi : ℕ) (lo_le_hi : lo ≤ hi)
    (mono : Antitone Q) (paid : ∀ d, lo ≤ d → d ≤ hi → Q d = q)
    (fixed : ∀ d ∈ T.depths, (d < lo ∨ hi < d) → Q d = ref d)
    (valid : T.ValidAt Q a) : T.PaidIntervalValid ref lo hi q a := by
  induction T generalizing a with
  | terminal _ => trivial
  | fork d U V hU hV =>
    have root : d ∈ (ScalarOccupiedForkTree.fork d U V).depths :=
      List.mem_cons.mpr (Or.inl rfl)
    have leftDepth (j : ℕ) (hj : j ∈ U.depths) :
        j ∈ (ScalarOccupiedForkTree.fork d U V).depths :=
      List.mem_cons.mpr (Or.inr (List.mem_append_left _ hj))
    have rightDepth (j : ℕ) (hj : j ∈ V.depths) :
        j ∈ (ScalarOccupiedForkTree.fork d U V).depths :=
      List.mem_cons.mpr (Or.inr (List.mem_append_right _ hj))
    simp only [PaidIntervalValid]
    split_ifs with hhi hlo
    · have he := fixed d root (Or.inr hhi)
      obtain ⟨hstart,hleft,hright⟩ := valid
      refine ⟨hstart.trans_eq he,?_,?_⟩
      · exact hU ord.2.1 (ref d) (fun j hj => fixed j (leftDepth j hj)) (he ▸ hleft)
      · exact hV ord.2.2 (ref d) (fun j hj => fixed j (rightDepth j hj)) (he ▸ hright)
    · have htime := paid d hlo (Nat.le_of_not_gt hhi)
      have all (j : ℕ) (hj : j ∈ (ScalarOccupiedForkTree.fork d U V).depths) : j ≤ hi := by
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Nat.le_of_not_gt hhi
        · exact (ord.1 j hj).trans (Nat.le_of_not_gt hhi)
      exact paidIntervalValid_block Q ref _ ord a q lo hi
        (valid.1.trans_eq htime) mono (paid lo le_rfl lo_le_hi)
        (fun j hj h => fixed j hj (Or.inl h)) all paid (htime ▸ ⟨le_rfl,valid.2⟩)
    · apply (validAt_iff_of_depth_eq _ ?_ a).1 valid
      intro j hj
      apply fixed j hj
      apply Or.inl
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Nat.lt_of_not_ge hlo
      · exact (ord.1 j hj).trans_lt (Nat.lt_of_not_ge hlo)

end SKUpper.Route.ScalarOccupiedForkTree
