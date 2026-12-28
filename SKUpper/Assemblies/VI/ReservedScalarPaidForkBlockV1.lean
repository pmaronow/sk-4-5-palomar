module
public import SKUpper.Assemblies.VI.ReservedScalarOccupiedForkV1

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper FourPapersCommon

namespace SKUpper.Route.ScalarOccupiedForkTree

def simultaneousFactors (paid : ℕ → Bool) : ScalarOccupiedForkTree → List ScalarOccupiedForkTree
  | .terminal 0 => []
  | .terminal (n+1) => [.terminal (n+1)]
  | .fork d U V =>
      if paid d then U.simultaneousFactors paid ++ V.simultaneousFactors paid else [.fork d U V]

def FullyOccupied : ScalarOccupiedForkTree → Prop
  | .terminal _ => True
  | .fork _ U V => 0 < U.occurrences ∧ 0 < V.occurrences ∧ U.FullyOccupied ∧ V.FullyOccupied

theorem simultaneousFactors_length (paid : ℕ → Bool) (T : ScalarOccupiedForkTree)
    (ht : T.FullyOccupied) : (T.simultaneousFactors paid).length ≤ T.occurrences := by
  induction T with
  | terminal n => cases n <;> simp [simultaneousFactors, occurrences]
  | fork d U V hU hV =>
    obtain ⟨hu,hv,hoccU,hoccV⟩ := ht
    by_cases hpd : paid d = true
    · simpa [simultaneousFactors, hpd, occurrences] using Nat.add_le_add (hU hoccU) (hV hoccV)
    · simp [simultaneousFactors, hpd, occurrences]
      omega

theorem eval_congr (D : Trial) (g : Couplings 1) (Q R : ℕ → Level) (T : ScalarOccupiedForkTree)
    (eq : ∀ d ∈ T.depths, Q d = R d) (a : Level) : T.eval D g Q a = T.eval D g R a := by
  induction T generalizing a with
  | terminal n => rfl
  | fork d U V hU hV =>
    have root : Q d = R d := eq _ (List.mem_cons.mpr (Or.inl rfl))
    have eqU : U.eval D g Q (Q d) = U.eval D g R (Q d) :=
      hU (fun j hj => eq _ (List.mem_cons.mpr (Or.inr (List.mem_append_left _ hj)))) _
    have eqV : V.eval D g Q (Q d) = V.eval D g R (Q d) :=
      hV (fun j hj => eq _ (List.mem_cons.mpr (Or.inr (List.mem_append_right _ hj)))) _
    rw [eval,eval,eqU,eqV,root]

theorem eval_eq_simultaneousFactors (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (Q : ℕ → Level) (paid : ℕ → Bool) (T : ScalarOccupiedForkTree)
    (q : Level) (times : ∀ d ∈ T.depths, paid d = true → Q d = q)
    (valid : T.ValidAt Q q) (x : ℝ) :
    T.eval D g Q q x =
      ((T.simultaneousFactors paid).map (fun U => U.eval D g Q q x)).prod := by
  induction T with
  | terminal n =>
    cases n with
    | zero => simp [eval,simultaneousFactors,scalarCutTransition_const D hR g q 1 q.property.2]
    | succ n => simp [simultaneousFactors]
  | fork d U V hU hV =>
    by_cases hpd : paid d = true
    · have he := times d (List.mem_cons.mpr (Or.inl rfl)) hpd
      have htU (j : ℕ) (hj : j ∈ U.depths) : paid j = true → Q j = q :=
        times j (List.mem_cons.mpr (Or.inr (List.mem_append_left _ hj)))
      have htV (j : ℕ) (hj : j ∈ V.depths) : paid j = true → Q j = q :=
        times j (List.mem_cons.mpr (Or.inr (List.mem_append_right _ hj)))
      have hu : U.ValidAt Q q := he ▸ valid.2.1
      have hv : V.ValidAt Q q := he ▸ valid.2.2
      rw [show (ScalarOccupiedForkTree.fork d U V).eval D g Q q x =
          scalarCutTransition D g q q (fun y => U.eval D g Q q y * V.eval D g Q q y) x by
        simp only [eval,he]]
      rw [scalarCutTransition_self D g q (fun y => U.eval D g Q q y * V.eval D g Q q y)
        ((U.measurable_eval D hR g Q q).mul (V.measurable_eval D hR g Q q)) x]
      simp only [simultaneousFactors,hpd,ite_true,List.map_append,List.prod_append]
      rw [hU htU hu,hV htV hv]
    · simp [simultaneousFactors,hpd]

theorem eval_paidForkBlock_between (D : Trial) (hR : AdmissibleRow (responseScalarRow D))
    (g : Couplings 1) (Q ref : ℕ → Level) (paid : ℕ → Bool) (T : ScalarOccupiedForkTree)
    (a q b : Level) (ha : a ≤ q) (hb : q ≤ b)
    (times : ∀ d ∈ T.depths, paid d = true → Q d = q)
    (valid : T.ValidAt Q q)
    (tail : ∀ U ∈ T.simultaneousFactors paid,
      U.ValidAt Q b ∧ ∀ d ∈ U.depths, Q d = ref d) (x : ℝ) :
    T.eval D g Q a x =
      scalarCutTransition D g a q (fun y =>
        ((T.simultaneousFactors paid).map (fun U =>
          scalarCutTransition D g q b (U.eval D g ref b) y)).prod) x := by
  rw [← T.eval_prefix D hR g Q ha valid x]
  congr 1
  funext y
  rw [T.eval_eq_simultaneousFactors D hR g Q paid q times valid y]
  congr 1
  apply List.map_congr_left
  intro U hU
  obtain ⟨hcut,he⟩ := tail U hU
  rw [← U.eval_congr D g Q ref he b]
  exact (U.eval_prefix D hR g Q hb hcut y).symm

end SKUpper.Route.ScalarOccupiedForkTree

namespace SKUpper.Route

theorem scalarOccupiedForkTree_fullyOccupied {d : ℕ} (T : FiniteTerminalGenealogy d)
    (L : List (SpinAddress T)) : (scalarOccupiedForkTree T L).FullyOccupied := by
  induction T with
  | leaf => trivial
  | advance U hU => exact hU L
  | fork U V hU hV =>
    simp only [scalarOccupiedForkTree]
    split_ifs with hleft hright
    · exact hV _
    · exact hU _
    · refine ⟨?_,?_,hU _,hV _⟩
      · rw [scalarOccupiedForkTree_occurrences]
        exact List.length_pos_iff_ne_nil.mpr hleft
      · rw [scalarOccupiedForkTree_occurrences]
        exact List.length_pos_iff_ne_nil.mpr hright

theorem scalarOccupiedForkTree_simultaneousFactors_length (paid : ℕ → Bool)
    {d : ℕ} (T : FiniteTerminalGenealogy d) (L : List (SpinAddress T)) :
    ((scalarOccupiedForkTree T L).simultaneousFactors paid).length ≤ L.length :=
  ((scalarOccupiedForkTree T L).simultaneousFactors_length paid
    (scalarOccupiedForkTree_fullyOccupied T L)).trans_eq (scalarOccupiedForkTree_occurrences T L)

end SKUpper.Route
