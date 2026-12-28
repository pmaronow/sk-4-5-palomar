module
public import SX.Short.Statements.MeanCore

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper
open scoped Classical
open SKSharp SKSharp.Heat SKSharp.Heat.Sites SKSharp.Heat.MarkedNames SKSharp.Scalar

private def pairPerm (i j : ℕ) : Equiv.Perm ℕ :=
  (Equiv.swap 0 i).trans (Equiv.swap ((Equiv.swap (0:ℕ) i) 1) j)

private theorem pairPerm_zero {i j : ℕ} (hij : i ≠ j) : pairPerm i j 0 = i := by
  have hk : i ≠ (Equiv.swap (0:ℕ) i) 1 := by
    intro h
    have h0 : (Equiv.swap (0:ℕ) i) 0 = i := Equiv.swap_apply_left 0 i
    have h01 : (0:ℕ) = 1 := (Equiv.swap (0:ℕ) i).injective (h0.trans h)
    exact absurd h01 (by decide)
  unfold pairPerm
  rw [Equiv.trans_apply, Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne hk hij

private theorem pairPerm_one (i j : ℕ) : pairPerm i j 1 = j := by
  unfold pairPerm
  rw [Equiv.trans_apply]
  exact Equiv.swap_apply_left _ _

private theorem rename_fix (e : Equiv.Perm ℕ) (T : CompactTree (Name (JointName 0)))
    (hT : T.labels = (active (O := JointName 0) ∅).val) :
    T.rename (SKSharp.Mean.rename e) = T := by
  apply CompactTree.rename_eq_self
  intro x hx
  rw [hT] at hx
  rcases x with o | ⟨k, b⟩
  · rfl
  · exact absurd ((active_mark (O := JointName 0) ∅ k b).mp (Finset.mem_val.mp hx))
      (Finset.notMem_empty k)

private theorem marks_pair_map (e : Equiv.Perm ℕ) :
    (marks (O := JointName 0) 0 ++ marks (O := JointName 0) 1).map (SKSharp.Mean.rename e) =
      marks (O := JointName 0) (e 0) ++ marks (O := JointName 0) (e 1) := rfl

private theorem run_transport (T : CompactTree (Name (JointName 0))) (hO : T.orderedForks)
    (g : Name (JointName 0) → Name (JointName 0)) (w : CompactWeights)
    (xs : List (Name (JointName 0))) (hfix : T.rename g = T)
    (F H : CompactTree (Name (JointName 0)) → ℝ)
    (ho : ∀ U, T.InsertionSupport ∅ xs U → F U = H (U.rename g)) :
    T.run w 0 xs F = T.run w 0 (xs.map g) H := by
  have h1 := CompactTree.run_rename g w 0 xs T H
  rw [hfix] at h1
  rw [h1]
  exact CompactTree.run_congr_support w ∅ measure_empty 0 xs T hO F (fun S => H (S.rename g)) ho

private noncomputable def offInt (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n)
    (p : Level) (i j : ℕ) (U : CompactTree (Name (JointName 0))) : ℝ :=
  clockGateProduct (hardClockGate p) (offGates (JointName 0) i j) U *
    (scalarFactor Q D.profile.val
        (pair ((none, false) : JointName 0) ((none, true) : JointName 0)) ({i, j} : Cavity.Labels) U *
      productMoment D ht (fun _ => 1) ({i, j} : Cavity.Labels) U)

private theorem off_run (s : ShortScope) {n : ℕ} (x : ShortCase s n) (f : ShortFrame x)
    (p : Level) (hp : p ∈ Ioo (0:Level) 1)
    (hO : (jointTree (SKSharp.Mean.chart p)).orderedForks)
    (hL : (jointTree (SKSharp.Mean.chart p)).labels = (active (O := JointName 0) ∅).val)
    (i j : ℕ) (hij : i ≠ j) :
    SKSharp.Mean.off f p i j =
      (jointTree (SKSharp.Mean.chart p)).run (CompactWeights.ofFree x.D.s (SKUpper.freeMeasure x.D)) 0
        (marks (O := JointName 0) i ++ marks (O := JointName 0) j)
        (offInt x.D f.ht.1 f.Q p i j) := by
  have hb : ∀ σ : JointName 0 → Bool,
      |pair ((none, false) : JointName 0) ((none, true) : JointName 0) σ| ≤ 1 := by
    intro σ
    simp [pair, abs_mul, Paper.abs_spinSign]
  have h := gatedProductRun_perm x.D f.hm f.size f.ht f.hc x.near.2.2.2.1
    (fun _ => (1:ℝ)) (C := 1) zero_le_one (fun _ => by simp)
    (pair ((none, false) : JointName 0) ((none, true) : JointName 0)) hb
    ({i, j} : Cavity.Labels) p hp.1 hp.2 (offGates (JointName 0) i j)
    (gates_pair_mem (O := JointName 0) i j false false) (jointTree (SKSharp.Mean.chart p)) hO hL
    (xs := Cavity.tags (marks (O := JointName 0)) ({i, j} : Cavity.Labels))
    (ys := marks (O := JointName 0) i ++ marks (O := JointName 0) j) rfl
    (tags_pair_perm (O := JointName 0) i j hij)
  exact h

private theorem offInt_transport (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n) (p : Level)
    (e : Equiv.Perm ℕ) (U : CompactTree (Name (JointName 0)))
    (hs : scalarFactor Q D.profile.val
        (pair ((none, false) : JointName 0) ((none, true) : JointName 0))
        ({e 0, e 1} : Cavity.Labels) (U.rename (SKSharp.Mean.rename e)) =
      scalarFactor Q D.profile.val
        (pair ((none, false) : JointName 0) ((none, true) : JointName 0))
        ({0, 1} : Cavity.Labels) U)
    (hr : productMoment D ht (fun _ => 1) ({e 0, e 1} : Cavity.Labels)
        (U.rename (SKSharp.Mean.rename e)) =
      productMoment D ht (fun _ => 1) ({0, 1} : Cavity.Labels) U)
    (hg : clockGateProduct (hardClockGate p) (offGates (JointName 0) (e 0) (e 1))
        (U.rename (SKSharp.Mean.rename e)) =
      clockGateProduct (hardClockGate p) (offGates (JointName 0) 0 1) U) :
    offInt D ht Q p 0 1 U = offInt D ht Q p (e 0) (e 1) (U.rename (SKSharp.Mean.rename e)) := by
  unfold offInt
  rw [hg, hs, hr]

public theorem MeanOff : SKSharp.Mean.OffStatement := by
  unfold SKSharp.Mean.OffStatement
  intro hSpin hPhys s n x f p hPt hSt i j hij
  obtain ⟨hPlt, -⟩ := hPt
  obtain ⟨hO, -, hL, -⟩ := hSt
  have hp : p ∈ Ioo (0:Level) 1 := by
    have h : (List.ofFn (SKSharp.Mean.chart p).1 ++ [(SKSharp.Mean.chart p).2]).Pairwise (· < ·) ∧
        ∀ q ∈ List.ofFn (SKSharp.Mean.chart p).1 ++ [(SKSharp.Mean.chart p).2],
          q ∈ Ioo (0:Level) 1 ∩ freeSupport x.D := hPlt
    exact (h.2 p (by simp)).1
  obtain ⟨e, he0, he1⟩ : ∃ e : Equiv.Perm ℕ, e 0 = i ∧ e 1 = j :=
    ⟨pairPerm i j, pairPerm_zero hij, pairPerm_one i j⟩
  rw [off_run s x f p hp hO hL i j hij, off_run s x f p hp hO hL 0 1 (by norm_num)]
  have hmap : marks (O := JointName 0) i ++ marks (O := JointName 0) j =
      (marks (O := JointName 0) 0 ++ marks (O := JointName 0) 1).map (SKSharp.Mean.rename e) := by
    rw [marks_pair_map, he0, he1]
  rw [hmap]
  apply Eq.symm
  apply run_transport (jointTree (SKSharp.Mean.chart p)) hO (SKSharp.Mean.rename e) _ _ (rename_fix e _ hL)
  intro U hU
  have hOU : U.orderedForks := hU.1
  have hLU : U.labels = (active ({0, 1} : Cavity.Labels)).val :=
    hU.2.2.1.trans (active_append_marks 0 1 (by norm_num) _ hL)
  have hs := hSpin f e U hOU hLU
  have hpr := hPhys f e U hOU hLU
  rw [← he0, ← he1]
  exact offInt_transport x.D f.ht.1 f.Q p e U hs hpr.1 (hpr.2 p)

end SKSharp.Short.Proofs
