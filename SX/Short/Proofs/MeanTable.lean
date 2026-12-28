module
public import SX.Short.Statements.MeanHigh

namespace SKSharp.Short.Proofs

open scoped Classical

private theorem list_sum_ite_sub {α : Type} (L : List α) (P Q M : α → Prop) (g : α → ℝ) :
    (∀ R ∈ L, (if P R then g R else 0) - (if Q R then g R else 0) =
      if M R then g R else 0) →
    (L.map (fun R => if P R then g R else 0)).sum -
      (L.map (fun R => if Q R then g R else 0)).sum =
      (L.map (fun R => if M R then g R else 0)).sum := by
  induction L with
  | nil => intro _; simp
  | cons b L ih =>
    intro h
    have hb := h b (by simp)
    have ih' := ih (fun R hR => h R (by simp [hR]))
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem mixed_diff {a : ℕ}
    (c : SKSharp.ShortPanel 0 a) (R : SKSharp.ShortRoute 0)
    (K : SKSharp.ShortRoute 0 → Prop) (hK : ∀ R, K R ↔ c.live R ∧ c.allFree R)
    (g : SKSharp.ShortRoute 0 → ℝ) (hR : R ∈ c.rs) :
    (if c.live R then g R else 0) - (if K R then g R else 0) =
      if c.mixed R then g R else 0 := by
  have hKR := hK R
  by_cases h1 : c.live R <;> by_cases h2 : c.allFree R <;>
    simp [SKSharp.ShortPanel.mixed, h1, h2, hR, hKR]

public theorem MeanTable : SKSharp.Mean.TableStatement := by
  intro hL s n x f hCore a c ha
  obtain ⟨hBase, hPS, -, -, -⟩ := hCore
  obtain ⟨-, -, hae⟩ := hBase
  have ha2 : a ∈ Finset.Icc 2 4 := by
    rw [Finset.mem_Icc] at ha ⊢
    exact ⟨by omega, by omega⟩
  have ha34 : a = 3 ∨ a = 4 := by
    rw [Finset.mem_Icc] at ha
    omega
  filter_upwards [hae] with p hp
  have hdom := (hPS p hp.1).1.2.1
  obtain ⟨E1, E2⟩ := hL f c ha2 (SKSharp.Mean.chart p) hdom (fun _ => 1)
  have hfresh : f.meanFree a p =
      SKSharp.shortFreshTerm x.D f.ht.1 f.Q (SKSharp.Mean.chart p) (fun _ => 1) a := rfl
  have hentry : f.meanEntry p (if a = 3 then 6 else 7) =
      SKSharp.Heat.Sites.combTaylorTerm x.D f.ht.1 f.Q (none, false) (none, true)
        (fun _ => 1) (SKSharp.jointTree (SKSharp.Mean.chart p)) SKSharp.shortTiePool a := by
    rcases ha34 with rfl | rfl
    · simp only [↓reduceIte]
      rfl
    · have h43 : ((4:ℕ) = 3) = False := by norm_num
      simp only [h43, ↓reduceIte]
      show SKSharp.Heat.Sites.combHigherResponse x.D f.ht.1 f.Q (none, false) (none, true)
        (fun _ => 1) (SKSharp.jointTree (SKSharp.Mean.chart p)) SKSharp.shortTiePool 4 = _
      simp [SKSharp.Heat.Sites.combHigherResponse]
  show f.meanEntry p (if a = 3 then 6 else 7) - f.meanFree a p = SKSharp.Mean.table f c p
  rw [hentry, hfresh, E1, E2]
  unfold SKSharp.Mean.table SKSharp.ShortPanel.total
  rw [← mul_sub]
  congr 1
  exact list_sum_ite_sub c.rs c.live (fun R => c.live R ∧ c.allFree R) c.mixed
    (fun R => c.term f R (SKSharp.Mean.chart p) (fun _ => 1))
    (fun R hR => mixed_diff c R (fun R => c.live R ∧ c.allFree R) (fun _ => Iff.rfl)
      (fun R => c.term f R (SKSharp.Mean.chart p) (fun _ => 1)) hR)

end SKSharp.Short.Proofs
