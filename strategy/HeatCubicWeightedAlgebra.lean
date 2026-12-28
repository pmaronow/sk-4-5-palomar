module
public import HeatCubicHistory
public import HeatFarWeight

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical BigOperators Topology

namespace SKSharp.Heat.Sites
noncomputable section

open SKSharp.Thermal SKSharp.Path CompactShape CompactTree MarkedNames Spine Cavity

theorem local_cubic_AMGM {m : ℕ} (H : Fin m→ℝ) (X : ℕ→ℝ)
    (A : Finset ℕ) (hA : A.card=3) (j : ℕ) (hj : j∈A) {w : ℝ} (hw : 0<w) :
    |(∏ t,H t)*(∏ i∈A,X i)| ≤
      (w/2)*∑ i∈A.erase j,(|X j/w|^(m+1)*|X i|^2+∑ t,|H t|^(m+1)*|X i|^2) := by
  let u : Fin (m+1)→ℝ := Fin.cons (|X j/w|) (fun t => |H t|)
  have hu : ∀ t,0≤u t := Fin.cases (abs_nonneg _) (fun t => abs_nonneg _)
  have hP := prod_le_sum_powers (Finset.univ : Finset (Fin (m+1)))
    Finset.univ_nonempty (a := u) (fun t _ => hu t)
  simp only [Finset.card_univ,Fintype.card_fin,Fin.prod_univ_succ,Fin.sum_univ_succ] at hP
  change |X j/w| *(∏ t,|H t|) ≤ |X j/w|^(m+1)+∑ t,|H t|^(m+1) at hP
  have hn : (A.erase j).card=2 := by rw [Finset.card_erase_of_mem hj,hA]
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hn
  have hB : |X a| * |X b| ≤ (|X a|^2+|X b|^2)/2 := by
    nlinarith only [sq_nonneg (|X a|-|X b|)]
  rw [abs_mul,Finset.abs_prod,Finset.abs_prod,←Finset.mul_prod_erase A (fun i => |X i|) hj,he]
  have hab' : a∉({b}:Finset ℕ) := by simpa only [Finset.mem_singleton] using hab
  rw [Finset.prod_insert hab',Finset.prod_singleton,Finset.sum_insert hab',Finset.sum_singleton]
  have hW : |X j|=w*|X j/w| := by rw [abs_div,abs_of_pos hw,←mul_div_assoc,mul_comm w, mul_div_cancel_right₀ _ hw.ne']
  rw [hW,show (∏ t,|H t|)*(w*|X j/w| *(|X a| * |X b|))=
    w*((|X j/w| *∏ t,|H t|)*(|X a| * |X b|)) by ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hP hB (by positivity) (by positivity)) hw.le).trans_eq ?_
  simp only [←Finset.sum_mul]
  ring

end
end SKSharp.Heat.Sites
