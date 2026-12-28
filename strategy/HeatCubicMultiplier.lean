module
public import PlacementWeight

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical BigOperators

namespace SKSharp.Heat.Placement
noncomputable section

theorem Draw.coeff_move (w : CompactWeights) (σ τ : Times) (d : Draw)
    {ε : ℝ} (hε : 0≤ε) (hL : ∀ q,|w.left (σ q)-w.left (τ q)|≤ε)
    (hR : ∀ q,|w.right (σ q)-w.right (τ q)|≤ε) :
    |d.coeff w σ-d.coeff w τ|≤(1+(d.degree:ℝ))*ε := by
  cases d with
  | stay | birth =>
    simp only [coeff,degree,sub_self,abs_zero,Nat.cast_zero,add_zero,one_mul]
    exact hε
  | join p n =>
    simp only [coeff,degree]
    rw [show w.left (σ p)-(n:ℝ)*w.right (σ p)-(w.left (τ p)-(n:ℝ)*w.right (τ p))=
      (w.left (σ p)-w.left (τ p))-(n:ℝ)*(w.right (σ p)-w.right (τ p)) by ring]
    refine (abs_sub _ _).trans ?_
    have hn : |(n:ℝ)|=(n:ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [abs_mul (n:ℝ) (w.right (σ p)-w.right (τ p)),hn]
    exact (add_le_add (hL p) (mul_le_mul_of_nonneg_left (hR p) (Nat.cast_nonneg _))).trans_eq (by ring)

private theorem listProduct_abs {X : Type} (l : List X) (f : X→ℝ) {K : ℝ} (hK : 0≤K)
    (hF : ∀ x∈l,|f x|≤K) : |(l.map f).prod|≤K^l.length := by
  induction l with
  | nil => simp only [List.map_nil,List.prod_nil,abs_one,List.length_nil,pow_zero,le_rfl]
  | cons x l ih =>
    simp only [List.map_cons,List.prod_cons,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (hF x List.mem_cons_self) (ih fun y hy => hF y (List.mem_cons_of_mem _ hy)) (abs_nonneg _) hK

private theorem listProduct_move {X : Type} (l : List X) (f g : X → ℝ) {K E : ℝ}
    (hK : 1≤K) (hE : 0≤E) (hF : ∀ x∈l,|f x|≤K) (hG : ∀ x∈l,|g x|≤K)
    (h : ∀ x∈l,|f x-g x|≤E) : |(l.map f).prod-(l.map g).prod|≤l.length*E*K^l.length := by
  have hK₀ := zero_le_one.trans hK
  induction l with
  | nil => simp only [List.map_nil,List.prod_nil,sub_self,abs_zero,List.length_nil,Nat.cast_zero,zero_mul,le_rfl]
  | cons x l ih =>
    have hP := listProduct_abs l f hK₀ (fun y hy => hF y (List.mem_cons_of_mem _ hy))
    have hD := ih (fun y hy => hF y (List.mem_cons_of_mem _ hy))
      (fun y hy => hG y (List.mem_cons_of_mem _ hy)) (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.prod_cons]
    rw [show f x*(l.map f).prod-g x*(l.map g).prod=
      (f x-g x)*(l.map f).prod+g x*((l.map f).prod-(l.map g).prod) by ring]
    have hb : |(f x-g x)*(l.map f).prod|≤E*K^l.length := by
      rw [abs_mul]
      exact mul_le_mul (h x List.mem_cons_self) hP (abs_nonneg _) hE
    have hd : |g x*((l.map f).prod-(l.map g).prod)|≤K*(l.length*E*K^l.length) := by
      rw [abs_mul]
      exact mul_le_mul (hG x List.mem_cons_self) hD (abs_nonneg _) hK₀
    refine (abs_add_le _ _).trans ((add_le_add hb hd).trans ?_)
    have he : E * K^l.length≤K*(E*K^l.length) :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hK (by positivity))
    refine (add_le_add_left he _).trans_eq ?_
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pow_succ]
    ring

theorem route_multiplier_move {X : Type} (a : ClockLevel) (l : List (X×ClockLevel))
    (T : CompactTree X) (R : Route X) (h : R∈routes a l T)
    (w : CompactWeights) {A M ε : ℝ} (hw : w.Bounded A M) (hε : 0≤ε) (σ τ : Times)
    (hL : ∀ q,|w.left (σ q)-w.left (τ q)|≤ε) (hR : ∀ q,|w.right (σ q)-w.right (τ q)|≤ε) :
    let b : ℝ := 1+((T.size+2*l.length:ℕ):ℝ)
    |R.multiplier w σ-R.multiplier w τ|≤l.length*(b*ε)*(1+b*A)^l.length := by
  intro b
  obtain ⟨_,hl,hd⟩ := route_size h
  have hDeg (d : Draw) (hh : d∈R.draws) : 1+(d.degree:ℝ)≤b := by
    exact add_le_add_right (Nat.cast_le.mpr (hd d hh)) 1
  have hK : 1≤1+b*A := le_add_of_nonneg_right (mul_nonneg (by positivity) hw.b_nonneg)
  have hB (σ : Times) (d : Draw) (hh : d∈R.draws) : |d.coeff w σ|≤1+b*A := by
    rw [←Real.norm_eq_abs]
    exact (Draw.coeff_norm d hw σ).trans (add_le_add_right (mul_le_mul_of_nonneg_right (hDeg d hh) hw.b_nonneg) 1)
  unfold Route.multiplier
  rw [←hl]
  exact listProduct_move R.draws _ _ hK (mul_nonneg (by positivity) hε)
    (hB σ) (hB τ) (fun d hd => (Draw.coeff_move w σ τ d hε hL hR).trans (mul_le_mul_of_nonneg_right (hDeg d hd) hε))

end
end SKSharp.Heat.Placement
