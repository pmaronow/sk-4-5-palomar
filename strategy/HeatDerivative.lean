module
public import HeatClock

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Classical Topology

namespace SKSharp.Heat.Clock
noncomputable section

open FourPapersCommon Signed

variable {S I : Type*} {X : Type} [Fintype S] [Fintype I] [Nonempty S]
variable {d : Cascade S I X} (c : Clock d)

abbrev childMoment (n : ℕ) (q : ℝ) (H : FiniteStateField S) (A : Tree X n) : ℝ :=
  average (c.edge n q) ((c.atTime q).value n (d.mass n) A) H

private theorem pull_average (n : ℕ) (u : ℝ) (hu : n = 0 → u = 1)
    {L : SumFn (Tree X n)} (hL : FiniteSum L) (q : ℝ)
    (E : FiniteStateGaussianInput I →L[ℝ] FiniteStateField S) (H : FiniteStateField S) :
    average E (fun Y => L (fun A => (c.atTime q).value n u A Y)) H =
      L (fun A => average E ((c.atTime q).value n u A) H) :=
  (hL.integral (fun z A => (c.atTime q).value n u A (H+E z)) (fun A =>
    integrable_average E ((c.atTime q).potential_lipschitz n) ((c.atTime q).value_control n u A hu).1
      ((c.atTime q).value_control n u A hu).2 H)).2

private theorem amplify {x B C R : ℝ} (hx : |x| ≤ B*Real.exp R) (hBC : B ≤ C) :
    |x| ≤ C*Real.exp R := hx.trans (mul_le_mul_of_nonneg_right hBC (Real.exp_nonneg _))

theorem childMoment_derivative (n : ℕ) (A : Tree X n) (H : FiniteStateField S)
    (hprev : ∀ q ∈ c.domain, ∀ Y, HasDerivAt
       (fun t => (c.atTime t).value n (d.mass n) A Y)
       (c.pairDerivative n (d.mass n) A (fun B => (c.atTime q).value n (d.mass n) B Y)) q)
    {q : ℝ} (hq : q ∈ c.domain) :
    HasDerivAt (fun t => c.childMoment n t H A)
      (c.edgeDerivative n A (c.childMoment n q H)) q := by
  let v := d.mass n
  have hv : n=0 → v=1 := fun h => by rw [show v=d.mass n from rfl,h,d.mass_one]
  let J := c.schedule.value d n v
  let F (p : ℝ × FiniteStateField S) := J A p
  let G (p : ℝ × FiniteStateField S) := c.pairDerivative n v A (fun B => J B p)
  let D (i : I) (p : ℝ × FiniteStateField S) := choose d.mass (c.left i) n v A (fun B => J B p)
  let D₂ (i : I) (p : ℝ × FiniteStateField S) := many d.mass n v [c.left i,c.right i] A (fun B => J B p)
  have hF : ContinuousOn F (c.domain ×ˢ univ) := c.schedule.value_continuous d n v A hv
  obtain ⟨BF,hBF,hFb⟩ := c.schedule.value_growth d n v A hv
  obtain ⟨hG,BG,hBG,hGb⟩ := c.schedule.sum_control d n v hv (c.pairDerivative_finite n v A)
  have hD (i : I) := c.schedule.sum_control d n v hv (finite_choose d.mass (c.left i) n v A)
  have hD₂ (i : I) := c.schedule.sum_control d n v hv (finite_many_pair d.mass (c.left i) (c.right i) n v A)
  choose BD hBD hDb using fun i => (hD i).2
  choose BD₂ hBD₂ hD₂b using fun i => (hD₂ i).2
  let B := BF+BG+∑ i, (BD i+BD₂ i)
  have hs : 0 ≤ ∑ i, (BD i+BD₂ i) := Finset.sum_nonneg (fun i _ => add_nonneg (hBD i) (hBD₂ i))
  have hB : 0 ≤ B := add_nonneg (add_nonneg hBF hBG) hs
  have hBF' : BF ≤ B := by dsimp only [B]; linarith
  have hBG' : BG ≤ B := by dsimp only [B]; linarith
  have hsum (i : I) : BD i+BD₂ i ≤ ∑ j, (BD j+BD₂ j) :=
    Finset.single_le_sum (fun j _ => add_nonneg (hBD j) (hBD₂ j)) (Finset.mem_univ i)
  have hBD' (i : I) : BD i ≤ B := by dsimp only [B]; linarith only [hBF,hBG,hBD₂ i,hsum i]
  have hBD₂' (i : I) : BD₂ i ≤ B := by dsimp only [B]; linarith only [hBF,hBG,hBD i,hsum i]
  have hline (i : I) (t : ℝ) (_ : t ∈ c.domain) (Y : FiniteStateField S) (r : ℝ) :
      HasDerivAt (fun s : ℝ => F (t,Y+s • d.feature (c.left i)))
        (D i (t,Y+r • d.feature (c.left i))) r := (c.atTime t).shift n v A hv (c.left i) Y r
  have hline₂ (i : I) (Y : FiniteStateField S) (r : ℝ) :
      HasDerivAt (fun s : ℝ => D i (q,Y+s • d.feature (c.left i)))
        (D₂ i (q,Y+r • d.feature (c.left i))) r := by
    have h := (c.atTime q).shift_oneMark n v (c.left i) (c.right i) A hv Y r
    rw [show (c.atTime q).feature (c.right i) = d.feature (c.left i) from (c.feature_eq i).symm] at h
    exact h
  have hd := moving_average_heat (fun i => d.feature (c.left i)) (c.amp n) (c.derivative n) (c.rate n)
    c.isOpen (c.hasDeriv n) (c.derivative_continuous n) F G D (fun i Y => D₂ i (q,Y))
    hF hG (fun i => (hD i).1) (fun i => continuous_member (hD₂ i).1 hq) B |v| hB (abs_nonneg _)
    (fun t ht Y => amplify (hFb t ht Y) hBF') (fun t ht Y => amplify (hGb t ht Y) hBG')
    (fun i t ht Y => amplify (hDb i t ht Y) (hBD' i)) (fun i Y => amplify (hD₂b i q hq Y) (hBD₂' i))
    hprev hline H hq hline₂ (fun i => c.variance_rate n i q hq)
  refine hd.congr_deriv ?_
  change average (c.edge n q) (fun Y => G (q,Y)) H +
    ∑ i, c.halfRate i n*average (c.edge n q) (fun Y => D₂ i (q,Y)) H = _
  rw [c.edgeDerivative_split]
  congr 1
  · exact c.pull_average n v hv (c.pairDerivative_finite n v A) q (c.edge n q) H
  · apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact c.pull_average n v hv (finite_many_pair d.mass (c.left i) (c.right i) n v A) q (c.edge n q) H

private theorem rootPotential_derivative (n : ℕ) (H : FiniteStateField S) {q : ℝ}
    (h : HasDerivAt (fun t => c.childMoment n t H 0)
      (c.edgeDerivative n 0 (c.childMoment n q H)) q) :
    HasDerivAt (fun t => (c.atTime t).potential (n+1) H)
      (Real.exp (-d.mass n*(c.atTime q).potential (n+1) H) * c.blankDerivative n (c.childMoment n q H)) q := by
  let v := d.mass n
  have hv := d.mass_pos n
  have hv0 : n = 0 → v = 1 := fun h => by rw [show v=d.mass n from rfl,h,d.mass_one]
  let U (t : ℝ) := (c.atTime t).potential (n+1) H
  have hnorm (t : ℝ) : c.childMoment n t H 0 = Real.exp (v*U t) := by
    change average (c.edge n t) ((c.atTime t).value n v 0) H = _
    rw [show (c.atTime t).value n v 0 = fun y => Real.exp (v*(c.atTime t).potential n y) from
      funext fun y => (c.atTime t).value_empty n v y hv0]
    exact (c.atTime t).edge_normalizer n H
  have hne : c.childMoment n q H 0 ≠ 0 := (hnorm q).trans_ne (Real.exp_pos _).ne'
  rw [c.edgeDerivative_blank] at h
  have hk := (h.log hne).div_const v
  simp_rw [hnorm,Real.log_exp] at hk
  have hg : (fun t => v*U t/v) = U := funext fun t => mul_div_cancel_left₀ _ hv.ne'
  rw [hg] at hk
  apply hk.congr_deriv
  change v*c.blankDerivative n (c.childMoment n q H) / Real.exp (v*U q) / v =
    Real.exp (-v*U q)*c.blankDerivative n (c.childMoment n q H)
  rw [neg_mul, Real.exp_neg]
  field_simp [hv.ne',(Real.exp_pos (v*U q)).ne']
  exact mul_div_cancel_left₀ _ (show v ≠ 0 from hv.ne')

private theorem node_derivative_on {T : Type} {U : ℝ → ℝ} {E : ℝ → T → ℝ}
    {D : T → SumFn T} {K : SumFn T} {q v : ℝ} (hD : ∀ B, FiniteSum (D B)) (hK : FiniteSum K)
    (hU : HasDerivAt U (Real.exp (-v*U q) * K (E q)) q)
    (A : Multiset T) (hE : ∀ B ∈ A, HasDerivAt (fun t => E t B) (D B (E q)) q) (u : ℝ) :
    HasDerivAt (fun t => node (U t) (E t) v u A)
      (liftNode D K v A u (node (U q) (E q) v u)) q := by
  induction A using Multiset.induction_on generalizing u with
  | empty =>
    simp only [node_empty]
    change HasDerivAt _ (u * K (fun B => node (U q) (E q) v u (B ::ₘ 0))) _
    simp only [node_cons,node_empty]
    rw [show (fun B => E q B * Real.exp ((u-v)*U q)) =
      (fun B => Real.exp ((u-v)*U q)*E q B) by funext B; ring, hK.mul]
    convert (hU.const_mul u).exp using 1
    rw [show (u-v)*U q = u*U q + -v*U q by ring,Real.exp_add]
    ring
  | cons B A ih =>
    rw [lift_cons]
    simp only [node_cons]
    have hL := finite_lift D K v A (u-v) hD hK
    rw [hL.mul,show (fun C => E q C * node (U q) (E q) v (u-v) A) =
      (fun C => node (U q) (E q) v (u-v) A * E q C) by funext C; ring,(hD B).mul]
    convert (hE B (Multiset.mem_cons_self _ _)).mul
      (ih (fun C hC => hE C (Multiset.mem_cons_of_mem hC)) (u-v)) using 1
    ring

theorem value_derivative (n : ℕ) (u : ℝ) (A : Tree X n) (hA : c.available n A)
    (hu : n = 0 → u = 1) (H : FiniteStateField S) {q : ℝ} (hq : q ∈ c.domain) :
    HasDerivAt (fun t => (c.atTime t).value n u A H)
      (c.pairDerivative n u A (fun B => (c.atTime q).value n u B H)) q := by
  induction n generalizing u H q with
  | zero =>
    change HasDerivAt (fun _ : ℝ => d.value 0 u A H) _ q
    convert hasDerivAt_const q (d.value 0 u A H) using 1
    simp only [pairDerivative,pairRate,commonRate,weightedPair_const,zero_mul,Finset.sum_const_zero]
  | succ n ih =>
    let v := d.mass n
    have hv : n=0 → v=1 := fun h => by rw [show v=d.mass n from rfl,h,d.mass_one]
    let U (t : ℝ) := (c.atTime t).potential (n+1) H
    let E (t : ℝ) := c.childMoment n t H
    let D := c.edgeDerivative n
    let K := c.blankDerivative n
    have hE (B : Tree X n) (hB : c.available n B) : HasDerivAt (fun t => E t B) (D B (E q)) q :=
      c.childMoment_derivative n B H (fun t ht Y => ih v B hB hv Y ht) hq
    have hU : HasDerivAt U (Real.exp (-v*U q) * K (E q)) q :=
      c.rootPotential_derivative n H (hE 0 (c.available_blank n))
    rw [c.pairDerivative_lift n u A hA]
    exact node_derivative_on (c.edgeDerivative_finite n) (c.blankDerivative_finite n) hU
      A (fun B hB => hE B (c.available_child hA hB)) u

end
end SKSharp.Heat.Clock
