module
public import SX.Lower.Statements.Rows
public import SX.Lower.Assembly.Costs
@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites LowerFork

theorem slots_of_inputs (h : Inputs) : RowSlotsStatement := by
  intro P
  refine Along.mono (h.charts P) ?_
  intro X c s hs e x hx
  have hn := X.hn
  have ht := c.strict s ((Nat.sub_le _ _).trans hs) e x hx
  obtain ⟨hc,hi⟩ := c.cast s x
  obtain ⟨_,_,_,_,base,zero,tie,_⟩ := h.shared.expand.2.2.2.1 X.D (X.n-1)
    (by omega) (by rw [X.hN]; omega) X.ht X.hc X.mass _ 3 (Finset.range 4) le_rfl
    (by rw [Finset.card_range]) _ ht (X.atSize (X.n-1) s x) _ _ hc hi (c.ignore s x)
  refine ⟨base,?_,tie,?_⟩
  · rintro rfl
    exact zero (fun _ => rfl)
  · change combHigherResponse X.D X.ht.1 X.Q (none,false) (none,true) (X.test s x)
      (jointTree (X.times s e x)) (Finset.range 4) 3 = 0
    simp [combHigherResponse]

private theorem sum_eight (f : Fin 8 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, add_assoc]
  rfl

theorem Sample.total_eq {P} (X : Sample P) (s : History.Word) (e : Bool) (x : ℝ)
    (h : X.slot s 7 e x = 0) :
    X.total s e x = X.obs s e x - X.slot s 0 e x - X.slot s 1 e x - X.slot s 2 e x -
      blend X.D * X.width s * X.slope s e x := by
  unfold total quick prescribed mixed rest
  rw [sum_eight]
  unfold slot at h ⊢
  rw [h]
  ring

theorem row_width {P} (X : Sample P) (s : History.Word) :
    X.width (row s) = LowerFork.width X.r s.length := by
  cases s <;> simp [row,Sample.width]

theorem identities_of_parts (h : Inputs) (seed : SeedReadoutStatement)
    (sl : RowSlotsStatement) : IdentitiesStatement := by
  intro P
  refine Along.mono (Along.and (h.charts P) (Along.and (seed h P) (sl P))) ?_
  rintro X ⟨c,z,t⟩
  constructor
  · intro x hx
    obtain ⟨base,zero,tie,high⟩ := t [] (Nat.zero_le _) false x hx
    have one : X.Y [] false x = 1 := c.constant [] (by simp [depth]) false x hx
    obtain ⟨obs,err⟩ := z x hx
    rw [X.total_eq _ _ _ high,base,zero rfl,tie,one,mul_one,mul_one,obs,sub_self,
      mul_zero,sub_zero,sub_zero,← obs,err]
    rfl
  · intro s hs e x hx
    have hu : (row s).length ≤ X.d := by simp [row]; exact hs
    obtain ⟨base,_,tie,high⟩ := t (row s) hu e x hx
    have hy := c.constant (row s) ((Nat.sub_le _ _).trans hu) e x hx
    simp [row] at hy
    rw [X.total_eq _ _ _ high,base,tie,row_width]
    unfold Sample.balance History.balance Sample.left oneSpinGap
    change X.slot (row s) 1 e x + blend X.D * LowerFork.width X.r s.length *
      X.slope (row s) e x = _
    rw [show X.Y (row s) e x = 0 from hy]
    ring

end
end SKSharp.Low
