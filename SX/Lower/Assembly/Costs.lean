module
public import SX.Lower.Statements.Costs
public import SX.Lower.Assembly.Start

@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section

variable {T : Type} [MeasurableSpace T] {μ : Measure T} {f g : T → ℝ} {K L : ℝ}

theorem Bill.weaken (h : Bill μ f K) (u : K ≤ L) : Bill μ f L := ⟨h.1,h.2.trans u⟩

theorem Bill.replace (h : Bill μ f K) (u : f =ᵐ[μ] g) : Bill μ g K := by
  refine ⟨h.1.congr u, le_trans (le_of_eq (integral_congr_ae ?_)) h.2⟩
  exact u.mono fun _ e => congrArg abs e.symm

theorem Bill.plus (h : Bill μ f K) (l : Bill μ g L) :
    Bill μ (fun x => f x + g x) (K+L) := by
  refine ⟨h.1.add l.1, le_trans ?_ (add_le_add h.2 l.2)⟩
  rw [← integral_add h.1.abs l.1.abs]
  exact integral_mono (h.1.add l.1).abs (h.1.abs.add l.1.abs) fun _ => abs_add_le _ _

theorem Bill.minus (h : Bill μ f K) (l : Bill μ g L) :
    Bill μ (fun x => f x - g x) (K+L) := by
  refine ⟨h.1.sub l.1, le_trans ?_ (add_le_add h.2 l.2)⟩
  rw [← integral_add h.1.abs l.1.abs]
  exact integral_mono (h.1.sub l.1).abs (h.1.abs.add l.1.abs) fun _ => abs_sub _ _

theorem Sample.rpos {P} (X : Sample P) : 0 < X.r :=
  radius_pos (by have := X.hn; omega)

theorem twoRates (j A B : ℕ) {u : ℝ} (h : 0 ≤ u) :
    Sides.price j A * u + Sides.price j B * u ≤ Sides.price j (1+(A+B)) * u := by
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right ((Sides.Small.paid j A).add (Sides.Small.paid j B)).2 h

abbrev Family := ∀ {P : Parameters}, Sample P → History.Word → Bool → ℝ → ℝ
def Fast (F : Family) : Prop := Uniform fun X C => X.Absolute (F X) C
def Change (F : Family) : Prop := Uniform fun X C => X.Difference (F X) C
def Oscillation (F : Family) : Prop := Uniform fun X C =>
  Bill X.square (Sample.delta (F X [] false)) (2^C*X.r^3)

variable {F H : Family}

theorem Fast.plus (a : Fast F) (b : Fast H) :
    Fast fun X s e x => F X s e x + H X s e x := by
  intro P
  obtain ⟨A,hA⟩ := a P
  obtain ⟨B,hB⟩ := b P
  refine ⟨1+(A+B), Along.mono (Along.and hA hB) ?_⟩
  intro X h s hs e
  exact ((h.1 s hs e).plus (h.2 s hs e)).weaken (twoRates _ _ _ (pow_nonneg X.rpos.le _))

theorem Fast.change (a : Fast F) : Change F := by
  intro P
  obtain ⟨A,hA⟩ := a P
  refine ⟨1+(A+A), Along.mono hA ?_⟩
  intro X h s hs
  have u : (row s).length ≤ X.d := by simp [row]; exact hs
  have v : depth (row s) = s.length := by simp [row,depth]
  have w := (h _ u true).minus (h _ u false)
  rw [v] at w
  exact w.weaken (twoRates _ _ _ (pow_nonneg X.rpos.le _))

theorem Fast.oscillation (a : Fast F) (g : GeometryStatement) (sq : SquareStatement) :
    Oscillation F := by
  intro P
  obtain ⟨A,hA⟩ := a P
  obtain ⟨G,hG⟩ := g P
  refine ⟨1+(A+A), Along.mono (Along.and hA hG) ?_⟩
  intro X h
  have w := (sq P X h.2.tiling).twice _ _ (h.1 [] (Nat.zero_le _) false)
  apply w.weaken
  simpa [depth,Sides.price] using twoRates 0 A A (pow_nonneg X.rpos.le 3)

theorem Change.plus (a : Change F) (b : Change H) :
    Change fun X s e x => F X s e x + H X s e x := by
  intro P
  obtain ⟨A,hA⟩ := a P
  obtain ⟨B,hB⟩ := b P
  refine ⟨1+(A+B), Along.mono (Along.and hA hB) ?_⟩
  intro X h s hs
  apply (((h.1 s hs).plus (h.2 s hs)).weaken
    (twoRates _ _ _ (pow_nonneg X.rpos.le _))).replace
  exact Eventually.of_forall fun x => by simp only [History.increment,Pi.sub_apply]; ring

theorem Oscillation.plus (a : Oscillation F) (b : Oscillation H) :
    Oscillation fun X s e x => F X s e x + H X s e x := by
  intro P
  obtain ⟨A,hA⟩ := a P
  obtain ⟨B,hB⟩ := b P
  refine ⟨1+(A+B), Along.mono (Along.and hA hB) ?_⟩
  intro X h
  apply ((h.1.plus h.2).weaken (show (2:ℝ)^A*X.r^3 + 2^B*X.r^3 ≤ 2^(1+(A+B))*X.r^3 by
    simpa [Sides.price] using twoRates 0 A B (pow_nonneg X.rpos.le 3))).replace
  exact Eventually.of_forall fun z => by unfold Sample.delta; ring

end
end SKSharp.Low
