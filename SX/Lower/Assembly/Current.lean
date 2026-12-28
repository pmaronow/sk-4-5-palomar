module
public import SX.Lower.Statements.Current
public import SX.Lower.Assembly.Costs

@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites Heat.MarkedNames LowerFork

theorem currentSigned_of_inputs (h : Inputs) : CurrentSignedStatement := by
  intro P
  obtain ⟨B,hB⟩ := h.shared.errors.2.2.2.1 P.β P.hβ
  refine ⟨B, Along.mono (h.charts P) ?_⟩
  intro X c s hs e x hx
  have hu : depth s ≤ X.d := (Nat.sub_le _ _).trans hs
  have hn := X.hn
  have w := hB X.D (X.n-1) (by omega) (by rw [X.hN]; omega) X.hβ X.ht X.hc X.mass
    _ trivial (Finset.range 4) (by rw [Finset.card_range]; decide) (X.times s e x)
    (c.strict s hu e x hx) _ (c.ignore s x)
  dsimp only at w
  rw [mul_one] at w
  exact w

theorem Sample.inRegion {P} (X : Sample P) : ∀ᵐ x ∂X.χ, x ∈ X.region :=
  ae_restrict_mem (retainedRegion_measurable X.D P.J X.t X.L X.r P.η)

theorem current_of_parts (h : Inputs) (c : CurrentCurvatureStatement)
    (p : CurrentPrefixStatement) (t : CurrentTraceStatement) : CurrentStatement := by
  intro P
  obtain ⟨B,hB⟩ := currentSigned_of_inputs h P
  obtain ⟨G,hG⟩ := h.geo P
  obtain ⟨A,hA⟩ := c h P
  obtain ⟨D,hD⟩ := p h P
  obtain ⟨E,hE⟩ := t h B P
  refine ⟨1+(E+(A+D)), Along.mono (Along.and hG (Along.and (h.charts P) (Along.and hB
    (Along.and hA (Along.and hD hE))))) ?_⟩
  rintro X ⟨g,u,b,a,d,l⟩ s hs e
  let j := depth s
  let K := Sides.price j (A+D) * X.r^3
  have hr := X.rpos
  have hk : 0 ≤ K := mul_nonneg (Sides.price_pos _ _).le (by positivity)
  have := g.finite
  have maj : Moving.Majorant X.χ (fun _ => K) K := by
    refine ⟨_,integrable_const K,?_,Eventually.of_forall fun _ => ⟨hk,le_rfl⟩⟩
    rw [integral_const,smul_eq_mul]
    exact mul_le_of_le_one_left hk g.mass_le
  have bd := (l s hs e).2.add maj
  refine ⟨u.regular s ((Nat.sub_le _ _).trans hs) 5 e, le_trans ?_
    (twoRates j E (A+D) (pow_nonneg hr.le 3))⟩
  refine (bd.mono ?_).bound (Eventually.of_forall fun x => abs_nonneg (X.slot s 5 e x))
  filter_upwards [X.inRegion] with x hx
  have m : |X.coeff s e x * X.prefixSq s e x| ≤ K := by
    rw [abs_mul]
    refine (mul_le_mul (a s hs e x hx) (d s hs e x hx).2 (abs_nonneg _)
      (mul_nonneg (Sides.price_pos _ _).le hr.le)).trans_eq ?_
    unfold K j Sides.price
    rw [Nat.add_mul, pow_add]
    ring
  exact (abs_sub_abs_le_abs_sub _ _).trans (b s hs e x hx) |>
    fun y => (sub_le_iff_le_add.mp y).trans (add_le_add le_rfl m)

end
end SKSharp.Low
