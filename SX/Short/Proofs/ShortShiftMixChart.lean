module
public import SX.Short.Statements.ShiftWindows

namespace SKSharp.Short.Proofs

private theorem change_mono {L : StieltjesFunction _} {B B' : ℝ} {a : _ → ℝ}
    (h : SKSharp.Moving.Change L B a) (hB : B ≤ B') : SKSharp.Moving.Change L B' a :=
  ⟨le_trans h.pos hB, fun x => (h.size x).trans hB,
    fun x y hxy => (h.inc x y hxy).trans
      (mul_le_mul_of_nonneg_right hB (sub_nonneg.2 (L.mono hxy)))⟩

private theorem price_mono (d : ℕ) {a k : ℕ} (hk : a ≤ k) :
    SKSharp.Sides.price d a ≤ SKSharp.Sides.price d k := by
  unfold SKSharp.Sides.price
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)

public theorem ShortShiftMixChart : SKSharp.ShortShiftMixChartStatement := by
  unfold SKSharp.ShortShiftMixChartStatement SKSharp.ShortThen
  intro Z _ s a
  rw [Filter.eventually_atTop]
  refine ⟨a, fun k hk => Filter.Eventually.of_forall (fun n x _ u _ f w _ hP => ?_)⟩
  obtain ⟨hL, hC⟩ := hP
  have hL' : u.Lines f w := hL
  have hC' : u.LineCoeff f w a := hC
  show u.MixedCharts f w k
  intro d R hreg e hmix
  obtain ⟨t, ht, hS⟩ := hL' d R hreg e hmix
  refine ⟨t, ht, SKSharp.Heat.Placement.SlotsAE.mono _ _ hS ?_⟩
  intro τ hτ
  obtain ⟨a', r, hz⟩ := hτ
  refine ⟨a', r, ?_⟩
  filter_upwards [hz, hC' d R hreg] with z hb hcz
  dsimp only [SKSharp.ShortRun.MixedChart]
  rcases hb with h0 | ⟨S, j, l, hsame, hcut, hopen, hgen⟩
  · exact Or.inl h0
  · obtain ⟨hcA, hcB, hlt⟩ := hcut
    obtain ⟨g0, hg0, hag⟩ := hcz τ t ht l r hlt hopen
    have hk' : SKSharp.Sides.price w.length a ≤ SKSharp.Sides.price w.length k :=
      price_mono w.length hk
    have hg := change_mono hg0 hk'
    obtain ⟨hP1, hP2⟩ := hsame
    exact Or.inr ⟨S, j, l, g0, hP1, hP2, hcA, hcB, hlt.le, hg, hgen g0 hg.measurable hag⟩

end SKSharp.Short.Proofs
