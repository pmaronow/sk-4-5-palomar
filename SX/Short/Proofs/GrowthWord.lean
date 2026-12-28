module
public import SX.Short.Statements.GrowthThermal

namespace SKSharp.Short.Proofs

private theorem card_order_le (e m c : ℕ) (hc : c ≤ m + 2) :
    2 * e * c ≤ 2 * (e + 1) * (m + 2) :=
  (Nat.mul_le_mul (le_refl (2 * e)) hc).trans (Nat.mul_le_mul (by omega) (le_refl (m + 2)))

private theorem card_le_stage (e m c : ℕ) (hc : c ≤ m + 2) :
    c ≤ 8 * (e + 1) * (m + 1) := by
  have h1 : 8 * (m + 1) ≤ 8 * (e + 1) * (m + 1) :=
    Nat.mul_le_mul (by omega) (le_refl (m + 1))
  have h2 : c ≤ 8 * (m + 1) := by omega
  exact le_trans h2 h1

private theorem le_of_two_mul_le' {a X : ℕ} (h : 2 * a ≤ X) : a ≤ X := by omega

private theorem enl_bound {price A M : ℝ} {n : ℕ} (hp : 0 ≤ price) (hA : 1 ≤ A) (hM : 0 < M)
    (hn : n ≤ 13) :
    price * A ^ n / M ≤ price * A ^ 13 / M :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA hn) hp) hM.le

private theorem growthWord_row {p : SKSharp.GrowthSetup} {N : ℕ} (R : SKSharp.GrowthRow p N)
    (j k : ℕ) (hk : p.P + p.P + 8 * (p.e + 1) + (1 + 8 * (p.e + 1)) + j ≤ k)
    (hBase : SKSharp.growthBase R j) (hU : SKSharp.growthUnary R j)
    (hPr : SKSharp.growthPair R j) : SKSharp.growthThermal R k := by
  obtain ⟨⟨hS, -⟩, ⟨hO, -⟩⟩ := hBase
  obtain ⟨hN2, hNeq, -, -, -, -, -, hA1, -, -, -, hMpos, -⟩ := hS
  obtain ⟨-, -, hOrd, -⟩ := hO
  have hN : 2 ≤ R.D.N := by rw [hNeq]; exact hN2
  have ht : 0 < R.D.ρ := by
    obtain ⟨h, -, -⟩ := R.pen
    exact h
  have hA0 : 0 ≤ R.A := zero_le_one.trans hA1
  have hWnn : 0 ≤ R.A ^ 13 / R.M := div_nonneg (pow_nonneg hA0 _) hMpos.le
  have hPrice0 : 0 ≤ Sides.price R.m j := (Sides.price_pos _ _).le
  have hB : 1 ≤ Sides.price R.m p.P := one_le_pow₀ (by norm_num)
  have hOrdJ : R.order ≤ 8 * (p.e + 1) * (R.m + 1) := le_of_two_mul_le' hOrd
  show SKSharp.ShortGrowthThermalAt R.D R.ζ R.χ R.x R.q R.m p.e p.P k
  intro O ι a ha s b hcard hb S f g pl tl hdist hF hSites
  obtain ⟨hJ1, hV1⟩ := hU a ha
  have hJ := hJ1.enlarge (enl_bound hPrice0 hA1 hMpos (by norm_num : (4:ℕ) ≤ 13))
  have hV := hV1.enlarge (enl_bound hPrice0 hA1 hMpos (by norm_num : (4:ℕ) ≤ 13))
  have hstage := SKSharp.Energy.wordPrice_stage_rate (d := R.m) (m := R.order) (c := s.card)
    (J := 8 * (p.e + 1)) (I := j) (B := p.P) (W := R.A ^ 13 / R.M) hWnn hOrdJ
    (card_le_stage p.e R.m s.card hcard)
  have hmono := SKSharp.Energy.price_mono_depth R.m hk
  have hPrice : ((Sides.price R.m p.P) ^ 2 * (2:ℝ) ^ R.order) *
      ((1 + (s.card : ℝ)) * (Sides.price R.m j * R.A ^ 13 / R.M)) ≤
        Sides.price R.m k * R.A ^ 13 / R.M := by
    calc ((Sides.price R.m p.P) ^ 2 * (2:ℝ) ^ R.order) *
          ((1 + (s.card : ℝ)) * (Sides.price R.m j * R.A ^ 13 / R.M))
        = ((Sides.price R.m p.P) ^ 2 * (2:ℝ) ^ R.order) *
          ((1 + (s.card : ℝ)) * (Sides.price R.m j * (R.A ^ 13 / R.M))) := by ring
      _ ≤ Sides.price R.m (p.P + p.P + 8 * (p.e + 1) + (1 + 8 * (p.e + 1)) + j) *
            (R.A ^ 13 / R.M) := hstage
      _ ≤ Sides.price R.m k * (R.A ^ 13 / R.M) := mul_le_mul_of_nonneg_right hmono hWnn
      _ = Sides.price R.m k * R.A ^ 13 / R.M := by ring
  exact SKSharp.Energy.wordThermalPrice_of_pairs R.D hN ht S pl tl (fun _ => R.W) f g hB
    (card_order_le p.e R.m s.card hcard) hF hSites hJ
    (fun i hi => (hPr a (b i) ha (hb i hi) (hdist i hi)).1)
    hV
    (fun i hi => (hPr a (b i) ha (hb i hi) (hdist i hi)).2.enlarge
      (enl_bound hPrice0 hA1 hMpos (by norm_num : (6:ℕ) ≤ 13)))
    hPrice

public theorem GrowthWord : SKSharp.GrowthWordStatement := by
  unfold SKSharp.GrowthWordStatement SKSharp.GrowthNext
  intro p j
  filter_upwards [Filter.eventually_ge_atTop
    (p.P + p.P + 8 * (p.e + 1) + (1 + 8 * (p.e + 1)) + j)] with k hk
  refine Filter.Eventually.of_forall (fun N R hR => ?_)
  obtain ⟨hBase, hU, hPr⟩ := hR
  exact growthWord_row R j k hk hBase hU hPr

end SKSharp.Short.Proofs
