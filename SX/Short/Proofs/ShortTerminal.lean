module
public import SX.Short.Statements.Rows
public import SX.Short.Proofs.ShortTieDomain

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter SKUpper History

private theorem tieGrowthOf (domain : SKSharp.ShortTieDomainStatement) :
    SKSharp.ShortTieGrowthStatement := by
  intro D m hm ht hc T ready j hj
  cases j with
  | zero => exact (lt_irrefl _ hj).elim
  | succ n =>
    obtain ⟨_,cont,_,_,scont,teq,strict,_,_⟩ := ready n
    obtain ⟨weak,strong⟩ := domain D n
    refine ⟨cont, fun x hx G => (teq x hx G).1,
      scont.mono (fun _ h => ⟨weak h.1,h.2⟩),?_⟩
    intro x hx G hG
    obtain ⟨h1,h2⟩ := strong x hx
    exact (strict x h1 h2 G hG 0 1 (by norm_num)).2

private theorem half_bound (d k0 k : ℕ) (hk : k0 + 1 ≤ k) :
    (2:ℝ)^(k0*(d+1+1)^2) ≤ (2:ℝ)^(k*(d+2)^2)/2 := by
  have hD : 1 ≤ (d+2)^2 := Nat.one_le_pow _ _ (by omega)
  have h2 : (k0+1)*(d+2)^2 ≤ k*(d+2)^2 := Nat.mul_le_mul_right ((d+2)^2) hk
  have hle : k0*(d+2)^2 + 1 ≤ k*(d+2)^2 := by nlinarith
  have h3 : (2:ℝ)^(k0*(d+2)^2+1) ≤ (2:ℝ)^(k*(d+2)^2) :=
    pow_le_pow_right₀ (by norm_num) hle
  rw [pow_succ] at h3
  show (2:ℝ)^(k0*(d+2)^2) ≤ (2:ℝ)^(k*(d+2)^2)/2
  linarith

private theorem wordBound {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z) (f : ShortFrame x) (k : ℕ)
    (hu : u.Valid) (w : Word) (hMk : u.Marks w)
    (hH : SKSharp.ShortGrowthHistoryAt x.D u.ζ u.χ u.o u.q w.length k) :
    Integrable (u.value f w) u.χ ∧
      SKSharp.UpperFlank.listAbs u.χ (u.value f w) ≤ SKSharp.Sides.price w.length k := by
  have hs : u.seed = 1 ∨ (u.seed = 2 ∧ u.clip = true) := by
    by_cases hm : u.mixed
    · exact Or.inr ⟨by simp [ShortRun.seed, hm], by simp [hu.shape.1 hm]⟩
    · exact Or.inl (by simp [ShortRun.seed, hm])
  have hs1 : 0 < u.seed := by
    rcases hs with h | ⟨h, -⟩ <;> omega
  have h0 : ∀ i : Fin (w.length + u.seed), i.val = 0 → u.offsets w i = none := by
    intro i hi
    have hlt : i.val < u.seed := by omega
    unfold ShortRun.offsets
    simp only [hlt, ↓reduceIte]
    simp [hi]
  have h2 : ∀ i : Fin (w.length + u.seed), u.seed = 2 → i.val = 1 →
      u.offsets w i = none ∨ u.offsets w i = some 0 := by
    intro i h2s hi
    have hlt : i.val < u.seed := by omega
    unfold ShortRun.offsets
    simp only [hlt, ↓reduceIte]
    by_cases hl : u.later <;> simp [hi, hl]
  have hdom := hMk.2.2.2.2.mono fun z hz => hz.1
  have key := hH u.seed u.clip false hs (u.offsets w) (u.last w) hMk.1 hMk.2.1 h0 h2 hdom
  have tg := tieGrowthOf ShortTieDomain x.D f.m f.hm f.ht f.hc f.T f.ready
    (w.length + u.seed) (by omega)
  have hres := (key f.m f.hm f.size f.ht f.hc).2.2.2 (fun p => f.T.slope (w.length + u.seed) p)
    tg.2.2.1 tg.2.2.2
  exact hres

public theorem ShortTerminal : SKSharp.ShortTerminalStatement := by
  intro hI hMarks Z _ s
  obtain ⟨k0, hfam⟩ := hI.growth hI.exp hI.err Z s.beta s.K s.B 0 0 s.top s.C s.Cw s.Q s.Cv
    s.interior s.c s.cw s.q s.cv
  unfold SKSharp.ShortBandFamily at hfam
  refine (Filter.eventually_ge_atTop (k0+1)).mono fun k hk => ?_
  filter_upwards [hfam] with n hn
  intro x _ u hu f
  obtain ⟨b, hb⟩ := hu.caps
  have := hu.finite
  have := hu.listFinite
  have hcap : x.D.ρ / hardStart x.D.N ≤ radius x.D.N ^ (-(7/20:ℝ)) := by
    show x.O.ρ / hardStart x.O.N ≤ radius x.O.N ^ (-(7/20:ℝ))
    conv_rhs => rw [x.time.1]
    exact x.cap
  have hout := hn x.ρ x.hρ x.ht x.O x.time x.ordinary x.μ x.penalty x.controls x.delta
    x.geometry.1 hcap x.poly x.i x.high x.band x.near x.U x.coarse x.geometry
  have key := hout u.ζ hb.sub u.χ u.o u.q hu.growth
  unfold ShortRun.Terminal
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · exact (wordBound u f k0 hu w (hMarks u hu w hw) ((key w.length hw).2)).1
  · have h1 := (wordBound u f k0 hu w (hMarks u hu w hw.le)
      ((key w.length hw.le).2)).2
    rw [hw] at h1
    unfold SKSharp.Sides.price at h1
    exact h1.trans (half_bound x.d k0 k hk)

end SKSharp.Short.Proofs
