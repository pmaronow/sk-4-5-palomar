module
public import SX.Lower.Statements.Start
public import Separation
public import LowerMarkList
public import LowerMarkMarginal
public import HeatLowerPairPrices
public import LowerSignedChain
public import ImageClock
public import ExactOrder

namespace SKSharp.Lower.Proofs

private theorem ineq_aux (r a : ℝ) (hr : 0 < r) (ha : 1 ≤ a) :
    100 * (r * a) ≤ 1024 * r * a ^ 2 / 10 := by
  have h0 : 0 ≤ r * a := mul_nonneg hr.le (by linarith)
  nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ a - 1)]

private theorem disp_le_shift (r : ℝ) (d : ℕ) (hr : 0 < r) :
    100 * SKSharp.LowerFork.width r d ≤ SKSharp.LowerFork.shift r d / 10 := by
  have ha : (1:ℝ) ≤ 2 ^ (16 * (d + 1) ^ 2) := one_le_pow₀ (by norm_num)
  unfold SKSharp.LowerFork.width SKSharp.LowerFork.shift
  rw [show 32 * (d + 1) ^ 2 = 16 * (d + 1) ^ 2 * 2 by ring, pow_mul (2:ℝ) (16 * (d + 1) ^ 2) 2]
  exact ineq_aux r _ hr ha

public theorem Support : SKSharp.Low.SupportStatement := by
  unfold SKSharp.Low.SupportStatement SKSharp.Low.DesignStatement
  intro hD P
  obtain ⟨k, hk, hDen⟩ := SKSharp.LowerFork.signed_free_lower_density P.hβ P.J
  have hfloor := SKSharp.LowerChain.scheduled_floor_eventually P.hβ hk P.J.start
  have hDes := hD P
  unfold SKSharp.Low.Along at hDes ⊢
  filter_upwards [hDes, Filter.eventually_ge_atTop (1:ℝ)] with b hb hb1
  filter_upwards [hb, hfloor] with n hn hfn
  intro X hXb hXn
  obtain ⟨hTil, -, -, -, hbuf, B, M, hDsg⟩ := hn X hXb hXn
  have hn0 : 0 < X.n := by have := X.hn; omega
  have hr : 0 < X.r := SKSharp.radius_pos hn0
  have hr1 : X.r ≤ 1 := SKSharp.radius_le hn0
  have hsfl : X.D.s ≤ k * P.J.a := by
    rw [X.hs, hXn, hXb]
    exact hfn b hb1
  have hden := hDen hDsg X.formula hsfl (a := P.J.a) (c := P.J.c) le_rfl P.J.width.le le_rfl
  intro x hx
  have hx' : x ∈ SKSharp.LowerFork.retainedRegion X.D P.J X.t X.L X.r P.η := hx
  obtain ⟨i, hi, hxi⟩ := SKSharp.LowerFork.retainedRegion_witness hx'
  have hbx : x ∈ Set.Icc (P.J.a + 2 * P.η) (P.J.c - 2 * P.η) :=
    SKSharp.LowerFork.retainedRegion_buffer hx'
  intro z hz
  have hshift : 2 * SKSharp.LowerFork.shift X.r X.d ≤ P.η := X.fit
  have hsep := SKSharp.LowerFork.retained_separation hTil X.ht.1 hr hr1 hbuf hi hxi X.d hshift
  have hm := hsep.2.2 z hz
  have hsp : 0 < SKSharp.LowerFork.shift X.r X.d := by
    unfold SKSharp.LowerFork.shift
    positivity
  have hdisp := disp_le_shift X.r X.d hr
  have hcl : |SKSharp.clock X.D X.D.profile z - z| ≤
      100 * SKSharp.LowerFork.width X.r X.d := by
    have hbl := SKSharp.blendRange X.D X.ht.1
    unfold SKSharp.clock
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hbl.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hbl.2.le).trans hm
  obtain ⟨hcl1, hcl2⟩ := abs_le.mp hcl
  have hc1 : P.J.c < 1 := lt_trans P.J.interior P.J.top.2
  have hz0 : z ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by linarith [hbx.1, hz.1, P.J.start], by linarith [hz.2, hbx.2, hshift, hsp, hc1]⟩
  have hq : (SKSharp.Path.level z : ℝ) = z :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hz0)
  have hsupp := SKSharp.Heat.CompactRow.support_of_free_density X.D (half_pos hk) hden
    (SKSharp.Path.level z)
    (by
      rw [hq]
      exact ⟨by linarith [hbx.1, hz.1, P.J.start, hsp, hshift],
        by linarith [hz.2, hbx.2, hshift, hsp, hc1]⟩)
  have hzI : z ∈ Set.Ioo P.J.a P.J.c :=
    ⟨by linarith [hbx.1, hz.1, hsp, hshift], by linarith [hz.2, hbx.2, hshift, hsp]⟩
  have hcI : SKSharp.clock X.D X.D.profile z ∈ Set.Ioo P.J.a P.J.c :=
    ⟨by linarith [hbx.1, hz.1, hcl1, hdisp, hshift, hsp],
      by linarith [hz.2, hbx.2, hcl2, hdisp, hshift, hsp]⟩
  exact ⟨hzI, hsupp, hcI⟩

end SKSharp.Lower.Proofs
