module
public import Mathlib

@[expose] public section

open Set Filter
open scoped Topology

namespace SKSharp.Heat

theorem optimize_young {x K A B : ℝ} (hK : 0≤K) (hA : 0≤A) (hB : 0≤B)
    (h : ∀ u>0, x ≤ K*((u/2)*A+(1/(2*u))*B)) :
    x ≤ K*(Real.sqrt A*Real.sqrt B) := by
  have h' (ε : ℝ) (hε : 0 < ε) : x ≤ K*(Real.sqrt (A+ε)*Real.sqrt (B+ε)) := by
    let s := Real.sqrt (A+ε)
    let t := Real.sqrt (B+ε)
    have hs : 0<s := Real.sqrt_pos.2 (by positivity)
    have ht : 0<t := Real.sqrt_pos.2 (by positivity)
    let u := t/s
    have hu : 0<u := div_pos ht hs
    have hL := h u hu
    have hs' : A+ε=s^2 := (Real.sq_sqrt (by positivity)).symm
    have ht' : B+ε=t^2 := (Real.sq_sqrt (by positivity)).symm
    calc
      _ ≤ K*((u/2)*A+(1/(2*u))*B) := hL
      _ ≤ K*((u/2)*(A+ε)+(1/(2*u))*(B+ε)) := by gcongr <;> linarith only [hε]
      _ = K*(s*t) := by rw [hs',ht']; unfold u; field_simp [hs.ne',ht.ne']; ring
  have l : NeBot (𝓝[>] (0:ℝ)) := nhdsGT_neBot 0
  have he : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε∈Ioi (0:ℝ) := self_mem_nhdsWithin
  have ht : Tendsto (fun ε : ℝ => K*(Real.sqrt (A+ε)*Real.sqrt (B+ε))) (𝓝[>] (0:ℝ))
      (𝓝 (K*(Real.sqrt A*Real.sqrt B))) := by
    have hc : Continuous (fun ε : ℝ => K*(Real.sqrt (A+ε)*Real.sqrt (B+ε))) :=
      ((Real.continuous_sqrt.comp (continuous_const.add continuous_id)).mul
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))).const_mul K
    simpa only [add_zero] using tendsto_nhdsWithin_of_tendsto_nhds (hc.continuousAt (x := 0).tendsto)
  exact ge_of_tendsto ht (he.mono fun ε hε => h' ε hε)

end SKSharp.Heat
