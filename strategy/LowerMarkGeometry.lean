module
public import LowerLocalMoments

@[expose] public section

open Set

namespace SKSharp.LowerChain
noncomputable section

theorem initial_admissible {r η x : ℝ} (hr : 0 < r) (hη : 2*r ≤ η) :
    r ≤ r ∧ |x-x|+2*r ≤ η ∧ |x-x|+2*r ≤ 4096*(r^2/r) := by
  exact ⟨le_rfl,by simpa only [sub_self,abs_zero,zero_add] using hη,initial_distance hr⟩

theorem stage_admissible {r η x u : ℝ} (hr : 0 < r) (j : ℕ)
    (hu : u ∈ Icc x (x+2*LowerFork.shift r j))
    (hη : 2*LowerFork.shift r j+2*LowerFork.width r j ≤ η) :
    let W := LowerFork.width r j
    r ≤ W ∧ |u-x|+2*W ≤ η ∧ |u-x|+2*W ≤ 4096*(W^2/r) := by
  refine ⟨stage_width_ge hr j,?_,stage_distance hr j hu⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
  linarith only [hη,hu.2]

end
end SKSharp.LowerChain
