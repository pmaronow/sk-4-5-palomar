module
public import LowerChain

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper

namespace SKSharp.LowerChain
noncomputable section

theorem Geometry.prices {D : Trial} {u W G C K P m : ℝ}
    {d : Flank.Chain D W G} (F : Geometry d u C K)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hP : 0 ≤ P) (hm : 0 < m)
    (hM : m ≤ clockMass D.N D.β D.ρ*W^3) (n : ℕ)
    (hEnergy : ∀ i,
      MomentBound (Path.law D) (n+2) (Flank.mass D (d.l (i+1)) (d.r (i+1)))
        ((P/clockMass D.N D.β D.ρ)*2^i*d.sizeAt (n+2) (i+2))) :
    d.Prices n (64*(1+((n:ℝ)+2)^2)*K*C*P/m) := by
  let M := clockMass D.N D.β D.ρ
  have hW := d.active
  have hβ := D.positiveBeta
  have hρ := (d.frame 0).active
  have hn : 0 < (D.N:ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hM₀ : 0 < M := by unfold M clockMass fieldSpeed; positivity
  let A := 64*(1+((n:ℝ)+2)^2)*K*C*P
  have hA : 0 ≤ A := by positivity
  refine d.prices (K:=4*K/W) (H:=4*C/W) (E:=P/M)
    (div_nonneg hA hm.le) (fun i => (F.costK i).le) (fun i => (F.costH i).le) ?_ hEnergy
  have he : (1+((n:ℝ)+2)^2)*(4*((4*K/W)*((4*C/W)*(P/M)))) = A/(M*W^2) := by
    unfold A
    ring
  rw [he]
  change A/(M*W^2) ≤ (A/m)*W
  apply (div_le_iff₀ (mul_pos hM₀ (pow_pos hW 2))).mpr
  have hw : (A/m)*W*(M*W^2) = (A/m)*(M*W^3) := by ring
  rw [hw]
  exact (le_of_eq (div_mul_cancel₀ A hm.ne').symm).trans
    (mul_le_mul_of_nonneg_left hM (div_nonneg hA hm.le))

end
end SKSharp.LowerChain
