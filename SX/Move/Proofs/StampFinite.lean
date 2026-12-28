module
public import SX.Move.Statements.Stamps

namespace SKSharp.Move.Proofs

private theorem coord_expand {B : Type} [Fintype B] [DecidableEq B]
    (φ : (B → ℝ) → ℝ) (h : IsLinearMap ℝ φ) (G : B → ℝ) :
    φ G = ∑ b, G b * φ (fun j => if b = j then 1 else 0) := by
  let L : (B → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' φ h
  have hL : ∀ x : B → ℝ, L x = φ x := fun x => rfl
  rw [← hL G, LinearMap.pi_apply_eq_sum_univ L G]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [smul_eq_mul, hL]

public theorem StampFinite : SKSharp.MoveStampFiniteStatement := by
  classical
  intro Y B _ _ f hlin hcont
  have key : (fun z : Y × (B → ℝ) => f z.1 z.2) =
      fun z => ∑ b, z.2 b * f z.1 (fun j => if b = j then 1 else 0) := by
    funext z
    exact coord_expand (f z.1) (hlin z.1) z.2
  rw [key]
  exact continuous_finsetSum _ (fun b _ =>
    ((continuous_apply b).comp continuous_snd).mul
      ((hcont (fun j => if b = j then 1 else 0)).comp continuous_fst))

end SKSharp.Move.Proofs
