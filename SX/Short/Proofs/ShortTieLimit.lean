module
public import SX.Short.Statements.TiesTrace

namespace SKSharp.Short.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology
open SKSharp

private theorem tieAppend_list {j : ℕ} (x : JointTimes j) :
    List.ofFn (shortTieAppend x) = List.ofFn x.1 ++ [x.2] := by
  unfold shortTieAppend
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

private theorem tieAppend_mem {D : Trial} {j : ℕ} (x : JointTimes j)
    (hx : x ∈ jointDomain D j (· < ·)) :
    (shortTieAppend x, x.2) ∈ jointContinuation D j (· ≤ ·) := by
  have hx' : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport D := hx
  show (List.ofFn (shortTieAppend x)).Pairwise (· ≤ ·) ∧
      (∀ p ∈ List.ofFn (shortTieAppend x), p ∈ Ioo (0:Level) 1 ∩ freeSupport D) ∧
      shortTieAppend x (Fin.last j) ≤ x.2 ∧ x.2 < 1
  rw [tieAppend_list x]
  have hlt : x.2 < 1 := (hx'.2 x.2 (by simp)).1.2
  refine ⟨hx'.1.imp (fun h => h.le), hx'.2, ?_, hlt⟩
  simp [shortTieAppend]

public theorem ShortTieLimit : SKSharp.ShortTieLimitStatement := by
  unfold SKSharp.ShortTieLimitStatement
  intro d T j hcore x hx G _hG hT hmov
  unfold SKSharp.ShortTieSlopeAt
  intro W hW
  have hx' : (List.ofFn x.1 ++ [x.2]).Pairwise (· < ·) ∧
      ∀ p ∈ List.ofFn x.1 ++ [x.2], p ∈ Ioo (0:Level) 1 ∩ freeSupport d.D := hx
  have hlt : x.2 < 1 := (hx'.2 x.2 (by simp)).1.2
  have hp0 : (shortTieAppend x, x.2) ∈ jointContinuation d.D j (· ≤ ·) :=
    tieAppend_mem x hx
  have hgmem : ∀ v : Level, x.2 < v → v < 1 →
      ((shortTieAppend x, v), shortTieChild d.D G x.2 W) ∈
        jointContinuation d.D j (· ≤ ·) ×ˢ (univ : Set (JointTest (j+1) d.D.N)) := by
    intro v h1 h2
    exact ⟨(hmov W hW v h1 h2).1, mem_univ _⟩
  have hcw : Tendsto (T.slope (j+1))
      (𝓝[jointContinuation d.D j (· ≤ ·) ×ˢ (univ : Set (JointTest (j+1) d.D.N))]
        ((shortTieAppend x, x.2), shortTieChild d.D G x.2 W))
      (𝓝 (T.slope (j+1) ((shortTieAppend x, x.2), shortTieChild d.D G x.2 W))) :=
    hcore.slopeCont _ ⟨hp0, mem_univ _⟩
  have hg : Tendsto (fun v : Level => ((shortTieAppend x, v), shortTieChild d.D G x.2 W))
      (𝓝[>] x.2)
      (𝓝[jointContinuation d.D j (· ≤ ·) ×ˢ (univ : Set (JointTest (j+1) d.D.N))]
        ((shortTieAppend x, x.2), shortTieChild d.D G x.2 W)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (((continuous_const.prodMk continuous_id).prodMk continuous_const).tendsto
        x.2).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hlt] with v hv
      exact hgmem v hv.1 hv.2
  have hright : Tendsto (shortTieRight d x G) (𝓝[>] x.2)
      (𝓝 (W * T.slope (j+1) ((shortTieAppend x, x.2), shortTieChild d.D G x.2 W))) := by
    have hlim := ((hcw.comp hg).const_mul W)
    apply hlim.congr'
    filter_upwards [Ioo_mem_nhdsGT hlt] with v hv
    exact (hmov W hW v hv.1 hv.2).2.symm
  have : (𝓝[>] x.2).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, hlt⟩
  exact tendsto_nhds_unique hT hright

end SKSharp.Short.Proofs
