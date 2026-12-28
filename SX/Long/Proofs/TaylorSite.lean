module
public import SX.Long.Statements.TaylorRest

namespace SKSharp.Long.Proofs

open Filter Set
open SKSharp SKSharp.Long SKSharp.Long.Taylor
open Heat Heat.CompactRow Heat.MarkedNames Heat.Sites Cavity UpperFlank

private lemma args_mem (d : Row) (z : LongList) (hz : Strict d z) :
    (args d.D d.H z).1 ∈ jointDomain d.D 1 (· < ·) := by
  obtain ⟨h1, h2, h3, -, -⟩ := hz
  simp only [args, jointDomain, Set.mem_ofPred_eq]
  refine ⟨by simp [List.ofFn_succ, h1], ?_⟩
  intro p hp
  simp [List.ofFn_succ] at hp
  rcases hp with rfl | rfl
  · exact h3
  · exact h2

private noncomputable abbrev rowTerms (d : Row) (z : LongList) : Fin 8 → ℝ :=
  jointTerms d.D d.ht.1 (CompactRow.ofTrial d.D d.hm d.ht d.hc) SKSharp.Long.pool 3
    (args d.D d.H z).1 (args d.D d.H z).2

private lemma aux_bound (r X Rs1 Rs2 E Ef B S Sb Ein t N : ℝ)
    (hr : r = X - Rs1) (hX : X = Rs2 + E) (hs : Rs1 = Rs2)
    (hE : |E| ≤ Ef * S + Sb) (hEf : Ef ≤ B) (hS : 0 ≤ S)
    (hSb : Sb ≤ B * Ein) (hEin : Ein ≤ t / N) (hB0 : 0 ≤ B) (hB : B ≤ t)
    (hN : 0 < N) (ht0 : 0 ≤ t) : |r| ≤ t * (S + t / N) := by
  have hrE : r = E := by linarith
  have hN' : 0 ≤ t / N := div_nonneg ht0 hN.le
  have h1 : Ef * S ≤ B * S := mul_le_mul_of_nonneg_right hEf hS
  have h2 : B * Ein ≤ B * (t / N) := mul_le_mul_of_nonneg_left hEin hB0
  have h3 : B * (S + t / N) ≤ t * (S + t / N) :=
    mul_le_mul_of_nonneg_right hB (by linarith)
  have h5 : B * (S + t / N) = B * S + B * (t / N) := by ring
  have h4 : |E| ≤ B * (S + t / N) := by
    rw [h5]
    linarith
  rw [hrE]
  exact h4.trans h3

public theorem TaylorSite : SKSharp.Long.Taylor.SiteStatement := by
  unfold SKSharp.Long.Taylor.SiteStatement Across
  intro hStrict hGrowth β hβ _K _R _hR
  obtain ⟨C, hC⟩ := hGrowth β hβ 3 (by norm_num)
  have hB1 : (1:ℝ) ≤ (2:ℝ) ^ (C * (1 + 1) ^ 2) := one_le_pow₀ (by norm_num)
  refine ⟨(2:ℝ) ^ (C * (1 + 1) ^ 2), 0, hB1, le_rfl, Filter.Eventually.of_forall ?_⟩
  intro n d hdβ _hdK _hdR _hdN t htC hbase hcut
  rw [Real.rpow_zero, mul_one] at htC
  have hB0 : (0:ℝ) ≤ (2:ℝ) ^ (C * (1 + 1) ^ 2) := by positivity
  have hN : (0:ℝ) < (d.D.N : ℝ) := Nat.cast_pos.mpr d.D.positiveSize
  have ht0 : (0:ℝ) ≤ t := by linarith
  have hdB : d.D.β = β := d.hDB.trans hdβ
  intro z hz
  obtain ⟨-, -, hcast, hinv, hign, hsite⟩ := hcut z hz
  have hx := args_mem d z hz
  obtain ⟨hord, hocc, hlab, -, -, -, -, hX, hE⟩ :=
    hStrict d.D d.m d.hm d.size d.ht d.hc d.geo.mass 1 3 SKSharp.Long.pool (le_refl 3)
      (by simp [SKSharp.Long.pool]) (args d.D d.H z).1 hx
      (SKSharp.Long.Taylor.clip d z d.m) (SKSharp.Long.Taylor.clip d z (d.m + 1)) (args d.D d.H z).2 hcast hinv hign
  obtain ⟨-, -, hEf, hSB⟩ := hC d.D d.m d.hm d.size hdB d.ht d.hc 1 (args d.D d.H z).1
  have hT : ∀ i, d.term i z = rowTerms d z i := fun i =>
    congrFun (d.strict (args d.D d.H z).1 hx (args d.D d.H z).2) i
  have hs : ∑ i, d.term i z = ∑ i, rowTerms d z i := Finset.sum_congr rfl fun i _ => hT i
  have hr : d.rem z = jointExpect d.D d.ht.1 (jointTree (args d.D d.H z).1)
      (timesOverlap (args d.D d.H z).2 (none, false) (none, true)) - ∑ i, d.term i z := rfl
  have hT7 : d.term 7 z = 0 := by
    rw [hT 7]
    simp [rowTerms, jointTerms, combHigherResponse]
  have hSp : ∀ i, 0 ≤ singlePrice d.D d.Q (SKSharp.Long.Taylor.clip d z d.m) (oldTree d z) i 4 := by
    intro i
    obtain ⟨C0, hC0, hCb⟩ := finite_bound (fun w => |SKSharp.Long.Taylor.clip d z d.m w|)
    exact (d.Q).jointWeight_nonneg d.D.profile.val d.D.profile.property
      (fun q => hbase.noAtoms q) (fun w => |SKSharp.Long.Taylor.clip d z d.m w|) (fun w => abs_nonneg _) hC0 hCb
      {i} (singlePower i 4) (jointTree (args d.D d.H z).1) hlab hord hocc
  have hS : 0 ≤ singles d z := by
    unfold singles
    exact Finset.sum_nonneg fun i _ => hSp i
  have hsb := hSB _ (siteError_nonneg d.Q d.D.profile.val (SKSharp.Long.Taylor.clip d z d.m)
    (SKSharp.Long.Taylor.clip d z (d.m + 1)) (jointTree (args d.D d.H z).1))
  refine ⟨hT7, ?_⟩
  exact aux_bound _ _ _ _ _ _ _ _ _ _ _ _ hr hX hs hE hEf hS hsb hsite hB0 htC hN ht0

end SKSharp.Long.Proofs
