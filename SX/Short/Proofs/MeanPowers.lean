module
public import SX.Short.Statements.MeanHigh
import UNearMaskReceipts

namespace SKSharp.Short.Proofs

open MeasureTheory
open scoped Classical

private theorem replicaMoment_two_eq_variance (D : SKUpper.Trial) (hρ : 0 < D.ρ)
    (q : SKUpper.Level) :
    SKSharp.Path.replicaMoment D q 1 2 = SKSharp.replicaVariance D q := by
  unfold SKSharp.Path.replicaMoment
  rw [← SKSharp.replica_centered_second D hρ q]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [div_one, sq_abs]
  rfl

public theorem MeanPowers : SKSharp.Mean.PowersStatement := by
  intro s n x f a c R _hmix hgeo p hp σ hleg
  unfold SKSharp.Mean.geometry at hgeo
  obtain ⟨-, -, -, hall⟩ := hgeo
  obtain ⟨-, hlegal⟩ := hall p hp σ
  obtain ⟨hord, hlab, hsh⟩ := hlegal hleg
  dsimp only
  have hν : ∀ q, SKUpper.freeMeasure x.D {q} = 0 :=
    fun q => SKSharp.actualFree_atomless x.geometry.2.1 x.geometry.2.2.1 q
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  ·
    have hjr : j ∈ Finset.range a := (Finset.mem_sdiff.mp hj).1
    have hfree : SKSharp.Mean.slot R j ∉ R.freeSlots := fun hm =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hjr, hjr, hm⟩)
    obtain ⟨hns, hlev⟩ := hsh j hjr
    rw [ite_eq_right hfree] at hlev
    rw [SKSharp.Heat.Sites.fluctuationPower_read x.D f.hm f.size f.ht f.hc hν _ hord hlab hjr
      (by norm_num)]
    unfold SKSharp.Heat.Sites.productReplicaPower
    rw [ite_eq_right hns, hlev]
  ·
    have hc := Finset.mem_filter.mp hj
    have hjr : j ∈ Finset.range a := hc.1
    have hmem : SKSharp.Mean.slot R j ∈ R.freeSlots := hc.2.2
    obtain ⟨hns, hlev⟩ := hsh j hjr
    rw [ite_eq_left hmem] at hlev
    have key := SKSharp.Heat.Sites.fluctuationPower_read x.D f.hm f.size f.ht f.hc hν _ hord hlab
      hjr (by norm_num : (2:ℕ) ≠ 0)
    simp only [sq_abs] at key
    rw [key]
    unfold SKSharp.Heat.Sites.productReplicaPower
    rw [ite_eq_right hns, hlev]
    exact replicaMoment_two_eq_variance x.D f.ht.1 _

end SKSharp.Short.Proofs
