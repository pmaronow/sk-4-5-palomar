module
public import HeatFarWeight

@[expose] public section

open Set Filter MeasureTheory Multiset SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Heat.Spine
noncomputable section

open SKSharp.Thermal SKSharp.Path SKSharp.Moving CompactShape CompactTree

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {Z X : Type} [MeasurableSpace Z] {χ : Measure Z} [IsFiniteMeasure χ]
  {D : Trial} {t : Z → Level} {b : Budget} {u : ℝ}

variable {a c x y : X} {T : CompactTree X} {n : ℕ} {q : Level}

structure PairNames (T : CompactTree X) (a c x y : X) : Prop where
  distinct : FourDistinct a c x y
  nodup : T.labels.Nodup
  left : a∈T.labels
  right : c∈T.labels
  first : x∈T.labels
  second : y∈T.labels
  localPair : ¬T.shareLeaf a c
  charged : ¬T.shareLeaf x y

theorem weightedPair_local
    (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (h : PairNames T a c x y) (ho : T.orderedForks) (w : ℝ) (m j : ℕ)
    {t : Level} (ht : T.sharedLevel a c=t) (hq : T.sharedLevel x y=q) :
    weightedPair D hρ.1 w m j a c x y t T ≤
      Real.sqrt (replicaMoment D t w (2*m))*Real.sqrt (replicaMoment D q 1 (2*j)) := by
  let M : Finset X := {x,y,a,c}
  have ha : a∈M := by simp [M]
  have hc : c∈M := by simp [M]
  have hx : x∈M := by simp [M]
  have hy : y∈M := by simp [M]
  rw [weightedPair_named D hρ.1 w m j t T ho ha hc hx hy,hq]
  have hH := namedTrialEndpoint_twoPair_holder D hn hN hρ clock hν T ho h.nodup
    h.distinct.ab h.distinct.xy h.left h.right h.first h.second h.localPair h.charged
    M ha hc hx hy (localPower D t w m) (localPower D q 1 j)
  have hread (s : Level) (l : ℝ) (k : ℕ) :
      (∫ ω, (localPower D s l k ω.2)^2 ∂replicaLaw D s)=replicaMoment D s l (2*k) := by
    unfold localPower replicaMoment
    simp only [←pow_mul,Nat.mul_comm k 2]
  rw [ht,hq,hread,hread] at hH
  exact hH

theorem weightedPair_far
    (D : Trial) (hn : 0<n) (hN : D.N=n+1) (hρ : D.ρ∈Ioo (0:ℝ) 1)
    (clock : WeakClock D) (hν : ∀ q, freeMeasure D {q}=0)
    (h : PairNames T a c x y) (ho : T.orderedForks) (w : ℝ) (m j : ℕ)
    {t : Level} (ht : T.sharedLevel a c=t) (hq : T.sharedLevel x y=q) (hne : t≠q) :
    ∃ v : Option Level, (∀ s∈v, s∈T.forkNodes) ∧
      weightedPair D hρ.1 w m j a c x y t T = optionalMoment D hρ.1 w m j t q v := by
  have hD : 2≤D.N := by rw [hN]; omega
  have hnd : (x ::ₘ y ::ₘ a ::ₘ c ::ₘ 0).Nodup := by
    simp [h.distinct.ab,h.distinct.xy,h.distinct.ax.symm,h.distinct.ay.symm,h.distinct.bx.symm,h.distinct.by'.symm]
  let M : Finset X := ⟨_,hnd⟩
  have ha : a∈M := by simp [M]
  have hc : c∈M := by simp [M]
  have hx : x∈M := by simp [M]
  have hy : y∈M := by simp [M]
  have hsub (z) (hz : z∈M) : z∈T.labels := by
    simp only [M,Finset.mem_mk,mem_cons,notMem_zero,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact h.first
    · exact h.second
    · exact h.left
    · exact h.right
  obtain ⟨U,hU,hL,hO,hR,hS⟩ := trim_selected ho h.nodup M ⟨a,ha⟩ hsub
  have hC (z) (hz : z∈M) : T.labels.count z=1 := count_eq_one_of_mem h.nodup (hsub z hz)
  have hnd' : U.labels.Nodup := by rw [hL]; exact M.nodup
  have hC' (z) (hz : z∈M) : U.labels.count z=1 := count_eq_one_of_mem hnd' (hL.symm ▸ (show z∈M.val from hz))
  let Q := CompactRow.ofTrial D hn hρ clock
  have hP {i k} (hi : i∈M) (hk : k∈M) := Q.trimmed_pair_geometry D.profile.val D.profile.property hν
    (fun z => z∈M) T U ho hi hk (hC _ hi) (hC _ hk) hU
  have ha' := hP ha hc
  have hx' := hP hx hy
  have hu := ha'.2.symm.trans ht
  have hv := hx'.2.symm.trans hq
  have hne' : U.sharedLevel a c≠U.sharedLevel x y := by rwa [hu,hv]
  obtain ⟨v,hv',hV⟩ := farPair_readout D hD hρ.1 U hR (Sites.forward _ U (Deletion.from_strict hO)) hnd'
    (show U.labels=x ::ₘ y ::ₘ a ::ₘ c ::ₘ 0 from hL)
    (mt ha'.1.mpr h.localPair) (mt hx'.1.mpr h.charged) hne' w m j M ha hc hx hy hC'
  rw [hu,hv,←optionalMoment_integral D hD hρ.1] at hV
  refine ⟨v,fun s hs => hS (hv' s hs),?_⟩
  rw [weightedPair_named D hρ.1 w m j t T ho ha hc hx hy,hq,
    trialNamedEndpoint_trim D hn hN hρ clock hν M _ T U ho hC hU]
  exact hV

end
end SKSharp.Heat.Spine
