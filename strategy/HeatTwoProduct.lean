module
public import HeatTwoActive
public import HeatTwoRaw

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory QuantitativePaper QuantitativeFollowup
open FourPapersCommon SKUpper
open scoped NNReal Topology Classical

namespace SKSharp.Heat.Sites
noncomputable section

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency true

variable {n : ℕ} (π : Equiv.Perm (Fin n))

open CompactShape Thermal Cavity MarkedNames SKSharp.Path
open CompactTree Spine SKSharp.Heat.Cubic SKSharp.Moving Placement

set_option maxHeartbeats 1350000
set_option backward.isDefEq.respectTransparency false

variable {O : Type} (D : Trial) {k : ℕ}
  {S : Spine (Name O)} {p p' : Level} {T : Fin k → CompactTree (Name O)} {i j : ℕ} {r s : Fin k}

abbrev physicalFork (S : Spine (Name O)) (p : Level) (T : Fin k → CompactTree (Name O)) :=
  S.plug (.fork p (indexedForest T))

def SideTest (D : Trial) (S : Spine (Name O)) (G : (O → Configuration D.N) → ℝ) : Prop :=
  ∀ u v : Name O → Configuration D.N, (∀ x∈S.labels, u x=v x) → G (old u)=G (old v)

theorem productMoment_active (ht : 0 < D.ρ) (hpp : p≤p')
    (ho : (physicalFork S p T).orderedForks) (ho' : (physicalFork S p' T).orderedForks)
    (hn : (physicalFork S p T).labels.Nodup)
    (G : (O → Configuration D.N) → ℝ) (hG : SideTest D S G)
    (hA : ∀ m∈({i,j}:Labels),markLeft m∈(physicalFork S p T).labels ∧
      markRight m∈(physicalFork S p T).labels)
    (hSame : ∀ m∈({i,j}:Labels),sitePairPayoff D (physicalFork S p T) m =
      sitePairPayoff D (physicalFork S p' T) m)
    (hc : Compatible T {i,j} markLeft markRight) (h : TwoUsed T markLeft markRight i j r s) :
    productMoment D ht G {i,j} (physicalFork S p' T) - productMoment D ht G {i,j} (physicalFork S p T) =
      twoValue D (sitePairPayoff D (physicalFork S p T)) (G ∘ old) S T markLeft markRight i j r s p p' := by
  have h₀ := physical_frame_order S p T ho
  have h₁ := physical_frame_order S p' T ho'
  have hclock (q : Level) (hq : q∈({p,p'} : Finset Level)) : (physicalFork S q T).forward 0 := by
    apply forward 0 _ ∘ Deletion.from_strict
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact ho
    · obtain rfl := Finset.mem_singleton.mp hq
      exact ho'
  have eij : @insert ℕ (Finset ℕ) (@Finset.instInsert ℕ (fun a b => Classical.propDecidable (a=b))) i {j}
      = ({i,j}:Finset ℕ) := by
    ext m
    simp
  let E := S.labels.toFinset
  have hG' (u v : Name O → Configuration D.N) (hu : ∀ z∈E,u z=v z) :
      (G ∘ old) u = (G ∘ old) v := hG u v (fun x hx => hu x (Multiset.mem_toFinset.mpr hx))
  have he := forkPairValue_active D ht S h₀.1 h₀.2.1 hpp T h₀.2.2 h₁.2.2 hn hclock i j markLeft
    markRight (sitePairPayoff D (physicalFork S p T)) (G ∘ old) E hG'
    (fun _ hz => Multiset.mem_toFinset.mp hz) (by rw [eij]; exact hA) (by rw [eij]; exact hc) h
  dsimp only at he
  rw [eij] at he
  refine Eq.trans ?_ he
  apply congrArg (· - productMoment D ht G {i,j} (physicalFork S p T))
  unfold productMoment forkPairValue
  congr 1
  funext z
  apply congrArg (G (old z)*·)
  refine Finset.prod_congr rfl fun m hm => ?_
  rw [hSame m hm]
  rfl

end
end SKSharp.Heat.Sites
