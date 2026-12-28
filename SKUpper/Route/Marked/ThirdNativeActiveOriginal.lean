module
public import SKUpper.Route.Marked.ThirdNativeFactorUpdate
public import SKUpper.Route.Marked.ThirdNativeTerminalState
public import SKUpper.MarkedAdapters.ActualMarkedHeatV4
public import SKUpper.Assemblies.III.RouteSingleForkSelectedBinding
public import SKUpper.Route.PricedProtectedSiteEndpoint
public import SKUpper.Assemblies.III.TaylorThirdNativeCellsV2

@[expose] public section
noncomputable section
open FourPapersCommon
open scoped Classical
namespace SKUpper.Route.MarkedHeat.ThirdNative

open Marked.NativeSchedule (AllGeometry history_arity_pos)

set_option backward.isDefEq.respectTransparency false

private theorem single_originalTag {p : Level} {H : HistoryTree 2}
    (shape : IsSingleForkOriginal p H.original) :
    ∀ e ∈ (some ((0,1) : EndPair 2)), pairMeet H.original e = p := by
  intro e he
  have ee : (0,1) = e := by simpa using he
  subst e
  obtain ⟨_,hg⟩ := shape
  rw [hg]
  rfl

private theorem protected_originalTag {p q : Level} {H : HistoryTree 4}
    (shape : IsProtectedOriginal p q H.original) :
    ∀ e ∈ (some ((0,1) : EndPair 4)), pairMeet H.original e = p := by
  intro e he
  have ee : (0,1) = e := by simpa using he
  subst e
  obtain ⟨_,hg⟩ := shape
  rw [hg]
  rfl

set_option maxHeartbeats 1200000 in

theorem activeSplitCorner_third_price_of_initial {D : Trial} {K : Constants D.β}
    {trial : TrialClass} (dom : sourceTestDomain D K trial)
    (tag : MarkedTest) (p q : Level) (original : activeOriginalDomain D tag p q)
    (color : Fin 3 → Fin 2) {C Δ v a : ℝ} (hC : 0 ≤ C)
    (hPrice : 0 ≤ cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a)
    (estimate : ∀ src : SourceChoices D, RealizedSourceChoices D src →
      ∀ X : List (FactorTests D p color),
        (∀ i, factorTally X i = 0) →
        (∀ (ranks : Fin 6 → ℝ) Y, Y ∈ X.map FactorTests.raw →
          NativeRankState D p q ranks ∅ 1 Y.history) →
        X.length ≤ 2 → (∀ Y ∈ X, Y.raw.arity ≤ 10) →
        |splitSourceJet src 1 true [color 0,color 1,color 2] (X.map FactorTests.raw)| ≤
          C * factorRate X * (cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a)) :
    |activeSplitCorner D tag p q [color 0,color 1,color 2] 1 true| ≤
      4 * C * taylorProtectedRate D tag *
        (cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a) := by
  obtain ⟨src₀,realized₀,_⟩ := Marked.realizedRankFamilyV4 D K trial dom
  have available : Nonempty (realizedChoices D) := ⟨⟨src₀,realized₀⟩⟩
  let src := (Classical.choice available).val
  have realized : RealizedSourceChoices D src := (Classical.choice available).property
  let geo : AllGeometry src := fun k H => (realized k H (history_arity_pos H)).1
  let price := cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a
  cases tag with
  | oneOriginal =>
    have hp : prescribedOriginal D p := original
    let packet := SKUpper.Route.singleForkScheduledChoice src geo ⟨p,hp.1⟩
    have selected : Nonempty (singleForkAppendsChoice D p) := ⟨packet⟩
    let H := (Classical.choice selected).val.base
    have shape : IsSingleForkOriginal p H.original := (Classical.choice selected).property.1
    let X := FactorTests.initial D p color H (by decide) (some (0,1)) (single_originalTag shape)
      (fun _ => 1) 1 zero_le_one (fun _ => by norm_num)
    have pay := estimate src realized [X]
      (by intro i; simp [factorTally,X,FactorTests.initial])
      (by
        intro ranks Y hY
        simp only [List.map_cons,List.map_nil,List.mem_singleton] at hY
        subst Y
        exact nativeRankState_single shape hp.1.1 hp.1.2)
      (by change 1 ≤ 2; decide)
      (by intro Y hY; simp only [List.mem_singleton] at hY; subst Y; change 2 ≤ 10; decide)
    simp only [activeSplitCorner,chooseSourceValue,dite_eq_left available,dite_eq_left selected,
      taylorProtectedRate,mul_one]
    change |splitSourceJet src 1 true [color 0,color 1,color 2] ([X].map FactorTests.raw)| ≤ 4*C*price
    refine pay.trans ?_
    change C * (1 * 1) * price ≤ 4 * C * price
    simp only [mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith only [hC]) hPrice
  | protectedPair =>
    have hpq : orderedOriginals D p q := original
    let packet := SKUpper.Route.scheduledProtectedEndpointPacket geo hpq
    have selected : Nonempty (protectedAppendsChoice D p q) := ⟨packet⟩
    let H := (Classical.choice selected).val.base
    have shape : IsProtectedOriginal p q H.original := (Classical.choice selected).property.1
    have base (ranks : Fin 6 → ℝ) : NativeRankState D p q ranks ∅ 1 H :=
      nativeRankState_protected shape hpq.1.1.1 hpq.2.1.1.1 hpq.1.1.2 hpq.2.1.1.2
    let F : SourceTest D 4 := fun σ => rawProtectedTest D q true (σ 2) (σ 3)
    let B := 2 * endpointWidth D.N
    have hB : 0 ≤ B := by unfold B endpointWidth; positivity
    have boundF : ∀ σ, |F σ| ≤ B := fun σ => rawProtectedTest_abs_le D q true (σ 2) (σ 3)
    let X := FactorTests.initial D p color H (by decide) (some (0,1)) (protected_originalTag shape)
      F B hB boundF
    let L := FactorTests.initial D p color H (by decide) (some (0,1)) (protected_originalTag shape)
      (fun _ => 1) 1 zero_le_one (fun _ => by norm_num)
    let R := FactorTests.initial D p color H (by decide) none (by simp) F B hB boundF
    have hX := estimate src realized [X]
      (by intro i; simp [factorTally,X,FactorTests.initial])
      (by
        intro ranks Y hY
        simp only [List.map_cons,List.map_nil,List.mem_singleton] at hY
        subst Y
        exact base ranks)
      (by change 1 ≤ 2; decide)
      (by intro Y hY; simp only [List.mem_singleton] at hY; subst Y; change 4 ≤ 10; decide)
    have hLR := estimate src realized [L,R]
      (by intro i; simp [factorTally,L,R,FactorTests.initial])
      (by
        intro ranks Y hY
        simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hY
        rcases hY with rfl | rfl <;> exact base ranks)
      (by change 2 ≤ 2; decide)
      (by
        intro Y hY
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hY
        rcases hY with rfl | rfl <;> change 4 ≤ 10 <;> decide)
    simp only [activeSplitCorner,chooseSourceValue,dite_eq_left available,dite_eq_left selected,
      taylorProtectedRate]
    change |splitSourceJet src 1 true [color 0,color 1,color 2] ([X].map FactorTests.raw) -
      splitSourceJet src 1 true [color 0,color 1,color 2] ([L,R].map FactorTests.raw)| ≤
        4*C*endpointWidth D.N*price
    refine (abs_sub _ _).trans ((add_le_add hX hLR).trans ?_)
    change C * (B * 1) * price + C * (1 * (B * 1)) * price ≤ 4 * C * endpointWidth D.N * price
    dsimp only [B]
    ring_nf
    exact le_rfl

end SKUpper.Route.MarkedHeat.ThirdNative
