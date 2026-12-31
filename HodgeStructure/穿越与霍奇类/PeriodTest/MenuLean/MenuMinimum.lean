import MenuScore

/-! Compare every continuous surjective presentation to the synchronous
price, measuring the adaptive baseline on the whole attainable target. -/

open StructureCompetition Set Topology
noncomputable section
namespace PeriodMenu

variable {J H : Type} [NormedAddCommGroup H] [Fintype J] [Nonempty J]
    [TopologicalSpace J] [DiscreteTopology J]
    (a : J → unitInterval → H) (z : unitInterval → H)

def Lower (k : ℕ) (r : ℝ) : Prop :=
  ∀ (D : Type) [TopologicalSpace D] (q : D → J × unitInterval),
    Continuous q → Function.Surjective q →
    W_inf_target (out a ∘ q) (test a z) = W_inf_target (out a) (test a z) ∧
    (Nonempty (ConnectedComponents (robustLocus (out a ∘ q))) →
      r ≤ W_R (out a ∘ q) (test a z) k) ∧
    (Nonempty (ConnectedComponents (stableCore (out a ∘ q))) →
      r ≤ W_M (out a ∘ q) (test a z) k)

theorem minimum (ha : ∀ j, Continuous (a j)) (hz : Continuous z)
    (sep : ∀ t, Function.Injective fun j => a j t)
    {k : ℕ} (hk : 1 ≤ k) :
    W_R (out a) (test a z) k = width a z k ∧
    W_M (out a) (test a z) k = width a z k ∧
    Lower a z k (width a z k) := by
  have hm := stable_price a z ha hz sep hk
  refine ⟨robust_price a z ha hz sep hk,hm,?_⟩
  let p : J × unitInterval := (Classical.arbitrary J,0)
  let x : stableCore (out a) := ⟨p,by rw [stable_all a ha sep]; exact mem_univ _⟩
  have : Nonempty (ConnectedComponents (stableCore (out a))) :=
    ⟨ConnectedComponents.mk x⟩
  obtain ⟨lowerR,lowerM,-⟩ := theorem1_simultaneous_minimum (out a)
  intro D _ q hq hsur
  refine ⟨W_inf_target_comp (out a) hsur (test a z),?_,?_⟩
  · intro h
    rw [← hm]
    exact lowerR D q hq hsur (test_compact a ha z hz) (test_nonempty a z) k hk
  · intro h
    rw [← hm]
    exact lowerM D q hq hsur (test_compact a ha z hz) (test_nonempty a z) k hk

/-- A simultaneous conclusion at every positive menu size, with a
single-strategy separation from the full-output adaptive baseline. -/
def Prices (ε : ℝ) : Prop :=
  (∀ k, 1 ≤ k →
    W_R (out a) (test a z) k = width a z k ∧
    W_M (out a) (test a z) k = width a z k ∧ Lower a z k (width a z k)) ∧
  W_inf_R (out a) (test a z) = price a z Finset.univ Finset.univ_nonempty ∧
  W_inf_M (out a) (test a z) = price a z Finset.univ Finset.univ_nonempty ∧
  W_inf_target (out a) (test a z) ≤ ε ∧
  width a z 1 = 1 / 2 ∧
  W_R (out a) (test a z) 1 = 1 / 2 ∧
  W_M (out a) (test a z) 1 = 1 / 2 ∧
  Lower a z 1 (1/2)

section Circle
variable {ι : Type} [Fintype ι]
    (b : J → unitInterval → ι → UnitAddCircle) (x : unitInterval → ι → UnitAddCircle)

omit [TopologicalSpace J] [DiscreteTopology J] [Nonempty J] [Fintype J] in
theorem singleton_price (j : J) (hit : ∃ t, dist (x t) (b j t) = 1/2) :
    price b x {j} (Finset.singleton_nonempty _) = 1/2 := by
  simp only [price,Finset.inf'_singleton]
  have h : ∀ y ∈ range (fun t => dist (x t) (b j t)), y ≤ 1/2 := by
    rintro _ ⟨t,rfl⟩
    exact PeriodPath.diameter _ _
  apply le_antisymm (csSup_le (range_nonempty _) h)
  exact le_csSup ⟨1/2,h⟩ hit

omit [TopologicalSpace J] [DiscreteTopology J] [Fintype J] in
theorem fixed_price (hit : ∀ j, ∃ t, dist (x t) (b j t) = 1/2) :
    width b x 1 = 1/2 := by
  have eq : {r : ℝ | ∃ (T : Finset J) (hT : T.Nonempty), T.card ≤ 1 ∧
      r = price b x T hT} = {1/2} := by
    ext r
    constructor
    · rintro ⟨T,hT,hc,rfl⟩
      obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (le_antisymm hc (Finset.card_pos.mpr hT))
      exact singleton_price b x j (hit j)
    · rintro (rfl : r = 1/2)
      let j := Classical.arbitrary J
      exact ⟨{j},Finset.singleton_nonempty _,by simp,(singleton_price b x j (hit j)).symm⟩
  rw [width,eq,csInf_singleton]

theorem prices_of_hits (ha : ∀ j, Continuous (b j)) (hz : Continuous x)
    (sep : ∀ t, Function.Injective fun j => b j t)
    (hit : ∀ j, ∃ t, dist (x t) (b j t) = 1/2)
    {ε : ℝ} (cover : ∀ t, ∃ j, dist (x t) (b j t) ≤ ε) :
    Prices b x ε := by
  have eq := fixed_price b x hit
  have hm := minimum b x ha hz sep (le_refl 1)
  rw [eq] at hm
  have ha' := adaptive_equal b x ha sep
  exact ⟨fun _ hk => minimum b x ha hz sep hk,ha'.1,ha'.2,adaptive_bound b x cover,
    eq,hm⟩

theorem closed_paths (ha : ∀ j, Continuous (b j)) (hz : Continuous x)
    (sep : ∀ t, Function.Injective fun j => b j t)
    (loops : ∀ j, b j 1 = b j 0) (loop : x 1 = x 0)
    (lift : J → unitInterval → ι → ℝ)
    (hlift : ∀ j t i, ((lift j t i) : UnitAddCircle) = x t i - b j t i)
    (hc : ∀ j i, Continuous fun t => lift j t i)
    (hd : ∀ j, lift j 1 ≠ lift j 0)
    {ε : ℝ} (cover : ∀ t, ∃ j, dist (x t) (b j t) ≤ ε) :
    Prices b x ε := by
  refine prices_of_hits b x ha hz sep ?_ cover
  intro j
  exact PeriodPath.continuous_gap b ha sep (b j) (ha j) (fun _ => ⟨j,rfl⟩)
    (loops j) x loop lift hlift hc hd

end Circle
end PeriodMenu
