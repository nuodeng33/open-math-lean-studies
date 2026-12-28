import TurnIntrinsic

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

open PowerSeries Block

variable {r m g n b N j : ℕ}

open StructureCompetition SupportChoice

theorem true_minimum (hr : 2 ≤ r) (hm : r ≤ m) (hn : r ≤ n+1) :
    (∃! x : Profile r, ClearsTrace m x (n+(m+1)) (n+2-r)) ∧
    ∀ (x : Profile r) c, ClearsTrace m x (n+(m+1)) c → n+2-r ≤ c := by
  simp only [clearsTrace_iff (show 1 ≤ m by omega)]
  obtain ⟨x,hx⟩ := floor_attained hr hm hn
  exact ⟨⟨x,hx,fun _ hy => floor_unique hr hm hn hy hx⟩,
    fun x _ h => floor_bound hr hm hn x h⟩

/-- No finite list can stay within r-2 units of the optimum forever. -/
theorem finite_price (hr : 2 ≤ r) (hm : r ≤ m) (T : Finset (Profile r)) :
    ∃ n₀, ∀ n ≥ n₀,
      (∃! x : Profile r, ClearsTrace m x (n+(m+1)) (n+2-r)) ∧
      (∀ (x : Profile r) c, ClearsTrace m x (n+(m+1)) c → n+2-r ≤ c) ∧
      ∀ x ∈ T, ClearsTrace m x (n+(m+1)) (n+1) ∧
        ∀ c, ClearsTrace m x (n+(m+1)) c → n+1 ≤ c := by
  obtain ⟨n₀,h₀⟩ := eventually_full hr hm T
  refine ⟨n₀+r,?_⟩
  intro n hn
  obtain ⟨hu,hb⟩ := true_minimum (n := n) hr hm (by omega)
  refine ⟨hu,hb,?_⟩
  simp only [clearsTrace_iff (show 1 ≤ m by omega)]
  exact h₀ n (by omega)

/-- Forty-two blocks in the designated model, with the two nonempty
families of components included explicitly. -/
theorem forty_two (b N j e : ℕ) (hb : 41 ≤ b) (he : e < 41)
    (hN : 0 < N) (hj : 0 < j) :
    Intrinsic (within (r := 42) 42 e b N) j (if N ≤ j*(e+1) then 0 else 1) ∧
    (Nonempty (ConnectedComponents (robustLocus
      (out (axes (within (r := 42) 42 e b N)))))) ∧
    (Nonempty (ConnectedComponents (stableCore
      (out (axes (within (r := 42) 42 e b N)))))) := by
  exact ⟨intrinsic_price (by decide) (by decide) (by omega) he hN hj,
    axes_components _⟩

end SpectralMenu
end
