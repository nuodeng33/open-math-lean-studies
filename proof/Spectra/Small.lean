module

public import Spectra.Extension
public import Connections.GeneralChain
public import RealDegrees.D15
public import RealDegrees.D16
public import RealDegrees.D17

/-! All the small degrees can be treated individually without any monotonicity assumption on the degree. -/
@[expose] public section

namespace MultiplicationBudget.Spectra
open Polynomial

theorem fourfold (d : ℕ) (hd : 0 < d) : Universal (d+1) (4*d) :=
  GeneralChain.four_times hd

theorem through_twenty {r : ℕ} (hr : r ≤ 20) : Universal 6 r := by
  have h1 : Universal 0 1 := initial le_rfl
  have h2 : Universal 1 2 := h1.one_more
  have h4 : Universal 2 4 := fourfold 1 (by decide)
  have h6 : Universal 3 6 := h4.two_more
  have h8 : Universal 3 8 := fourfold 2 (by decide)
  have h10 : Universal 4 10 := h8.two_more
  have h12 : Universal 4 12 := fourfold 3 (by decide)
  have h17 : Universal 5 17 := RealDegrees.D17.universal
  interval_cases r
  · exact (initial (by decide : 0 ≤ 1)).mono (by decide)
  · exact h1.mono (by decide)
  · exact h2.mono (by decide)
  · exact h2.one_more.mono (by decide)
  · exact h4.mono (by decide)
  · exact h4.one_more.mono (by decide)
  · exact h6.mono (by decide)
  · exact h6.one_more.mono (by decide)
  · exact h8.mono (by decide)
  · exact h8.one_more.mono (by decide)
  · exact h10.mono (by decide)
  · exact h10.one_more.mono (by decide)
  · exact h12.mono (by decide)
  · exact h12.one_more.mono (by decide)
  · exact h12.two_more.mono (by decide)
  · exact (show Universal 5 15 from RealDegrees.D15.universal).mono (by decide)
  · exact (show Universal 5 16 from RealDegrees.D16.universal).mono (by decide)
  · exact h17.mono (by decide)
  · exact h17.one_more
  · exact h17.two_more
  · exact fourfold 5 (by decide)

theorem minimum_of_universal {m r : ℕ} (hu : Universal m r)
    (hl : ∀ p : ℝ[X], p.natDegree = r → ∀ k, Computes (inputs ℝ) k p → m ≤ k)
    (p : ℝ[X]) (hp : p.natDegree = r) :
    IsLeast {k | Computes (inputs ℝ) k p} m :=
  ⟨hu p hp,fun k hk => hl p hp k hk⟩

theorem thirty : Universal 6 30 := six_products_cover_degree_thirty

theorem minimum_30 (p : ℝ[X]) (hp : p.natDegree = 30) :
    IsLeast {k | Computes (inputs ℝ) k p} 6 :=
  minimum_of_universal thirty (fun q hq => (minimal_cost_degree_thirty q hq).2) p hp

theorem minimum_31 (p : ℝ[X]) (hp : p.natDegree = 31) :
    IsLeast {k | Computes (inputs ℝ) k p} 7 :=
  minimum_of_universal thirty.one_more (fun q hq => (minimal_cost_degree_thirty_one q hq).2) p hp

theorem thirty_two : Universal 7 32 := thirty.two_more

end MultiplicationBudget.Spectra
