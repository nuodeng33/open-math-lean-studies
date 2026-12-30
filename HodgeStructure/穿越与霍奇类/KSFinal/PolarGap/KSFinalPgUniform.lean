import KSFinalPgCompare

namespace KSFinal
namespace PolarGap

variable {g : ℕ}

variable {R : ℕ} {C : ℕ→ℕ→Prop} {W : ℕ→Marks→Prop}

theorem increase {i j : ℕ} (hi : i≤j) : limit R i≤limit R j := by
  have := Nat.mul_le_mul_left (2*R^2) hi
  unfold limit
  omega

theorem bounded (h : ∀ n,Comparison R (C n) (W n)) :
    (∃ B,∀ n,∃ b,C n b ∧ b≤B) ↔
    (∃ G,∀ n,∃ g,g∈widths (W n) ∧ g≤G) := by
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨43*B+41,?_⟩
    intro n
    obtain ⟨b,hb,hh⟩ := hB n
    exact ⟨_,(h n).left hb,by omega⟩
  rintro ⟨G,hG⟩
  refine ⟨limit R G,?_⟩
  intro n
  obtain ⟨g,hg,hh⟩ := hG n
  obtain ⟨b,hb,hc⟩ := (h n).right hg
  exact ⟨b,hb,hc.trans (increase hh)⟩

theorem long_runs (h : ∀ n,Comparison R (C n) (W n))
    (drift : ∀ B,∃ N,∀ n : ℕ,N≤n → ∀ m,C n m→B<m) (g : ℕ) :
    ∃ N,∀ n : ℕ,N≤n → ∀ M,W n M →
      ∃ t : ℤ,∀ u,t≤u→u≤t+g→∃ i : ℕ,0 < i ∧ i<42 ∧ M i (u-i) := by
  obtain ⟨N,hN⟩ := drift (limit R g)
  exact ⟨N,fun n hn _ hM => (h n).obstruction (hN n hn) hM⟩

theorem size_control (R g : ℕ) (hR : 0<R) :
    limit R g≤1935*(R^2*(1+g)) := by
  have hx : R≤R^2 := by simpa only [pow_two,one_mul] using Nat.mul_le_mul_right R (show 1≤R from hR)
  have hh := Nat.zero_le (R^2*g)
  unfold limit
  nlinarith

end PolarGap
end KSFinal
