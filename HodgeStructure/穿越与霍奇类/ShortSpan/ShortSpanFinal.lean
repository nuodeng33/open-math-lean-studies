import ShortSpanJoint

namespace ShortSpan

variable {I G : Type*} [Fintype I] [Group G]
    (ρ : G →* Equiv.Perm I) (a : I → ℤ)

def lattice (ρ : G →* Equiv.Perm I) (a : I → ℤ) (x : I → ℤ) :=
  ∀ g : G, ∑ i, a (ρ g i) * x i = 0

theorem locus (x : I → ℤ) : lift x ∈ full (orbit ρ a) ↔ lattice ρ a x := by
  rw [full_test]
  simp only [read, Int.cast_eq_zero]
  rfl

theorem cost_one {N : ℕ} {x : I → ℤ} (hb : limited (Fintype.card I * N) x) :
    ∑ i, |x i| ≤ ((Fintype.card I : ℤ) ^ 2 * (N : ℤ)) := by
  calc
    _ ≤ ∑ _ : I, ((Fintype.card I * N : ℕ) : ℤ) := Finset.sum_le_sum fun i _ => hb i
    _ = _ := by simp [sq, mul_assoc]

theorem integral_orbit [Fintype G] {D r N h : ℕ}
    (ha : ∀ i, |a i| ≤ (h : ℤ))
    (hd : 0 < D) (hsize : Fintype.card I ≤ r * D)
    (hc : (2 * Fintype.card I * h + 1)^r ≤ N)
    (hsmall : sees ρ a D N) :
    ∀ z, lattice ρ a z →
      z ∈ Submodule.span ℤ {x | lattice ρ a x ∧
        (∑ i, |x i|) ≤ (Fintype.card I : ℤ)^2 * (N : ℤ)} := by
  have hb : ∀ g, limited h (orbit ρ a g) := fun g i => ha (ρ g i)
  have hs := detected ρ a (small_gap hb hd hsize hc) hsmall
  intro z hz
  have h := saturated hs z ((locus ρ a z).mpr hz)
  refine Submodule.span_mono ?_ h
  intro x hx
  exact ⟨(locus ρ a x).mp hx.1, cost_one hx.2⟩

end ShortSpan
