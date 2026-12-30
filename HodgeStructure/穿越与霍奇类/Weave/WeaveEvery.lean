import WeaveBirth

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {C : Type*} [Fintype C]

abbrev Groups (C : Type*) := {s : Finset C // 1 < s.card}

def OrderRule (T : Finset C → ℕ) (N : ℤ) :=
  (∀ s, 0 < T s) ∧ (∀ s, s.card ≤ 1 → N < (T s:ℤ)) ∧
    ∀ x y, x ⊆ y → T y ≤ T x

omit [Fintype C] in
theorem monotoneTarget {T : Finset C → ℕ} {N D L : ℤ}
    (ht : OrderRule T N) (hd : 0 < D) (hl : L ≤ N*D) (s : Finset C) :
    (∃ b : Groups C, (b.val : Set C) ⊆ (s : Set C) ∧ D*(T b.val:ℤ) ≤ L)
      ↔ D*(T s:ℤ) ≤ L := by
  constructor
  · rintro ⟨b,hb,h⟩
    have hu : (T s:ℤ) ≤ (T b.val:ℤ) := by
      exact_mod_cast ht.2.2 b.val s (fun _ hx => hb hx)
    exact (mul_le_mul_of_nonneg_left hu hd.le).trans h
  · intro h
    have hs : 1 < s.card := by
      by_contra! he
      have hx := mul_lt_mul_of_pos_left (ht.2.1 s he) hd
      rw [mul_comm N] at hl
      exact hx.not_ge (h.trans hl)
    exact ⟨⟨s,hs⟩,Set.Subset.rfl,h⟩

theorem everyRule {T : Finset C → ℕ} {N : ℤ}
    (hN : 0 < N) (ht : OrderRule T N) :
    ∃ (n : Groups C → ℕ) (f : UnitSlots n → C) (d : UnitSlots n × Bool → ℤ)
        (D : ℤ), 0 < D ∧ (∀ i, 2 ≤ d i) ∧
        ∀ s : Finset C, ∀ L : ℤ, L ≤ N*D →
          (occurs d f (s : Set C) L ↔ D*(T s:ℤ) ≤ L) := by
  obtain ⟨n,f,d,D,h⟩ := calendar (e:=fun b : Groups C => b.val)
    hN (fun b => b.property) (fun b => T b.val) (fun b => ht.1 b.val)
  refine ⟨n,f,d,D,h.2.1,h.2.2.1,?_⟩
  intro s L hl
  exact (h.2.2.2 (s : Set C) L hl).trans (monotoneTarget ht h.2.1 hl s)

end
end FiniteHodge
