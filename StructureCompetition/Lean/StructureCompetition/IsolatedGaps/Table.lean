module

public import StructureCompetition.IsolatedGaps.Payments

/-! Exhaustive table for the two adjoining products at degree fifty-six. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def ExitAt (j x y : ℕ) :=
  x ∈ insert j D₀ ∧ y ∈ insert j D₀ ∧ 0 < y ∧ y ≤ x ∧ x + y = 56

def HistoryAt (a b j x y : ℕ) :=
  (j = 52 ∧ a=32 ∧ b=20 ∧ x=52 ∧ y=4) ∨
  (j = 44 ∧ a=32 ∧ b=12 ∧ x=44 ∧ y=12) ∨
  (j = 36 ∧ a=32 ∧ b=4 ∧ x=36 ∧ y=20) ∨
  (j = 28 ∧ ((a=20 ∧ b=8) ∨ (a=20 ∧ b=12)) ∧ x=28 ∧ y=28) ∨
  (j = 24 ∧ ((a=12 ∧ b=12) ∨ (a=20 ∧ b=4) ∨ (a=20 ∧ b=12)) ∧ x=32 ∧ y=24)

variable {a b j x y : ℕ}

lemma entrance_bound (hi : Entrance a b j) (hn : a+b ≠ 64) : j ≤ 52 ∧ j ≠ 48 := by
  obtain ⟨ha,hb,_,_,_,hj,he⟩ := hi
  have test : ∀ a ∈ D₀, ∀ b ∈ D₀, a+b ≠ 64 → a+b ≤ 52 ∧ a+b ≠ 48 := by decide +kernel
  have := test a ha b hb hn
  rcases he with h|h
  · omega
  have hh : ∀ i ∈ D₀, i ≤ 32 := by decide +kernel
  have := hh _ h
  omega

lemma exits (ho : ExitAt j x y) (hb : j ≤ 52 ∧ j ≠ 48) :
    (j=52 ∧ x=52 ∧ y=4) ∨ (j=44 ∧ x=44 ∧ y=12) ∨ (j=36 ∧ x=36 ∧ y=20) ∨
    (j=28 ∧ x=28 ∧ y=28) ∨ (j=24 ∧ x=32 ∧ y=24) := by
  obtain ⟨hx,hy,hp,hl,he⟩ := ho
  rcases Finset.mem_insert.mp hx with hx|hx
  · rcases Finset.mem_insert.mp hy with hy|hy
    · exact .inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))
    rcases mem_first_rows.mp hy with h|h|h|h|h|h|h|h
    · exact False.elim (by omega)
    · exact .inr (.inr (.inl ⟨by omega,by omega,h⟩))
    · exact .inr (.inl ⟨by omega,by omega,h⟩)
    · exact False.elim (by omega)
    · exact .inl ⟨by omega,by omega,h⟩
    all_goals exact False.elim (by omega)
  have htop : ∀ i ∈ D₀, 28 ≤ i → i = 32 := by decide +kernel
  have heq := htop x hx (by omega)
  rcases Finset.mem_insert.mp hy with hy|hy
  · exact .inr (.inr (.inr (.inr ⟨by omega,heq,by omega⟩)))
  have h₂ : y = 24 := by omega
  have h₃ : 24 ∉ D₀ := by decide
  exact False.elim (h₃ (h₂ ▸ hy))

theorem history (hi : Entrance a b j) (hn : a+b ≠ 64) (ho : ExitAt j x y) :
    HistoryAt a b j x y := by
  have he := exits ho (entrance_bound hi hn)
  obtain ⟨ha,hb,hp,hl,_,hj,hd⟩ := hi
  have screen : ∀ a ∈ D₀, ∀ b ∈ D₀, 0 < b → b ≤ a →
      ∀ m ∈ ({52,44,36,28,24} : Finset ℕ), m ≤ a+b → (m=a+b ∨ a+b ∈ D₀) →
        (m=52 → a=32 ∧ b=20) ∧ (m=44 → a=32 ∧ b=12) ∧
        (m=36 → a=32 ∧ b=4) ∧ (m=28 → (a=20 ∧ b=8) ∨ (a=20 ∧ b=12)) ∧
        (m=24 → (a=12 ∧ b=12) ∨ (a=20 ∧ b=4) ∨ (a=20 ∧ b=12)) := by decide +kernel
  have hs := screen a ha b hb hp hl j
    (by simp only [Finset.mem_insert,Finset.mem_singleton];tauto) hj hd
  rcases he with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals
    norm_num [HistoryAt] at hs ⊢
    exact hs

theorem payment_bound (h : HistoryAt a b j x y) :
    firstPrice a b j + price (insert j D₀) x y ≤ 21 := by
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl,rfl⟩ | ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩,rfl,rfl⟩
  all_goals decide

end

end StructureCompetition.IsolatedGaps
