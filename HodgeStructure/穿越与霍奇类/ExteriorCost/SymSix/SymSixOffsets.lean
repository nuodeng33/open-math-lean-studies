import SymSixCross
import Mathlib.Data.Fintype.Perm

namespace SymCost

open Finset

def alphaSix (i : Fin 6) : ℤ := if i.val<3 then 1 else -1

def deltaSix (σ : PermSix) (i : Fin 6) : ℤ :=
  alphaSix i + 2*((i.val:ℤ) - (σ i).val)

def exceptionalWord (σ : PermSix) : Prop :=
   (∀ i, deltaSix σ i = alphaSix i) ∨
     (crossing σ = 1 ∧ ∀ i, deltaSix σ i=1 ∨ deltaSix σ i= -1)

def inversionsSix (σ : PermSix) : ℕ :=
  ∑ i, ∑ j, if i<j ∧ σ j<σ i then 1 else 0

theorem trivial_word (σ : PermSix) (h : ∀ i, deltaSix σ i = alphaSix i) :
    σ=1 := by
  ext i
  have hh := h i
  unfold deltaSix at hh
  simp
  omega

theorem crossing_word (σ : PermSix) (hc : crossing σ=1)
    (h : ∀ i, deltaSix σ i=1 ∨ deltaSix σ i= -1) :
    σ=Equiv.swap (2:Fin 6) 3 := by
  apply when_crossed σ hc
  · intro i hi
    have hw := h i
    simp only [deltaSix,alphaSix,hi,↓reduceIte] at hw
    omega
  · intro i hi
    have hw := h i
    simp only [deltaSix,alphaSix,not_lt.mpr hi,↓reduceIte] at hw
    omega

theorem word_selection (σ : PermSix) :
    exceptionalWord σ ↔ σ=1 ∨ σ=Equiv.swap (2:Fin 6) 3 := by
  constructor
  · rintro (h|⟨hc,h⟩)
    · exact Or.inl (trivial_word _ h)
    · exact Or.inr (crossing_word _ hc h)
  · rintro (rfl|rfl)
    · exact Or.inl (by simp [deltaSix])
    · exact Or.inr (by decide)

theorem inversion_pair :
   inversionsSix 1=0 ∧ inversionsSix (Equiv.swap (2:Fin 6) 3)=1 := by
  simp only [inversionsSix,Fin.sum_univ_succ]
  decide

open scoped Classical
noncomputable def correction (L : ℕ) : ℤ :=
  ∑ σ : PermSix with exceptionalWord σ, (-1)^inversionsSix σ * L

theorem no_correction (L : ℕ) : correction L=0 := by
  have he : (univ.filter exceptionalWord) = ({1,Equiv.swap 2 3}:Finset PermSix) := by
    ext σ
    simp [word_selection]
  have hn : (1:PermSix) ≠ Equiv.swap 2 3 := by
    intro e
    have := inversion_pair
    rw [e] at this
    omega
  rw [correction,he,sum_insert (by simpa using hn),sum_singleton,
    inversion_pair.1,inversion_pair.2]
  ring

theorem plus_offset (i j u : ℕ) :
    (3:ℤ)-2*u = 1+2*((i:ℤ)-j) ↔ ThreePerm.accept u i j true = true := by
  simp [ThreePerm.accept]
  omega

theorem minus_offset (i j u : ℕ) :
    (-3:ℤ)+2*u = -1+2*((i:ℤ)-j) ↔ ThreePerm.accept u i j false = true := by
  simp [ThreePerm.accept]
  omega

end SymCost
