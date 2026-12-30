import KSFinalSlDiagonal

namespace KSFinal
namespace SupportLimit

open Finset

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℚ E]

/-- Coordinates of the two simple root operators and a diagonal
operator in the ordinary monomial basis of Sym^n. -/
structure Stable (K : Submodule ℚ (Fin (n+1) → E)) : Prop where
  diag : Preserves K (fun i => (i.val:ℚ))
  up : ∀ x ∈ K, ∀ i : Fin n, ∃ y ∈ K, y i.succ = ((n-i.val:ℕ):ℚ) • x i.castSucc
  down : ∀ x ∈ K, ∀ i : Fin n, ∃ y ∈ K, y i.castSucc = ((i.val+1:ℕ):ℚ) • x i.succ

def Contains (K : Submodule ℚ (Fin (n+1) → E)) (v : E) (i : Fin (n+1)) :=
  ∃ y ∈ K, y i = v

namespace Stable

variable {K : Submodule ℚ (Fin (n+1) → E)} {v : E} (s : Stable K)

include s

theorem shift (i : Fin n) : Contains K v i.castSucc ↔ Contains K v i.succ := by
  constructor
  · rintro ⟨x,p,e⟩
    obtain ⟨y,q,h⟩ := s.up _ p i
    have a : ((n-i.val:ℕ):ℚ) ≠ 0 := by exact_mod_cast (show n-i.val ≠ 0 by omega)
    exact ⟨_,K.smul_mem ((n-i.val:ℕ):ℚ)⁻¹ q,
      by rw [Pi.smul_apply,h,inv_smul_smul₀ a,e]⟩
  rintro ⟨x,p,e⟩
  obtain ⟨y,q,h⟩ := s.down _ p i
  have a : ((i.val+1:ℕ):ℚ) ≠ 0 := by positivity
  exact ⟨_,K.smul_mem ((i.val+1:ℕ):ℚ)⁻¹ q,
    by rw [Pi.smul_apply,h,inv_smul_smul₀ a,e]⟩

theorem through (i : Fin (n+1)) : Contains K v 0 ↔ Contains K v i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => exact ih.trans (s.shift i)

theorem insert {x : Fin (n+1) → E} (h : x ∈ K) (i j : Fin (n+1)) :
    (fun k => if k=j then x i else 0) ∈ K := by
  have p := (s.through (v := x i) i).mpr ⟨x,h,rfl⟩
  obtain ⟨y,q,e⟩ := (s.through j).mp p
  rw [← e]
  exact axis s.diag (fun a b he => Fin.ext (by dsimp at he; exact_mod_cast he)) q j

theorem all {x : Fin (n+1) → E} : x ∈ K ↔ ∀ i, Contains K (x i) 0 := by
  constructor
  · intro h i
    exact (s.through i).mpr ⟨x,h,rfl⟩
  intro h
  have col (i : Fin (n+1)) : (fun j => if j=i then x i else 0) ∈ K := by
    obtain ⟨y,q,e⟩ := h i
    rw [← e]
    exact s.insert q _ _
  have all := K.sum_mem (t := univ) (fun i _ => col i)
  convert all using 1
  funext j
  simp

end Stable

end SupportLimit
end KSFinal
