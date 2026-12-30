import KSFinalGfContract

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

namespace Chain

/-- N internal edges and two terminal edges. The endpoint torus forces
at least k copies and the independent signs propagate parity. -/
def Count (N k b : ℕ) := ∃ (x y : ℕ) (z : Fin N → ℕ),
   k ≤ x ∧ k ≤ y ∧ x % 2 = k % 2 ∧ y % 2 = k % 2 ∧
   (∀ i, z i % 2 = k % 2) ∧ x + y + (∑ i, z i) ≤ b

def least (N k : ℕ) := 2*k + N*(k%2)

theorem bound {N k b : ℕ} (h : Count N k b) : least N k ≤ b := by
  obtain ⟨x,y,z,hx,hy,_,_,h,t⟩ := h
  have l : ∑ _i : Fin N, k%2 ≤ ∑ i, z i := by
    refine sum_le_sum fun i _ => ?_
    have := h i
    omega
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at l
  unfold least
  omega

theorem attain (N k b : ℕ) (h : least N k ≤ b) : Count N k b := by
  refine ⟨k,k,fun _ => k%2,le_rfl,le_rfl,rfl,rfl,?_,?_⟩
  · intro i
    dsimp
    omega
  simpa [least,two_mul] using h

theorem exact_count (N k b : ℕ) : Count N k b ↔ least N k ≤ b :=
  ⟨bound,attain _ _ _⟩

theorem pattern (N j : ℕ) :
    least N (2*j) = 4*j ∧ least N (2*j+1) = 4*j + (N+2) := by
  unfold least
  rw [show 2*j%2=0 by omega,show (2*j+1)%2=1 by omega,mul_zero,mul_one]
  omega

theorem jump (N : ℕ) : least N 1 = N+2 ∧ least N 2 = 4 ∧ least N 3 = N+6 := by
  have h0 := pattern N 0
  have h1 := pattern N 1
  norm_num at h0 h1
  omega

theorem empty_middle {N : ℕ} (z : Fin N → ℕ) (d : ℕ)
    (lo : ∀ i, d ≤ z i) (hi : ∑ i, z i < N*d+2)
    (par : ∀ i, z i % 2 = d % 2) : ∀ i, z i = d := by
  intro i
  have e := sum_le_sum (s := univ.erase i)
    (f := fun _ => d) (g := z) (fun j _ => lo j)
  have h := add_sum_erase univ z (mem_univ i)
  have t := add_sum_erase univ (fun _ => d) (mem_univ i)
  rw [show ∑ _ : Fin N, d = N*d by simp] at t
  have := lo i
  have := par i
  omega

theorem forced {N k x y : ℕ} {z : Fin N → ℕ}
    (hx : k ≤ x) (hy : k ≤ y) (ax : x % 2 = k % 2)
    (ay : y % 2 = k % 2) (p : ∀ i, z i % 2 = k % 2)
    (t : x+y+(∑ i, z i) ≤ least N k + 1) :
    x = k ∧ y = k ∧ ∀ i, z i = k%2 := by
  have lo (i : Fin N) : k%2 ≤ z i := by have := p i; omega
  have l : ∑ _i : Fin N, k%2 ≤ ∑ i, z i := sum_le_sum (fun i _ => lo i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at l
  unfold least at t
  exact ⟨by omega,by omega,empty_middle z _ lo (by omega)
    (fun i => by have := p i; omega)⟩

end Chain

end GraphFour
end KSFinal
