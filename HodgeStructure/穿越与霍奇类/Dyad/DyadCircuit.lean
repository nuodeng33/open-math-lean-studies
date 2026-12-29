import DyadCost

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable {ι : Type} [Fintype ι]
variable {x : ι → ℕ → G} {y : ι → ℕ → H} {P : Prop}

open Finset

def Circuit (P : Prop) (x : ι → ℕ → G) : Prop :=
  ∀ s : Finset ι, ∑ i ∈ s, x i 0 = 0 → s = ∅ ∨ (s = univ ∧ P)

theorem parity {a : G} (ha : (2:ℕ) • a = 0) (z : ℤ) :
    z • a = if z%2 = 1 then a else 0 := by
  have hz : (2:ℤ) • a = 0 := by simpa only [two_smul] using ha
  rw [show z=(z/2)*2+z%2 by omega,add_smul,mul_smul,hz,smul_zero,zero_add]
  by_cases h : z%2=1
  · rw [h,one_smul,ite_eq_left (by omega)]
  · rw [show z%2=0 by omega,zero_smul,ite_eq_right (by omega)]

def oddIndices (z : ι → ℤ) := univ.filter fun i => z i % 2 = 1

theorem paritySum (h : Live P x) (z : ι → ℤ) :
    row x 0 z = ∑ i ∈ oddIndices z, x i 0 := by
  rw [oddIndices, sum_filter]
  exact sum_congr rfl fun i _ => parity (h.1 i).first _

theorem ofCircuit (h : Live P x) (hk : Circuit P x) : Test P x := by
  have aux (z) (hz : row x 0 z = 0) :
      (∀ i, z i % 2 = 0) ∨ (P ∧ ∀ i, z i % 2 = 1) := by
    rw [paritySum h] at hz
    rcases hk _ hz with ho|⟨ho,hp⟩
    · left
      intro i
      have hn : i ∉ oddIndices z := by rw [ho]; simp
      simp [oddIndices] at hn
      omega
    · right
      refine ⟨hp,fun i => ?_⟩
      have hi : i ∈ oddIndices z := by rw [ho]; simp
      simpa [oddIndices] using hi
  refine ⟨h,?_,?_⟩
  · intro z hz i j
    rcases aux z hz with e|⟨_,e⟩ <;> have := e i <;> have := e j <;> omega
  · intro hn z hz i
    rcases aux z hz with e|⟨hp,_⟩
    · exact Int.dvd_of_emod_eq_zero (e i)
    · exact (hn hp).elim

end Dyad
