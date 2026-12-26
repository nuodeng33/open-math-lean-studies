module

public import RankCompetition.NR01.ShadowMiddle

/-!
# A maximal simplex is a consecutive triple
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

namespace Joint

variable {r d : ℕ} [NeZero n] (F : Joint n r d) {i j a b x y : Fin n} {s t : Fin r}

variable {U : Finset (Fin r)} {z : Fin n}

theorem has_neighbor (hc : Nat.Coprime 3 n) (h : F.Triple U a b i j z)
    (hu : U.card = d+1) : z-1 ∈ F.block U ∨ z+1 ∈ F.block U := by
  by_contra! hn
  have hz : z ∈ F.block U := by rw [h.covers];simp
  have he : F.boundary U (z-1) := Or.inr ⟨by rw [sub_add_cancel]; exact hz,hn.1⟩
  have hf : F.boundary U z := Or.inl ⟨hz,hn.2⟩
  obtain ⟨s,c,g⟩ := F.gate hu he
  obtain ⟨t,e,g'⟩ := F.gate hu hf
  have h1 := F.middle_forbidden hc h he (Or.inr (sub_add_cancel _ _).symm) g
  have h2 := F.middle_forbidden hc h hf (Or.inl rfl) g'
  rcases F.parallel_same g h1 g' h2 hf with h'|h'
  · exact hn.1 (h' ▸ hz)
  have he' : root (z-1) + root z = 0 := by rw [← h'] at h1; exact h1
  have eq := step (z-1)
  rw [sub_add_cancel] at eq
  rw [eq,← one_add_mul] at he'
  exact mul_ne_zero (twist_ne F.size) (nz _) he'

private theorem reflect_index (he : root z ^ 2 = root i * root j) :
    (i = z-1 → j = z+1) ∧ (i = z+1 → j = z-1) := by
  have heq : root (z-1) * root (z+1) = root z ^ 2 := by
    rw [← add_root,show z-1+(z+1) = z+z by abel,add_root,pow_two]
  constructor
  · intro h
    subst i
    exact root_inj n (mul_left_cancel₀ (nz (z-1)) (he.symm.trans heq.symm))
  intro h
  subst i
  rw [mul_comm] at heq
  exact root_inj n (mul_left_cancel₀ (nz (z+1)) (he.symm.trans heq.symm))

theorem consecutive_triple (hc : Nat.Coprime 3 n) (hs : 2*(d+1) < n)
    (hu : U.card = d+1) (hcard : 3 ≤ (F.block U).card) :
    ∃ z : Fin n, F.block U = {z-1,z,z+1} := by
  obtain ⟨a,b,t,ha,g,ho⟩ := F.nonparallel hs hu (card_pos.mp (by omega : 0 < (F.block U).card))
  obtain ⟨i,j,z,h⟩ := F.triple hc g ho ha hcard
  have hz : z ≠ z-1 := by
    intro e
    have he := congrArg (· + 1) e
    rw [sub_add_cancel] at he
    exact (cyclic_step F.size z).1 he.symm
  have hz' := (cyclic_step F.size z).1
  have h' := F.has_neighbor hc h hu
  rw [h.covers] at h' ⊢
  simp only [mem_insert,mem_singleton] at h'
  have h1 := reflect_index h.midpoint
  have h2 := reflect_index (show root z ^ 2 = root j * root i by rw [h.midpoint,mul_comm])
  refine ⟨z,?_⟩
  rcases h' with (h'|h'|h')|(h'|h'|h')
  · rw [h'.symm,h1.1 h'.symm];ext; simp [or_comm]
  · rw [h'.symm,h2.1 h'.symm];ext; simp only [mem_insert,mem_singleton];tauto
  · exact (hz h'.symm).elim
  · rw [h'.symm,h1.2 h'.symm];ext; simp only [mem_insert,mem_singleton];tauto
  · rw [h'.symm,h2.2 h'.symm];ext; simp [or_comm]
  exact (hz' h'.symm).elim

end Joint

end RankCompetition.NR01.Odd.Cubic
