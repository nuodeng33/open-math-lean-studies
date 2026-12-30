module

public import LogRank.RigidGraphBase

/-! Peel vertices down to a final set of at most the square-root
threshold. All remaining members lie in its power set. -/

@[expose] public section
set_option autoImplicit false
namespace LogRank.Rigid

open Finset

variable {n : ℕ} {F : Finset (Finset (Fin n))}

private theorem peel (hf : Layers.lower F) (S : Finset (Fin n)) :
    let d := Nat.sqrt (2 * (edges F).card)
    (F.filter (· ⊆ S)).card ≤ (S.card - d + 1) * 2 ^ d := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro d
    by_cases hs : S.card ≤ d
    · have hsub : F.filter (· ⊆ S) ⊆ S.powerset :=
        fun _ ha => mem_powerset.mpr (mem_filter.mp ha).2
      apply (card_le_card hsub).trans
      rw [card_powerset, Nat.sub_eq_zero_of_le hs, zero_add, one_mul]
      exact Nat.pow_le_pow_right (by decide) hs
    obtain ⟨x, hx, hdeg⟩ := low_vertex (F := F) S (lt_of_not_ge hs)
    have hsub : F.filter (· ⊆ S) ⊆ F.filter (· ⊆ S.erase x) ∪ F.filter (x ∈ ·) := by
      intro a ha
      obtain ⟨ha, has⟩ := mem_filter.mp ha
      by_cases hxa : x ∈ a
      · exact mem_union_right _ (mem_filter.mpr ⟨ha, hxa⟩)
      refine mem_union_left _ (mem_filter.mpr ⟨ha, ?_⟩)
      exact fun y hy => mem_erase.mpr ⟨fun he => hxa (he ▸ hy), has hy⟩
    have hrec := ih (S.erase x) (erase_ssubset hx)
    have hstep : (S.erase x).card - d + 1 = S.card - d := by
      have := card_erase_add_one hx
      omega
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_union_le _ _
      _ ≤ ((S.erase x).card - d + 1) * 2 ^ d + 2 ^ d :=
        Nat.add_le_add hrec ((containing_count hf x).trans
          (Nat.pow_le_pow_right (by decide) hdeg))
      _ = _ := by rw [hstep, Nat.add_mul, one_mul]

theorem clique_bound_strong (hf : Layers.lower F) :
    let d := Nat.sqrt (2 * (F.filter fun a => a.card = 2).card)
    F.card ≤ (n - d + 1) * 2 ^ d := by
  simpa [edges] using peel hf univ

theorem clique_bound (hf : Layers.lower F) :
    F.card ≤ 1 + n * 2 ^ Nat.sqrt (2 * (F.filter fun a => a.card = 2).card) := by
  let d := Nat.sqrt (2 * (F.filter fun a => a.card = 2).card)
  apply (clique_bound_strong hf).trans
  change (n - d + 1) * 2 ^ d ≤ 1 + n * 2 ^ d
  by_cases hd : d = 0
  · simp [hd, Nat.add_comm]
  by_cases hn : n = 0
  · subst n
    have h : (F.filter fun a => a.card = 2) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      have hu := card_le_univ a
      rw [Fintype.card_fin, (mem_filter.mp ha).2] at hu
      omega
    exact False.elim (hd (by simp [d, h]))
  exact (Nat.mul_le_mul_right _ (show n - d + 1 ≤ n by omega)).trans
    (Nat.le_add_left _ _)

end LogRank.Rigid
