module

public import LogRank.LabelEvent

/-! A union bound over injections into the vertex set. The two
halves are disjoint sets of positions, even if labels coincide. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p : ℕ}

set_option synthInstance.maxSize 2048

theorem positions_card (t : ℕ) : Fintype.card (Positions t) = 2*t := by
  unfold Positions
  rw [Fintype.card_sum,Fintype.card_fin,two_mul]

theorem choice_card (t N : ℕ) : Fintype.card (Choice t N) ≤ N^(2*t) := by
  have hi := Fintype.card_le_of_injective (fun a : Choice t N => (a : Positions t → Fin N))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  rwa [Fintype.card_fun,Fintype.card_fin,positions_card] at hi

theorem avoid (he : t = 3^n*u) (ht : 0 < t) (hq : alphabet n t u ≤ q)
    (hm : (N:ℝ)^(2*t) * (fee t ^ t)^p < 1) :
    ∃ z : Fin p → Sample N n q, ¬ Common (fun i => bothWays (z i)) (2*t) := by
  have hp := (alphabet_pos n u ht).trans_le hq
  let _ : Nonempty (Fin q) := ⟨⟨0,hp⟩⟩
  let g (z : Fin p → Sample N n q) (l : Choice t N) := ∏ i, event (z i ∘ l)
  have h₀ (z : Fin p → Sample N n q) (l : Choice t N) : 0 ≤ g z l :=
    prod_nonneg (fun _ _ => event_nn _)
  have h₁ : (Fintype.card (Choice t N):ℝ) * (fee t ^ t)^p < 1 := by
    have hb := fee_pos t
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (by exact_mod_cast choice_card t N) (by positivity)) hm
  obtain ⟨z,hz⟩ := select_point g h₀ (fun l => event_many he ht hq l p) h₁ inferInstance
  refine ⟨z,?_⟩
  rintro ⟨a,ha⟩
  let E : Positions t ≃ Fin (2*t) := Fintype.equivOfCardEq (by
    rw [positions_card,Fintype.card_fin])
  let l := E.toEmbedding.trans a
  have he' (i : Fin p) : event (z i ∘ l) = 1 :=
    event_full _ _ (fun x y => ha i (E x) (E y))
  exact (hz l).ne (show g z l = 1 from prod_eq_one fun i _ => he' i)

def ExampleAt (N d r : ℕ) : Prop :=
  ∃ g : Layer N, Function.swap g = g ∧ (∀ i, g i i = true) ∧
    (bitMatrix g).rank ≤ r ∧ ¬ Clique g d

theorem construct (he : t = 3^n*u) (ht : 0 < t) (hq : alphabet n t u ≤ q)
    (hm : (N:ℝ)^(2*t) * (fee t ^ t)^p < 1) :
    ExampleAt N (2*t) (unitRank n q ^ p) := by
  obtain ⟨z,hz⟩ := avoid he ht hq hm
  let g (i : Fin p) := bothWays (z i)
  exact ⟨conjunction g,conjunction_symm g (fun i => bothWays_symm _),
    conjunction_diag g (fun i => bothWays_diag _),conjunction_rank g
      (fun i => bothWays_rank (z i) ((alphabet_pos _ _ ht).trans_le hq)),
    fun h => hz ((common_iff g).mpr h)⟩

end LogRank.FourTree
