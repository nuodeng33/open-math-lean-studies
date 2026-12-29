module

public import LogRank.ResilientMatching

/-! A matching certifies the lower bound for arbitrary nonnegative real weights on the rectangles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {G : X → Y → Bool} {S : Finset (X × Y)} {a : Bool}

def part (S : Finset (X × Y)) (U : Set X) (V : Set Y) :=
  S.filter fun z => z.1 ∈ U ∧ z.2 ∈ V

theorem touches (hn : Narrow G k h) (hs : Matches G a S)
    {U : Set X} {V : Set Y} (hp : Panels.Panel G U V k) :
    (part S U V).card ≤ h := by
  let T := part S U V
  have ha : ∀ x ∈ T.image Prod.fst, x ∈ U := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hz).2.1
  have hb : ∀ y ∈ T.image Prod.snd, y ∈ V := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hz).2.2
  have hh := hn (T.image Prod.fst) (T.image Prod.snd)
    (hp _ _ _ _ (fun z => ha z z.property) (fun z => hb z z.property))
  have he : (↑T : Set (X × Y)) ⊆ S := fun _ hz => (mem_filter.mp hz).1
  rw [card_image_of_injOn (hs.2.1.mono he),card_image_of_injOn (hs.2.2.mono he)] at hh
  exact hh.elim id id

theorem weighted [Fintype I] (hn : Narrow G k h) (hs : Matches G a S)
    (U : I → Set X) (V : I → Set Y) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, Panels.Panel G (U i) (V i) k)
    (hc : ∀ x y, G x y = a → 1 ≤ ∑ i, if x ∈ U i ∧ y ∈ V i then w i else 0) :
    (S.card:ℝ) ≤ (∑ i, w i)*h := by
  have hu := sum_le_sum (s := S) (fun z hz => hc z.1 z.2 (hs.1 z hz))
  rw [sum_const,nsmul_eq_mul,mul_one,sum_comm] at hu
  apply hu.trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm (w i)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast touches hn hs (hp i)) (hw i)

end LogRank.Resilient
