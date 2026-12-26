module

public import RankCompetition.TR05.GroupPacket
public import RankCompetition.TR05.Slots

/-!
Identifying the low and high rows of a one-chart mixed differential.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
open scoped Classical
namespace RankCompetition.TR05.Radix

variable {K Q I : Type} {h k : ℕ}

theorem mixed_zero {s : Finset K} (hs : 2 ≤ s.card) (y : K → ℝ) :
    dd s 0 1 y = if s.card = 2 then ∑ i ∈ s, y i else 0 := by
  split
  next he =>
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp he
    simp [dd,d,m,hij,hij.symm,add_comm]
  next he =>
    refine sum_eq_zero fun i hi => ?_
    rw [d_zero (by rw [card_erase_of_mem hi]; omega),mul_zero]

theorem m_zero {s : Finset K} (hs : 2 ≤ s.card) : m s 0 = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
  exact prod_eq_zero hi rfl

theorem log_line (s : Finset K) (x z : K → ℝ) (hx : ∀ i, x i ≠ 0) (t : ℝ) :
    t * m s x + d s x z = m s x * (t + ∑ j ∈ s, z j / x j) := by
  rw [mul_add,mul_comm t,mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  unfold m
  rw [← prod_erase_mul _ _ hj,mul_assoc,mul_div_cancel₀ _ (hx j),mul_comm]

theorem restrict [Fintype I] {x : Positions h k} {rows : List (List (Fin h))}
    (H : Independent x rows) (e : I ↪ Fin k)
    (y : Fin h → ℝ) (t : I → ℝ) (v : I → Fin h → ℝ)
    (eq : ∀ l ∈ rows,
      (if l.toFinset.card = 2 then ∑ j ∈ l.toFinset, y j else 0) +
      ∑ i, (∏ j ∈ l.toFinset, (x (e i) j : ℝ)) * (t i + ∑ j ∈ l.toFinset, v i j) = 0) :
    y = 0 ∧ t = 0 ∧ v = 0 := by
  let f := Function.extend e t 0
  let g := Function.extend e v 0
  have he (l) (hl : l ∈ rows) : form x l.toFinset y f g = 0 := by
    rw [←eq l hl,form]
    congr 1
    symm
    refine sum_of_injOn e e.injective.injOn (fun i _ => mem_univ _) ?_ ?_
    · intro j _ hj
      have hj' : ¬∃ i, e i = j := fun ⟨i,h⟩ => hj ⟨i,mem_univ _,h⟩
      simp [f,g,Function.extend_apply' _ _ _ hj']
    · intro i _
      simp [f,g,e.injective.extend_apply]
  obtain ⟨hy,hf,hg⟩ := H y f g he
  exact ⟨hy,funext fun i => by simpa [f,e.injective.extend_apply] using congrFun hf (e i),
    funext fun i => by simpa [g,e.injective.extend_apply] using congrFun hg (e i)⟩

end RankCompetition.TR05.Radix
