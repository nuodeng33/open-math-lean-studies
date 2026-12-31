import SymSixRestriction

namespace SymCost
open Finset
variable {x : Vec 6} {S : Finset (Point 6)}

def endRow (x : Vec 6) (i : Fin 6) (z : ℚ) : Vec 6 :=
  fun j => if j=i then z else x j

theorem opposed (x : Vec 6) (i : Fin 6) :
    ¬(Central (endRow x i (-1)) ∧ Central (endRow x i 1)) := by
  rintro ⟨⟨P,hP,hp⟩,⟨Q,hQ,hq⟩⟩
  have hu : P ⊂ Q := by
    refine ⟨?_,?_⟩
    · intro j hj
      have he := (aligned_sign hp j).1.mp hj
      apply (aligned_sign hq j).1.mpr
      by_cases h : j=i <;> simp [endRow,h] at he ⊢
      exact he
    · intro h
      have he := (aligned_sign hp i).1.mp (h ((aligned_sign hq i).1.mpr (by simp [endRow])))
      norm_num [endRow] at he
  have hf := card_lt_card hu
  rw [cloud_iff.mp hP,cloud_iff.mp hQ] at hf
  omega

theorem split_row (x : Vec 6) (S : Finset (Point 6)) (i : Fin 6) :
    2*sweep S x=(1-x i)*sweep S (endRow x i (-1))+(1+x i)*sweep S (endRow x i 1) := by
  have he := sweep_linear (endRow x i (-1)) (endRow x i 1) (1-x i) (1+x i) S
  rw [← he]
  unfold sweep score
  rw [mul_sum]
  apply sum_congr rfl
  intro P _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : j=i <;> simp [endRow,h] <;> ring

theorem binary_max (hs : S ⊆ cloud 6 3) (hx : Bounded x) (he : sweep S x=24) :
    Binary x := by
  intro i
  by_contra! hf
  have h1 : 0<1+x i := by linarith [lt_of_le_of_ne (hx i).1 hf.2.symm]
  have h2 : 0<1-x i := by linarith [lt_of_le_of_ne (hx i).2 hf.1]
  have hp : Bounded (endRow x i 1) := by
    intro j
    unfold endRow
    split
    · norm_num
    · exact hx j
  have hm : Bounded (endRow x i (-1)) := by
    intro j
    unfold endRow
    split
    · norm_num
    · exact hx j
  have hu := split_row x S i
  rw [he] at hu
  apply opposed x i
  constructor
  · by_contra h
    have hl := mul_le_mul_of_nonneg_left (noncentral_bound hs hm h) h2.le
    have hr := mul_le_mul_of_nonneg_left (row_capacity hs _ hp).1 h1.le
    linarith only [hl,hr,hu,h2]
  · by_contra h
    have hl := mul_le_mul_of_nonneg_left (noncentral_bound hs hp h) h1.le
    have hr := mul_le_mul_of_nonneg_left (row_capacity hs _ hm).1 h2.le
    linarith only [hl,hr,hu,h1]

theorem all_signs_sat {a k : ℕ} (w : Common 6 3 (4*a) (10*a) k) :
    ∀ j, Binary (w.row j) := by
  have hl (j : Fin (2*(10*a))) (_ : j ∈ univ) := (row_capacity (w.sub j) _ (w.bound j)).1
  have he : ∑ j,sweep (w.active j) (w.row j) = ∑ _j : Fin (2*(10*a)),(24:ℚ) := by
    rw [summed_charge w,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    push_cast
    ring
  exact fun j => binary_max (w.sub j) (w.bound j) ((sum_eq_sum_iff_of_le hl).mp he j (mem_univ _))

theorem sat_restricted (a : ℕ) :
    ∃ w : Common 6 3 (4*a) (10*a) (10*a), Restricted w := by
  obtain ⟨w,hw⟩ := seed_coverage (copies_four a)
  exact ⟨w,hw,all_signs_sat w,fun _ he => by omega⟩

theorem separation :
    Sharp 3 10 7 ∧ Sharp 7 20 17 ∧
    (∀ {D k} {w : Common 6 3 3 D k}, Restricted w → LexMin D k 14 11) ∧
    (∀ {D k} {w : Common 6 3 7 D k}, Restricted w → LexMin D k 20 19) ∧
    (∃ w : Common 6 3 4 10 10, Restricted w) :=
  ⟨optimum_three 0,optimum_three 1,class_three,class_seven,sat_restricted 1⟩

end SymCost
