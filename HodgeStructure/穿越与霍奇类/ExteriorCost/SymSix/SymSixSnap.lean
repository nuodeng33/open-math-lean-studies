import SymSixCharge

namespace SymCost
open Finset

def aligned (x : Vec 6) (P : Point 6) := ∀ i, 0 < vector P i*x i
def Central (x : Vec 6) := ∃ P ∈ cloud 6 3, aligned x P
def Plain (x : Vec 6) := ∃ z, ∀ i, x i=z
def Spike (x : Vec 6) := Single x ∧ ¬ Plain x
def Residual (x : Vec 6) := ¬ Central x ∧ ¬ Single x

variable {x : Vec 6} {A B : Point 6} {S : Finset (Point 6)}

theorem aligned_sign (h : aligned x A) (i : Fin 6) :
    (i ∈ A ↔ 0 < x i) ∧ (i ∉ A ↔ x i < 0) := by
  have hi := h i
  by_cases hv : i ∈ A
  · simp only [vector,hv,↓reduceIte,one_mul] at hi
    simp [hv,hi,hi.not_gt]
  · simp only [vector,hv,↓reduceIte,neg_one_mul] at hi
    have he := neg_pos.mp hi
    simp [hv,he,he.not_gt]

theorem aligned_unique (ha : aligned x A) (hb : aligned x B) : A=B := by
  ext i
  rw [(aligned_sign ha i).1,(aligned_sign hb i).1]

theorem reflect (P : Point 6) (i : Fin 6) : ∃ A : Point 6,
    (#A+1=#P ∨ #P+1=#A) ∧ vector A i= -vector P i ∧
    ∀ j, j≠i → vector A j=vector P j := by
  by_cases hi : i ∈ P
  · refine ⟨P.erase i,Or.inl (by rw [card_erase_of_mem hi];have := card_pos.mpr ⟨i,hi⟩;omega),
      by simp [vector,hi],fun j hj => by simp [vector,hj]⟩
  · exact ⟨insert i P,Or.inr (by rw [card_insert_of_notMem hi]),
      by simp [vector,hi],fun j hj => by simp [vector,hj]⟩

theorem face_pair (S : Finset (Point 6)) (x : Vec 6)
    (hx : Bounded x) (h : ¬Central x) :
    (∃ A : Point 6, #A≠3 ∧ sweep S x ≤ sweep S (vector A)) ∨
    (∃ A B : Point 6, #A=3 ∧ (#B=2 ∨ #B=4) ∧
      2*sweep S x ≤ sweep S (vector A)+sweep S (vector B)) := by
  let w := fun i => ∑ P ∈ S,vector P i
  let A := univ.filter fun i => 0 ≤ w i
  have hs (y : Vec 6) : sweep S y = ∑ i,w i*y i := by
    unfold sweep score w
    rw [sum_comm]
    simp_rw [sum_mul]
  have he (i : Fin 6) : w i*x i ≤ w i*vector A i := by
    by_cases hi : 0 ≤ w i
    · rw [show vector A i = 1 by simp [vector,A,hi]]
      exact mul_le_mul_of_nonneg_left (hx i).2 hi
    · rw [show vector A i = -1 by simp [vector,A,hi]]
      exact mul_le_mul_of_nonpos_left (hx i).1 (le_of_not_ge hi)
  by_cases ha : #A=3
  · have hn : ¬aligned x A := fun hg => h ⟨A,cloud_iff.mpr ha,hg⟩
    unfold aligned at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    obtain ⟨B,hb,hbi,hbj⟩ := reflect A i
    refine Or.inr ⟨A,B,ha,by omega,?_⟩
    rw [hs,hs,hs,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases e : j=i
    · subst j
      rw [hbi,mul_neg,add_neg_cancel]
      have hk : w i * x i ≤ 0 := by
        by_cases hwi : 0 ≤ w i
        · rw [show vector A i=1 by simp [vector,A,hwi],one_mul] at hi
          exact mul_nonpos_of_nonneg_of_nonpos hwi hi
        · rw [show vector A i= -1 by simp [vector,A,hwi],neg_one_mul] at hi
          exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hwi) (neg_nonpos.mp hi)
      linarith
    · rw [hbj _ e]
      linarith only [he j]
  · exact Or.inl ⟨A,ha,by rw [hs,hs];exact sum_le_sum (fun i _ => he i)⟩

theorem noncentral_bound (hs : S ⊆ cloud 6 3) (hx : Bounded x) (h : ¬Central x) :
    sweep S x ≤ 20 := by
  rcases face_pair S x hx h with ⟨A,ha,he⟩|⟨A,B,ha,hb,he⟩
  · have hw := (six_charge #A (by simpa using card_le_univ A)).2.2.1 ha
    exact he.trans ((winner_bound A rfl hs).1.trans (by exact_mod_cast hw))
  · have h₁ := (winner_bound A rfl hs).1
    have h₂ := (winner_bound B rfl hs).1
    have h₃ : (room 3 #A:ℚ) ≤ 24 :=
      by exact_mod_cast (six_charge #A (by omega)).2.2.2.2
    have h₄ : (room 3 #B:ℚ) ≤ 16 :=
      by exact_mod_cast (six_charge #B (by omega)).2.2.2.1 hb
    linarith only [he,h₁,h₂,h₃,h₄]

end SymCost
