import SymCostExtrema

namespace SymCost

open Finset

variable {n h r : ℕ} {P A : Point n}

def totals (P : Point n) (h : ℕ) (i : Fin n) := ∑ A ∈ winners P h, vector A i

theorem score_symm (P A : Point n) : score (vector P) A = score (vector A) P := by
  unfold score
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

theorem same_side (P : Point n) (h : ℕ) (i j : Fin n) (hs : i ∈ P ↔ j ∈ P) :
    totals P h i = totals P h j := by
  let σ := Equiv.swap i j
  let f : Point n → Point n := fun A => A.map σ.symm.toEmbedding
  have hsi (u : Fin n) : vector P (σ u) = vector P u := by
    by_cases hi : u=i
    · subst u
      simp [σ,vector,hs]
    by_cases hj : u=j
    · subst u
      simp [σ,vector,hs]
    simp [σ,Equiv.swap_apply_def,hi,hj]
  have hform (A : Point n) : vector (f A) = vector A ∘ σ := (sign_perm _ _).symm
  have hw (A : Point n) : score (vector P) (f A) = score (vector P) A := by
    unfold score
    rw [hform,← Equiv.sum_comp σ (fun u => vector A u * vector P u)]
    simp [hsi]
  have hf (A : Point n) (hA : A ∈ winners P h) : f A ∈ winners P h := by
    obtain ⟨hx,hy⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨by simpa [f] using hx,by rwa [hw]⟩
  have h2 (A : Point n) : f (f A) = A := by
    ext k
    simp [f,σ]
  unfold totals
  exact sum_bij' (fun A _ => f A) (fun A _ => f A) hf hf
    (fun _ _ => h2 _) (fun _ _ => h2 _) (fun A _ => by simp [hform,σ])

theorem totals_zero (P : Point n) (hn : n=2*h) : ∑ i, totals P h i = 0 := by
  unfold totals
  rw [sum_comm]
  apply sum_eq_zero
  intro A hA
  have ha := cloud_iff.mp (mem_filter.mp hA).1
  rw [vector_sum,univ_inter,ha,card_univ,Fintype.card_fin]
  linarith only [show (n:ℚ)=2*h by exact_mod_cast hn]

theorem totals_charge (P : Point n) (hn : n=2*h) (hp : P ∈ cloud n h) :
    2*∑ i ∈ P, totals P h i = (room h h:ℚ) := by
  have he := winner_mass P hn
  rw [cloud_iff.mp hp] at he
  have hu : score (totals P h) P = sweep (winners P h) (vector P) := by
    unfold score totals sweep
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => mul_comm _ _))
  rw [← hu,score_sum,totals_zero P hn,sub_zero] at he
  exact he

theorem totals_vector (hn : n=2*h) (hp : P ∈ cloud n h)
    (hh : 0<h) (he : room h h=n*r) (i : Fin n) :
    totals P h i = (r:ℚ)*vector P i := by
  have hu := totals_charge P hn hp
  have hzero := totals_zero P hn
  have hn' : (n:ℚ)=2*h := by exact_mod_cast hn
  have hh' : (0:ℚ)<h := by exact_mod_cast hh
  rw [he,Nat.cast_mul,hn'] at hu
  apply mul_left_cancel₀ (ne_of_gt hh')
  by_cases hi : i ∈ P
  · have he₁ := sum_eq_card_nsmul (s:=P) (f:=totals P h)
      (fun j hj => same_side P h j i (iff_of_true hj hi))
    rw [cloud_iff.mp hp,nsmul_eq_mul] at he₁
    rw [show vector P i=1 by simp [vector,hi]]
    linarith only [he₁,hu]
  · have he₂ := sum_eq_card_nsmul (s:=Pᶜ) (f:=totals P h)
      (fun j hj => same_side P h j i (iff_of_false (mem_compl.mp hj) hi))
    rw [cloud_iff.mp (cloud_flip hn hp),nsmul_eq_mul] at he₂
    rw [← sum_add_sum_compl P] at hzero
    rw [show vector P i= -1 by simp [vector,hi]]
    linarith only [he₂,hu,hzero]

end SymCost
