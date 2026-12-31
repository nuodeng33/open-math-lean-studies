import SymCostMajority

namespace SymCost
open Finset

variable {n h R r k D : ℕ} {P : Point n}

/-- A single pool of bounded rows. Each target chooses its own subset. -/
structure Common (n h r D k : ℕ) where
  row : Fin (2*D) → Vec n
  active : Fin (2*D) → Finset (Point n)
  bound : ∀ j, Bounded (row j)
  sub : ∀ j, active j ⊆ cloud n h
  grade : ∀ P ∈ cloud n h, #(univ.filter (fun j => P ∈ active j)) ≤ k
  hits : ∀ P ∈ cloud n h, ∀ i, (∑ j with P ∈ active j, row j i) = r * vector P i

theorem target_charge (w : Common n h r D k) (hp : P ∈ cloud n h) :
    (∑ j with P ∈ w.active j,score (w.row j) P) = (n:ℚ)*r := by
  unfold score
  rw [sum_comm]
  have he (i : Fin n) :
      (∑ j with P ∈ w.active j, vector P i * w.row j i) = (r:ℚ) := by
    rw [← mul_sum,w.hits P hp]
    by_cases hi : i ∈ P <;> simp [vector,hi]
  simp_rw [he]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem all_charge (w : Common n h r D k) :
    ∑ j,sweep (w.active j) (w.row j) = (n.choose h :ℚ)*((n:ℚ)*r) := by
  have he (j : Fin (2*D)) : sweep (w.active j) (w.row j) =
      ∑ P ∈ cloud n h,if P ∈ w.active j then score (w.row j) P else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (w.sub j),sweep]
  simp_rw [he]
  rw [sum_comm]
  simp_rw [← sum_filter]
  rw [sum_eq_card_nsmul (fun _ h => target_charge w h),nsmul_eq_mul,cloud_size]

theorem total_uses (w : Common n h r D k) : ∑ j,#(w.active j) ≤ n.choose h*k := by
  have hu := sum_le_sum w.grade
  rw [sum_const,smul_eq_mul,cloud_size] at hu
  have he : ∑ P ∈ cloud n h, #(univ.filter (fun j => P ∈ w.active j))
      = ∑ j,#(w.active j) := by
    simp_rw [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    simp only [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (w.sub _)]
  exact he ▸ hu

theorem dimension_bound (w : Common n h r D k) (hn : n=2*h) (hc : Elite h R) :
    n.choose h * (n*r) ≤ 2*D*R := by
  have hu := sum_le_sum (s:=univ) (fun j _ => (sweep_bound hn hc (w.sub j) _ (w.bound j)).1)
  rw [all_charge w,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hu
  exact_mod_cast hu

theorem saturated_count (w : Common n h r D k) (hn : n=2*h) (hc : Elite h R)
    (he : n.choose h * (n*r) = 2*D*R) (j : Fin (2*D)) : 2*#(w.active j) = n.choose h := by
  have hu (i : Fin (2*D)) (_ : i ∈ univ) :=
    (sweep_bound hn hc (w.sub i) _ (w.bound i)).1
  have hsum : ∑ i,sweep (w.active i) (w.row i) = ∑ _i : Fin (2*D),(R:ℚ) := by
    rw [all_charge w,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    exact_mod_cast he
  exact (sweep_bound hn hc (w.sub j) _ (w.bound j)).2
    ((sum_eq_sum_iff_of_le hu).mp hsum j (mem_univ _))

theorem saturated_grade (w : Common n h r D k) (hn : n=2*h) (hc : Elite h R)
    (he : n.choose h * (n*r) = 2*D*R) : D ≤ k := by
  have hs := sum_congr (s₁:=univ) rfl (fun j _ => saturated_count w hn hc he j)
  rw [← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    Nat.mul_comm (2*D),← Nat.mul_assoc] at hs
  have hu := total_uses w
  have hpos : 0 < n.choose h := Nat.choose_pos (by omega)
  apply Nat.le_of_mul_le_mul_left _ hpos
  rw [show n.choose h * 2 * D = 2*(n.choose h*D) by ring] at hs
  omega

end SymCost
