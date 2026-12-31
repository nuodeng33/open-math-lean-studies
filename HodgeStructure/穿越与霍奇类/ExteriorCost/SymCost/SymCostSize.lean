import SymCostUse

namespace SymCost
open Finset

variable {n d r D : ℕ} {P : Finset (Fin n)}
theorem two_levels (x : Fin n → ℤ) (v p : ℤ) (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (h₁ : ∀ i ∈ P, x i = p) (h₂ : ∀ i ∈ Pᶜ, x i = v) :
    ∑ i, x i = ((d:ℤ)+1)*(p+v) := by
  rw [← sum_add_sum_compl P, sum_congr rfl h₁, sum_congr (s₁:=Pᶜ) rfl h₂,
    sum_const,sum_const,hp,hn,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_add]

theorem no_double (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (hN : w.N=0) : ∃ v : ℤ, w.z=(d:ℤ)*(2*v+r) ∧
       (∀ i ∈ P, w.x i = v+r) ∧ (∀ i ∈ Pᶜ, w.x i = v) := by
  have hy (i j : Fin n) : w.y i j = 0 := by
    have h := w.ylim i j
    omega
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < #Pᶜ by omega)
  have hn₀ (i : Fin n) (hi : i ∈ Pᶜ) : 2*w.x i + w.c = -(r : ℤ) := by
    simpa [hy,mem_compl.mp hi] using w.row i
  have hp₀ (i : Fin n) (hi : i ∈ P) : 2*w.x i + w.c = r := by
    simpa [hy,hi] using w.row i
  have h₀ := hn₀ j hj
  have h₁ (i : Fin n) (hi : i ∈ P) : w.x i = w.x j + r := by
    linarith [hp₀ i hi]
  have h₂ (i : Fin n) (hi : i ∈ Pᶜ) : w.x i = w.x j := by
    linarith [hn₀ i hi]
  refine ⟨w.x j,?_,h₁,h₂⟩
  have he := two_levels w.x (w.x j) (w.x j+r) hp hn h₁ h₂
  have hh := w.offset
  simp only [hy,sum_const_zero,add_zero,he] at hh
  linarith

def ledger (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1) : Ledger d r D where
  M := w.M
  N := w.N
  T := w.T
  size := w.size
  bound := orbital_bound w hp hn
  imbalance h := by
    obtain ⟨v,e,_⟩ := no_double w hp hn h
    exact ⟨v,by rw [← e];exact w.zlim⟩

theorem width_min (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1) :
    sizeCost d r ≤ D := ledger_bound (ledger w hp hn)

theorem optimum_has_no_double (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (h : D ≤ sizeCost d r) : w.N=0 := by
  by_contra! hne
  have hi := Nat.mul_le_mul_left (2*(d+1)) (ledger_width (ledger w hp hn))
  change 2*(d+1)*((r+1)/2) ≤ 2*(d+1)*(w.M+d*w.N) at hi
  have he : 2*(d+1)*(w.M+d*w.N)+(d+1)*w.N =
      2*(d+1)*w.M+(d+1)*(2*d+1)*w.N := by ring
  have hlo := Nat.mul_le_mul_left (d+1) (show 1 ≤ w.N by omega)
  rw [mul_one] at hlo
  have hf := Nat.mul_le_mul_left d (show r%2 ≤ 1 by omega)
  rw [mul_one] at hf
  unfold sizeCost at h
  have hh := w.size
  omega

def exact_use (hp : #P=d+1) (hn : #Pᶜ=d+1) (h : sizeCost d r ≤ D) : Use n d r D P where
  M := (r+1)/2
  N := 0
  T := d*(r%2)
  size := by simpa [sizeCost] using h
  x i := if i ∈ P then (((r+1)/2:ℕ) : ℤ) else -((r/2:ℕ) : ℤ)
  y _ _ := 0
  c := -((r%2:ℕ) : ℤ)
  z := (d:ℤ)*((r%2:ℕ) : ℤ)
  xlim i := by split <;> omega
  ylim _ _ := by simp
  zlim := by
    rw [Nat.cast_mul]
    exact ⟨neg_le_self (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),le_rfl⟩
  flip _ _ := rfl
  diag _ := rfl
  row i := by
    by_cases hi : i ∈ P <;> simp [hi] <;> omega
  offset := by
    have he := two_levels (fun i => if i ∈ P then (((r+1)/2:ℕ) : ℤ) else -((r/2:ℕ) : ℤ))
      (-((r/2:ℕ) : ℤ)) (((r+1)/2:ℕ) : ℤ) hp hn
      (fun i hi => ite_eq_left hi) (fun i hi => ite_eq_right (mem_compl.mp hi))
    rw [he,show (((r+1)/2:ℕ) : ℤ) + -((r/2:ℕ) : ℤ) = ((r%2:ℕ) : ℤ) by omega]
    simp only [sum_const_zero,add_zero]
    ring

theorem size_exact (hp : #P=d+1) (hn : #Pᶜ=d+1) :
    Nonempty (Use n d r D P) ↔ sizeCost d r ≤ D :=
  ⟨fun h => h.elim (fun w => width_min w hp hn),fun h => ⟨exact_use hp hn h⟩⟩

end SymCost
