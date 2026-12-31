import SymCostTrade

namespace SymCost

open Finset
variable {n d M N r D k : ℕ} {P : Finset (Fin n)}

def singles (P : Finset (Fin n)) (M : ℕ) (i : Fin n) : ℤ :=
  if i ∈ P then M else -(M:ℤ)

def doubles (P : Finset (Fin n)) (N : ℕ) (i j : Fin n) : ℤ :=
  if i ∈ P then (if j ∈ P.erase i then N else 0)
  else (if j ∈ Pᶜ.erase i then -(N:ℤ) else 0)

theorem block_row (hp : #P=d+1) (hn : #Pᶜ=d+1) (N : ℕ) (i : Fin n) :
    (∑ j, doubles P N i j) = singles P (d*N) i := by
  by_cases hi : i ∈ P
  · have he := card_erase_of_mem hi
    rw [hp,Nat.add_sub_cancel] at he
    simp only [doubles,singles,hi,↓reduceIte,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [he]
  · have he := card_erase_of_mem (mem_compl.mpr hi)
    rw [hn,Nat.add_sub_cancel] at he
    simp only [doubles,singles,hi,↓reduceIte,← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [he]

theorem block_abs (hp : #P=d+1) (hn : #Pᶜ=d+1) (N : ℕ) (i : Fin n) :
    (∑ j, (doubles P N i j).natAbs) = d*N := by
  by_cases hi : i ∈ P
  · have he := card_erase_of_mem hi
    rw [hp,Nat.add_sub_cancel] at he
    simp only [doubles,hi,↓reduceIte,apply_ite Int.natAbs,Int.natAbs_zero,← sum_filter,
      filter_mem_eq_inter,univ_inter]
    simp [he]
  · have he := card_erase_of_mem (mem_compl.mpr hi)
    rw [hn,Nat.add_sub_cancel] at he
    simp only [doubles,hi,↓reduceIte,apply_ite Int.natAbs,Int.natAbs_zero,← sum_filter,
      filter_mem_eq_inter,univ_inter]
    simp [he]

theorem zero_sum (hp : #P=d+1) (hn : #Pᶜ=d+1) (M : ℕ) :
    (∑ i, singles P M i) = 0 := by
  rw [two_levels (singles P M) (-(M:ℤ)) (M:ℤ) hp hn
    (fun i hi => ite_eq_left hi) (fun i hi => ite_eq_right (mem_compl.mp hi))]
  simp

def packed (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (he : r = 2*(M+d*N)) (hs : (d+1)*(r+N) ≤ D) : Use n d r D P where
  M := M
  N := N
  T := 0
  size := by
    rw [he] at hs
    exact (le_of_eq (by ring)).trans hs
  x := singles P M
  y := doubles P N
  c := 0
  z := 0
  xlim i := by unfold singles;split <;> omega
  ylim i j := by unfold doubles;split <;> split <;> omega
  zlim := by simp
  flip i j := by
    by_cases hi : i ∈ P <;> by_cases hj : j ∈ P <;>
      simp [doubles,hi,hj,ne_comm]
  diag i := by simp [doubles]
  offset := by simp_rw [block_row hp hn,zero_sum hp hn];ring
  row i := by
    rw [block_row hp hn]
    by_cases hi : i ∈ P <;> simp [singles,he,hi]
    ring

theorem packed_grade (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (he : r = 2*(M+d*N)) (hs : (d+1)*(r+N) ≤ D) :
    netCost (packed hp hn he hs) + (d+1)*d*N = (d+1)*r := by
  have hsize := card_add_card_compl P
  rw [hp,hn,Fintype.card_fin] at hsize
  have hh (i : Fin n) : (singles P M i).natAbs = M := by
    unfold singles
    split <;> simp
  simp only [netCost,packed,hh,block_abs hp hn,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,Int.natAbs_zero,add_zero]
  rw [← hsize,he,show (d+1+(d+1))*(d*N)=2*((d+1)*d*N) by ring]
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  ring

theorem exact_segment (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (he : r = 2*(M+d*N)) (hs : (d+1)*(r+N) ≤ D) (hl : D < (d+1)*(r+N+1)) :
    Joint d r D k P ↔ (d+1)*r ≤ k + (d+1)*d*N := by
  refine ⟨trade_bound hp hn hl,fun hk => ⟨packed hp hn he hs,?_⟩⟩
  rw [← packed_grade hp hn he hs] at hk
  omega

theorem ten_segment {P : Finset (Fin 10)} (hp : #P=5) (a : ℕ) (hi : N ≤ a)
    (hs : 40*a+5*N ≤ D) (hl : D < 40*a+5*(N+1)) :
    Joint 4 (8*a) D k P ↔ 40*a ≤ k+20*N := by
  have hn : #Pᶜ=5 := by rw [card_compl,Fintype.card_fin,hp]
  exact (exact_segment (d:=4) (r:=8*a) (M:=4*(a-N)) (N:=N) hp hn (by omega)
    (by omega) (by omega)).trans (by omega)

end SymCost
