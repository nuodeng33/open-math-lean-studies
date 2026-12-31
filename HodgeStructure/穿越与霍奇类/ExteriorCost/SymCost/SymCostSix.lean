import SymCostExact

namespace SymCost

open Finset

variable {n b r s k : ℕ} {P : Finset (Fin n)}

theorem small_impossible (hn : 2 < n) (hb : b < n) (hc : 2*b < cut n)
    (hp : P.Nonempty) (hm : Pᶜ.Nonempty) (hs : s < r) :
    ¬ Supplies b P r s k := by
  rintro ⟨lo,hi,hl,hh,ht,_,he⟩
  obtain ⟨i,hpi⟩ := hp
  obtain ⟨j,hmj⟩ := hm
  have hu : cost lo i = cost lo j := by
    rw [cost_entries,cost_entries]
    apply sum_congr rfl
    intro t _
    obtain ⟨_,S,hw,hsize⟩ := hl _ (lo.get_mem t)
    obtain ⟨z,hz⟩ := few_constant hw hn (by omega) (by omega)
    rw [hz i,hz j]
  have ei := he i
  have ej := he j
  rw [ite_eq_left hpi] at ei
  rw [ite_eq_right (mem_compl.mp hmj)] at ej
  have htr : (hi.length : ℚ) < r := by exact_mod_cast (ht.trans_lt hs)
  linarith [(score_limits hi hh i).2,(score_limits hi hh j).1]

theorem asymmetric_price (hs : s ≤ r) :
    Price 1 3 r s k ↔ r + 2*((3*(r-s)+3)/4) ≤ k := by
  constructor
  · rintro ⟨p,q,e,hp,hq⟩
    omega
  · intro h
    refine ⟨(3*(r-s)+3)/4, (r-s)/4, ?_, ?_, ?_⟩ <;> omega

theorem threshold_six : cut 6 = 20 := by decide

theorem six_balanced {P : Finset (Fin 6)} (hp : #P = 3)
    (hb : 6 ≤ b) (hc : b ≤ 9) (hs : s ≤ r) :
    Supplies b P r s k ↔ r + 4*((r-s+1)/2) ≤ k := by
  have hm : #Pᶜ = 3 := by rw [card_compl, Fintype.card_fin,hp]
  exact balanced_supply (A := 2) (by decide) hb (by rw [threshold_six];omega) hp hm hs

theorem six_pair {P : Finset (Fin 6)} (hp : #P = 2)
    (hb : 6 ≤ b) (hc : b ≤ 9) (hs : s ≤ r) :
    Supplies b P r s k ↔ r + 2*((3*(r-s)+3)/4) ≤ k := by
  have hm : #Pᶜ = 4 := by rw [card_compl, Fintype.card_fin,hp]
  exact (exact_supply (A := 1) (B := 3) (by decide) hb
    (by rw [threshold_six];omega) hp hm hs).trans (asymmetric_price hs)

theorem six_sequence {P : Finset (Fin 6)} (hp : #P = 3)
    (hb : 6 ≤ b) (hc : b ≤ 9) (m : ℕ) :
    (Supplies b P (2*m) 0 k ↔ 6*m ≤ k) ∧
    (Supplies b P (2*m+1) 0 k ↔ 6*m+5 ≤ k) := by
  rw [six_balanced hp hb hc (Nat.zero_le _),six_balanced hp hb hc (Nat.zero_le _)]
  omega

theorem six_width {P : Finset (Fin 6)} (hp : #P = 3) (hb : b ≤ 5)
    (hs : s < r) : ¬ Supplies b P r s k := by
  have hm : #Pᶜ = 3 := by rw [card_compl, Fintype.card_fin,hp]
  exact small_impossible (by decide) (by omega) (by rw [threshold_six];omega)
    (card_pos.mp (by omega)) (card_pos.mp (by omega)) hs

end SymCost
