import SymCostWeylExact

namespace SymCost
open Finset
variable {n b A B r k : ℕ} {P : Finset (Fin n)}

theorem no_readout (ha : #P = A) (hb : #Pᶜ = B) (hA : 0<A) (hB : 0<B)
    (hT : Threshold n 0 b) (hr : 0<r) : ¬ WeylWitness P b r k := by
  intro hw
  obtain ⟨q,hq,_⟩ := to_boxes hT ha hb hA hB hw
  simp only [RectCap.balance,zero_mul,Nat.zero_div,add_zero] at hq
  omega

theorem one_pair_capacity (hB : 0<B) (r q : ℕ) :
    RectCap.balance 1 B 1 r q ↔ r-r/(B+1) ≤ q := by
  unfold RectCap.balance
  rw [one_mul,Nat.div_one]
  by_cases h : q ≤ r
  · have hh : r ≤ q + q/B ↔ r-q ≤ q/B := by omega
    have he : r-r/(B+1) ≤ q ↔ r-q ≤ r/(B+1) := by omega
    rw [hh,he,Nat.le_div_iff_mul_le hB,Nat.le_div_iff_mul_le (by omega),
      Nat.mul_add,mul_one]
    omega
  · exact iff_of_true ((le_of_not_ge h).trans (Nat.le_add_right _ _))
      ((Nat.sub_le _ _).trans (le_of_not_ge h))

theorem pair_price (hB : 0<B) (ha : #P = 2) (hb : #Pᶜ = B+1)
    (hw : n ≤ b) (hT : Threshold n 1 b) :
    WeylWitness P b r k ↔ r+2*(r-r/(B+1)) ≤ k := by
  have hw' : n.choose 1 ≤ b := by simpa using hw
  rw [exact_weyl (A:=1) ha hb (by decide) hB (by decide) hw' hT]
  simp only [one_pair_capacity hB]
  constructor
  · rintro ⟨q,he,hk⟩
    omega
  · intro h
    exact ⟨_,le_rfl,h⟩

theorem ten_small {P : Finset (Fin 10)} (hp : #P = 5) (hb : b ≤ 9)
    (hr : 0<r) : ¬ WeylWitness P b r k := by
  have ht : Threshold 10 0 b :=
    ⟨lt_of_le_of_lt hb (by decide),fun _ =>
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hb) (by decide)⟩
  exact no_readout hp (show #Pᶜ = 5 by rw [card_compl,Fintype.card_fin,hp])
    (by decide) (by decide) ht hr

theorem ten_single_exact {P : Finset (Fin 10)} (hp : #P = 5) (hb : 10 ≤ b) (hc : b ≤ 44) :
    WeylWitness P b r k ↔ r+8*((r+1)/2) ≤ k := by
  refine ⟨ten_one hp hc,?_⟩
  intro hk
  have hn : #Pᶜ = 5 := by rw [card_compl,Fintype.card_fin,hp]
  refine build_weyl (A:=4) (B:=4) (t:=1) (q:=4*((r+1)/2)) hp hn (by decide)
    (by decide) (by decide) (by simpa using hb) ?_ (by omega)
  unfold RectCap.balance
  omega

theorem ten_double_exact {P : Finset (Fin 10)} (hp : #P = 5) (hb : 45 ≤ b) (hc : b ≤ 119) :
    WeylWitness P b r k ↔ RectCap.price r ≤ k := by
  refine ⟨ten_two hp hc,?_⟩
  intro hk
  have hn : #Pᶜ = 5 := by rw [card_compl,Fintype.card_fin,hp]
  obtain ⟨q,hq,hkq⟩ := (RectCap.lowest_ten r k).mpr hk
  exact build_weyl (A:=3) (B:=3) (t:=2) hp hn (by decide) (by decide) (by decide)
    ((show Nat.choose 10 2 ≤ 45 by decide).trans hb)
    ((RectCap.exactTest _ _ _ _ _ (by decide) (by decide)).mp hq) hkq

theorem ten_triple_exact {P : Finset (Fin 10)} (hp : #P = 5) (hb : 120 ≤ b) (hc : b ≤ 125) :
    WeylWitness P b r k ↔ r+2*((2*((r+1)/2)+2)/3) ≤ k := by
  have ht : Threshold 10 3 b :=
    ⟨lt_of_le_of_lt hc (by decide),fun _ =>
      lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) (by decide)⟩
  have hn : #Pᶜ = 5 := by rw [card_compl,Fintype.card_fin,hp]
  rw [exact_weyl (A:=2) (B:=2) hp hn (by decide) (by decide) (by decide)
    ((show Nat.choose 10 3 ≤ 120 by decide).trans hb) ht]
  simp only [RectCap.balance]
  constructor
  · rintro ⟨q,hq,hk⟩
    omega
  · intro hk
    exact ⟨(2*((r+1)/2)+2)/3,by omega,hk⟩

theorem four_steps {P : Finset (Fin 10)} (hp : #P = 5) (hb : 45 ≤ b) (hc : b ≤ 119)
    (a : ℕ) :
    (WeylWitness P b (4*a) k ↔ 10*a ≤ k) ∧
    (WeylWitness P b (4*a+1) k ↔ 10*a+5 ≤ k) ∧
    (WeylWitness P b (4*a+2) k ↔ 10*a+6 ≤ k) ∧
    (WeylWitness P b (4*a+3) k ↔ 10*a+9 ≤ k) := by
  obtain ⟨h0,h1,h2,h3⟩ := RectCap.jump a
  simp only [ten_double_exact hp hb hc,h0,h1,h2,h3,and_self]

end SymCost
