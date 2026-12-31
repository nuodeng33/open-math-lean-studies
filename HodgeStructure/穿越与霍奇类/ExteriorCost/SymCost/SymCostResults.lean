import SymCostPack

namespace SymCost
open Finset

variable {n j h b k D r B : ℕ} {P : Finset (Fin n)}

theorem probe_and_supply (hn : 2 ≤ n) (hb : n ≤ b) (hc : 2*b < cut n)
    (hp : #P=j+1) (hm : #Pᶜ=h+1) (hl : j ≤ h) :
    (Supplies b P 1 0 k ∧ Nonempty (Probe j h D)) ↔
      1+2*j ≤ k ∧ n+j ≤ D := by
  have he := card_add_card_compl P
  rw [hp,hm,Fintype.card_fin] at he
  rw [first_supply hn hb hc hp hm,min_eq_left hl,probe_exact hl]
  omega

theorem pair_period (hB : 0<B) (ha : #P = 2) (hb : #Pᶜ = B+1)
    (hw : n ≤ b) (hT : Threshold n 1 b) (a v : ℕ) (hv : v<B+1) :
    WeylWitness P b ((B+1)*a+v) k ↔ (3*B+1)*a+3*v ≤ k := by
  rw [pair_price hB ha hb hw hT]
  have he : ((B+1)*a+v)/(B+1)=a := by
    rw [Nat.mul_add_div (by omega : 0<B+1),Nat.div_eq_of_lt hv,add_zero]
  rw [he,Nat.add_mul,one_mul,Nat.add_mul,one_mul,Nat.mul_assoc]
  omega

theorem odd_cut (hn : n%2=1) : cut n=n*(n-1) := by
  rw [cut,ite_eq_right (show n%2 ≠ 0 by omega),min_self]

theorem five_and_seven : cut 5=20 ∧ cut 7=42 := by
  exact ⟨odd_cut (by decide),odd_cut (by decide)⟩

theorem cm_six {P : Finset (Fin 6)} (hp : #P=3) (hb : 6 ≤ b) (hc : b ≤ 9) :
    (Supplies b P 1 0 k ∧ Nonempty (Probe 2 2 D)) ↔ 5 ≤ k ∧ 8 ≤ D :=
  probe_and_supply (by decide) hb (by rw [threshold_six];omega) hp
    (by rw [card_compl,Fintype.card_fin,hp]) le_rfl

theorem independent_ten {P : Finset (Fin 10)} (hp : #P=5)
    (hb : 45 ≤ b) (hc : b ≤ 119) (hr : 0<r) :
    Nonempty (Use 10 4 r (sizeCost 4 r) P) ∧ WeylWitness P b r (RectCap.price r) ∧
      ¬ Joint 4 r (sizeCost 4 r) (RectCap.price r) P := by
  have hn : #Pᶜ=5 := by rw [card_compl,Fintype.card_fin,hp]
  refine ⟨(size_exact hp hn).mpr le_rfl,(ten_double_exact hp hb hc).mpr le_rfl,?_⟩
  rw [joint_minimum hp hn le_rfl]
  unfold grade RectCap.price
  have h1 : 0<(r+1)/2 := by omega
  have h2 : (3*((r+1)/2)+1)/2 ≤ 2*((r+1)/2) := by omega
  have h3 : 2*((r+1)/2) = r+r%2 := by omega
  omega

theorem sharp_ten {P : Finset (Fin 10)} (hp : #P=5) (a : ℕ)
    (hb : 45 ≤ b) (hc : b ≤ 119) :
    (WeylWitness P b (8*a) k ↔ 20*a ≤ k) ∧
    (Joint 4 (8*a) D (20*a) P ↔ 45*a ≤ D) := by
  have hn : #Pᶜ=5 := by rw [card_compl,Fintype.card_fin,hp]
  constructor
  · have ht := (four_steps (k:=k) hp hb hc (2*a)).1
    rw [show 4*(2*a)=8*a by omega,show 10*(2*a)=20*a by omega] at ht
    exact ht
  constructor
  · rintro ⟨w,hw⟩
    have h1 := cost_charge w hp hn
    have h2 := spare_double w hp hn
    omega
  · intro h
    have he : 8*a=2*(0+4*a) := by omega
    have hs : (4+1)*(8*a+a) ≤ D := by omega
    refine ⟨packed hp hn he hs,?_⟩
    have := packed_grade hp hn he hs
    omega

theorem front_gap {P : Finset (Fin 10)} (hp : #P=5) :
    Nonempty (Use 10 4 1 14 P) ∧ WeylWitness P 45 1 5 ∧
      ¬ Nonempty (Diagram 14 5) ∧ Nonempty (Diagram 101 5) := by
  have h := independent_ten (r:=1) hp (b:=45) (by decide) (by decide) (by decide)
  exact ⟨h.1,h.2.1,fun g => (by decide : ¬101 ≤ 14) (frontier.2.2.mp g),
    frontier.2.2.mpr le_rfl⟩

end SymCost
