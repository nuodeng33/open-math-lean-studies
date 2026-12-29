module

public import LogRank.VolumeClip
public import LogRank.StableSelection
public import LogRank.EvasiveWitness

/-! Per subtable the price can be spent either on an index loss or on local communication. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Volume

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real


open Subtable

def Piece [Fintype X] [Fintype Y] (g : X → Y → Bool) (c : ℕ) :=
  ∃ (A : Finset X) (B : Finset Y) (h d : ℕ),
    Fintype.card X ≤ 2^h*A.card ∧ Fintype.card Y ≤ 2^h*B.card ∧
    h+d+1 ≤ c ∧ Computes (cut g A B) d

def Each (g : X → Y → Bool) (c : ℕ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : I ↪ X) (e : J ↪ Y), Piece (fun i j => g (l i) (e j)) c

variable {g : X → Y → Bool}

theorem Each.restrict (h : Each g c) (l : I ↪ X) (e : J ↪ Y) :
    Each (fun i j => g (l i) (e j)) c :=
  fun a b => h (a.trans l) (b.trans e)

theorem Each.swap (h : Each g c) : Each (Function.swap g) c := by
  intro I J _ _ _ _ l e
  obtain ⟨A,B,q,d,ha,hb,hu,he⟩ := h e l
  exact ⟨B,A,q,d,hb,ha,hu,he.swap⟩

theorem extend_cells {A : Finset X} {B : Finset Y} {S : Finset ↥A} {T : Finset ↥B}
    {z : Bool} (he : ∀ i ∈ S, ∀ j ∈ T, cut g A B i j = z) :
    ∀ i ∈ ambient S, ∀ j ∈ ambient T, g i j = z := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := mem_ambient.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_ambient.mp hj
  exact he x hx y hy

theorem Piece.mono_block [Fintype X] [Fintype Y] (h : Piece g c) :
    ∃ (U : Finset X) (V : Finset Y), Fintype.card X ≤ 2^c*U.card ∧ Fintype.card Y ≤ 2^c*V.card ∧
      ∃ z, ∀ i ∈ U, ∀ j ∈ V, g i j = z := by
  obtain ⟨A,B,q,d,ha,hb,hu,he⟩ := h
  obtain ⟨S,_,T,_,hs,ht,z,hh⟩ := large_block_of_covers (Nat.two_pow_pos _)
    (he.covers false) (he.covers true) univ univ
  rw [card_univ,Fintype.card_coe,← mul_two,← pow_succ] at hs ht
  have hp : 2^q*2^(d+1) ≤ 2^c := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨ambient S,ambient T,?_,?_,z,extend_cells hh⟩
  · rw [stable_ambient_card]
    apply ha.trans
    exact (Nat.mul_le_mul_left _ hs).trans (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hp)
  rw [stable_ambient_card]
  exact hb.trans ((Nat.mul_le_mul_left _ ht).trans
    (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hp))

end LogRank.Volume
