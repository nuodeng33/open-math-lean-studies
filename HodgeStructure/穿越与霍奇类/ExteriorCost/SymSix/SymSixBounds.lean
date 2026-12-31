import SymSixSymmetry

namespace SymCost
open Finset

variable {x : Vec 6} {S : Finset (Vec 6)} {T : Finset (Point 6)}

theorem third_site {i j : Fin 6} (_h : i ≠ j) :
    ∃ k : Fin 6, k ≠ i ∧ k ≠ j := by
  have hs : #({i,j} : Finset (Fin 6)) ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0<#({i,j}:Finset (Fin 6))ᶜ by
    rw [card_compl,Fintype.card_fin];omega)
  exact ⟨k,by simpa using hk⟩

theorem twin_bound (hs : T ⊆ cloud 6 3) (hx : Bounded x)
    {i j : Fin 6} (hij : i≠j) (he : x j= -x i)
    (ho : ∀ k, k≠i → k≠j → x k=0) :
    sweep T x ≤ 16 := by
  obtain ⟨k,hki,hkj⟩ := third_site hij
  let A : Point 6 := {i,k}
  let B : Point 6 := {j,k}
  have hA : #A=2 := by simp [A,Ne.symm hki]
  have hB : #B=2 := by simp [B,Ne.symm hkj]
  have h : x = fun u => (x i)/2*vector A u + (-x i)/2*vector B u := by
    funext u
    by_cases ha : u=i
    · subst u;simp [A,B,vector,hij,Ne.symm hki];ring
    by_cases hb : u=j
    · subst u;simp [A,B,vector,he,hij.symm,Ne.symm hkj];ring
    rw [ho _ ha hb]
    simp [A,B,vector,ha,hb]
    split <;> ring
  obtain ⟨C,hC,hc⟩ := choose_side T A (x i) (hx i)
  obtain ⟨D,hD,hd⟩ := choose_side T B (-x i) (by
    rw [← he];exact hx j)
  have h1 := hc.trans (pair_limit hs (by omega))
  have h2 := hd.trans (pair_limit hs (by omega))
  have hz := sweep_linear (vector A) (vector B) (x i/2) (-x i/2) T
  rw [h,hz]
  linarith only [h1,h2]

theorem residual_size (hr : Residual x) (hs : HasSigns x S) :
    30 ≤ #S := by
  by_cases ht : Three x
  · exact three_count ht hs.1
  · exact (residual_two hr ht hs).1

theorem residual_charge (hT : T ⊆ cloud 6 3) (hx : Bounded x)
    (hr : Residual x) (hs : HasSigns x S) (hc : #S ≤ 32) :
    sweep T x ≤ 16 := by
  by_cases ht : Three x
  · obtain ⟨_,_,hij,he,ho⟩ := three_pair hr ht hs hc
    exact twin_bound hT hx hij he ho
  · obtain ⟨A,hA,_,_,hu,hv⟩ := (residual_two hr ht hs).2 hc
    exact two_limit hT hx hA hu hv

end SymCost
