module

public import LogRank.PledgeCode

/-! Errors belonging to different cylinders need not coincide. Only
one witness per padded pattern is used to build the common exception set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pledge

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid Latch Glide Literals Oracle
variable {X Y I J : Type} {f : X → Y → Bool} {a d h k m n r s t u R : ℕ}
variable {l : Fin r ↪ X} {C : I → Y → Bool} {g : Y → Bool} {D : Finset (Finset Y)}
variable {i : Fin r} {j z : J}

variable [Fintype Y]

theorem merge (hr : 64 ≤ r) (hk : k ≤ r)
    (hs : n*(1+r^(2*k)) ≤ s) (hw : Individual f l C k s g) :
    Covered f l C k n g := by
  obtain ⟨E,he,h⟩ := hw
  let U := useful f l C g k s
  have hu : U.card ≤ r^(2*k) := (card_le_univ _).trans (number (by omega))
  have hm (p : ↥U) : ∃ i, s*(mistakes f l g (C i) p.val).card ≤ Fintype.card Y :=
    (mem_filter.mp p.property).2
  choose j hj using hm
  let T (p : ↥U) := mistakes f l g (C (j p)) p.val
  let D := E ∪ univ.biUnion T
  have hd : s*(univ.biUnion T).card ≤ r^(2*k)*Fintype.card Y := by
    apply (Nat.mul_le_mul_left _ card_biUnion_le).trans
    rw [mul_sum]
    apply (sum_le_sum (s:=univ) fun p _ => hj p).trans
    rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hu
  have hn' : n*D.card ≤ Fintype.card Y := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 1+r^(2*k))
    rw [← mul_assoc,mul_comm _ n]
    apply (Nat.mul_le_mul_right _ hs).trans
    apply (Nat.mul_le_mul_left _ (card_union_le ..)).trans
    rw [mul_add,add_mul,one_mul]
    exact Nat.add_le_add he hd
  refine ⟨D,hn',fun y hy => ?_⟩
  obtain ⟨i,S,hS,hi⟩ := h y (fun h' => hy (mem_union_left _ h'))
  obtain ⟨p,hp,ha⟩ := pad f l y S hS hk
  have hU : p ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,i,le_trans ?_ hi⟩
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro z hz
    obtain ⟨hz₀,hz₁,hz₂⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz₀,ha z hz₁,hz₂⟩
  let q : ↥U := ⟨p,hU⟩
  refine ⟨j q,univ.image p.1,card_image_le.trans (by simp),fun z hz he' => ?_⟩
  by_contra hbad
  apply hz
  apply mem_union_right
  refine mem_biUnion.mpr ⟨q,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_,hbad⟩⟩
  exact fun a => (he' _ (mem_image_of_mem p.1 (mem_univ a))).trans (hp a)

def allowance (r m k : ℕ) := r^(2*m+10*k+9)

theorem independent (hr : 64 ≤ r) (hk : k ≤ r)
    (hw : Individual f l C k (allowance r m k) g) :
    Covered f l C k (Oracle.price r m k) g := by
  have hh : 1+r^(2*k) ≤ r^(2*k+1) := by
    have he : 1 ≤ r^(2*k) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith only [hr,he]
  apply merge hr hk _ hw
  rw [Oracle.price,allowance,show 2*m+10*k+9 = 2*m+8*k+8+(2*k+1) by omega,pow_add r (2*m+8*k+8)]
  exact Nat.mul_le_mul_left _ hh

end LogRank.Pledge
