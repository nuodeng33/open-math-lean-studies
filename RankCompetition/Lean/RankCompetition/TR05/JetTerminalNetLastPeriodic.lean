module

public import RankCompetition.TR05.JetTerminalNetLastReceipt

/-!
Assemble the constant-sum window. The balanced sizes and the common numerical
bounds give all the data required by the network theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Window

variable {A B C r G H M R p u : ℕ}

variable (ha : 3 ≤ A) (hg : G+1 < A) (Q : Bounds A B C r G)

include ha in
theorem enough (i : Fin A) : Q.u+2 ≤ B-sizes A r i := by
  have hw := Q.width
  have he := Q.spatial
  have hs := single ha r i
  have hx : Duo.residue r (Duo.turn ha i) < A := Nat.mod_lt _ (by omega)
  have ht : sizes A r i+(Q.u+1) < B := by
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    rw [mul_add, mul_add A Q.u 1, mul_one]
    rw [mul_add, mul_two] at hw
    omega
  omega

include ha in
theorem arm_case (i : Fin A) :
    2 ≤ G ∨ (∀ j k, sizes A r j=sizes A r k) ∨ (sizes A r i ≤ Q.M ∧ 0 < Q.u) := by
  rcases Q.arms with h|h|⟨h,h'⟩
  · exact .inl h
  · exact .inr (.inl (uniform r h))
  · refine .inr (.inr ⟨Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a:=A) ?_),h'⟩)
    have hw := Q.omitted
    have hs := single ha r i
    have hx : Duo.residue r (Duo.turn ha i) < A := Nat.mod_lt _ (by omega)
    have hm := Nat.mul_le_mul_right r (by omega : 1 ≤ A-G-2)
    rw [one_mul] at hm
    rw [Nat.mul_succ]
    omega

include Q in
theorem receipt (hG : 1 ≤ G) (i : Fin A) : Last.Row (route ha r hg) i B C := by
  let D := route ha r hg
  have hw := enough ha Q
  have hsum := periodic ha r hg Q.window i
  refine row D i Q hG (total ha r) (card ha hg _ i) (own ha hg _ i) (other ha hg _ i)
    (diff ha hg _ i) hsum.1 hw (near r) (arm_case ha Q i) ?_
  have he := Q.spatial
  have hm := hsum.2
  have hi := hw (D.f i)
  have hx (j : Fin A) : Duo.residue r j < A := Nat.mod_lt _ (by omega)
  have hk : A*(B-D.n (D.f i))+Duo.residue r i = Q.H+Duo.residue r (D.f i) := by
    change A*sizes A r (D.f i)+Duo.residue r (D.f i) = r+Duo.residue r i at hm
    change A*(B-sizes A r (D.f i))+_ = _
    rw [Nat.mul_sub]
    have h₀ := Nat.mul_le_mul_left A (by omega : sizes A r (D.f i) ≤ B)
    omega
  refine strict (by omega) Q.width Q.majority Q.room Q.omitted ?_
    (hx _) (hx _) hk (single ha r i)
  exact Q.slack.imp_right fun h => zero_digit r h i

include Q in
theorem valid (hG : 1 ≤ G) (hr : A < r) : (route ha r hg).Valid B C r := by
  have hrow := receipt ha hg Q hG
  have hs (i) : sizes A r i < B := by have := enough ha Q i; omega
  have hp (i) : 0 < sizes A r i := by
    have hz := single ha r i
    have hx : Duo.residue r i < A := Nat.mod_lt _ (by omega)
    by_contra! he
    rw [show sizes A r i = 0 by omega,mul_zero] at hz
    omega
  exact ⟨total ha r,by rw [Fintype.card_fin];exact hr,hp,hs,diff ha hg _,own ha hg _,
    other ha hg _,recv ha hg _,fun i => (hrow i).slots,fun i => (hrow i).left,
    fun i => (hrow i).active,fun i => (hrow i).extra,fun i => (hrow i).capacity,
    fun i => (hrow i).total⟩

end Window

theorem periodic_strip {A B C r G : ℕ} (ha : 3 ≤ A) (hab : A ≤ B) (hbc : B ≤ C)
    (hcr : C < r) (hd : r*(A+B+C-2) ≤ A*B*C) (hg : 1 ≤ G) (he : G+1 < A)
    (hw : A ∣ (G+2)*r)
    (hl : G*(A*B-r-A)+2*A ≤ r) (hu : r ≤ (G+1)*(A*B-r-A)+A)
    (hs : A*(A-G-1) ≤ A*B-r ∨ A ∣ r)
    (ht : 2 ≤ G ∨ A ∣ r ∨ (G+2 < A ∧ r < (G+1)*(A*B-r-A)+A)) :
    ∃ D : Net (Fin A), D.Valid B C r := by
  obtain ⟨Q⟩ := Window.budget ha hab hcr hd hg he hw hl hu hs ht
  exact ⟨_,Window.valid ha he Q hg ((hab.trans hbc).trans_lt hcr)⟩

end RankCompetition.TR05.Jet.Terminal
