module

public import LogRank.FlipTestTagged

/-! Fix both tags inside the common patch to undo even an arbitrary Boolean table of flips. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}
variable [Fintype Z] [Nonempty Z] {f : X → Y → Bool} {l : Z → X} {e : Z → Y}
    {W : Words Z m} {c : Bool} {H : Grid d}

theorem fixed_color (s : SparsePairs f l e c (scale a))
    (hn : t+1 ≤ a) {R : Finset (X × Fin (2^d))} {C : Finset (Y × Fin (2^d))}
    (hp : Relay.Patch (lift f H) R C (t+2))
    (hs : Fintype.card (Tagged Z d) ≤ 2^(14*scale a+18) *
      (univ.filter fun z : Tagged Z d => rowTag l z ∈ R ∧ colTag e z ∈ C).card) : False := by
  let G := univ.filter fun z : Tagged Z d => rowTag l z ∈ R ∧ colTag e z ∈ C
  have hx : G.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    ((Fintype.card_pos (α := Tagged Z d)).trans_le hs))
  obtain ⟨ab,U,hu,he,hb⟩ := Sample.fix_code G hx
    (fun ab z => z.2 = ab) (fun z _ => ⟨z.2,rfl⟩)
  have hh : Fintype.card Z ≤ 2^(14*scale a+18)*U.card := by
    apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Fin (2^d) × Fin (2^d)))
    rw [mul_assoc,mul_comm U.card]
    rw [← Fintype.card_prod]
    exact hs.trans (Nat.mul_le_mul_left _ he)
  obtain ⟨T,hT,ht,rect,hit⟩ := Tally.leaf hp (rowTag l) (colTag e)
    (card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr hx).trans_le he))) (a := c ^^ H ab.1 ab.2) (by
      intro z hz
      obtain ⟨h₁,h₂⟩ := (mem_filter.mp (hu hz)).2
      exact ⟨h₁,h₂,by simp only [rowTag,colTag,lift,s.diag,hb z hz]⟩)
  have hi : Set.InjOn Prod.fst (↑T : Set (Tagged Z d)) := fun i h j h' hg =>
    Prod.ext hg ((hb i (hT h)).trans (hb j (hT h')).symm)
  have hv := s.thin (T.image Prod.fst) (by
    intro x hx y hy
    obtain ⟨i,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hv,rfl⟩ := mem_image.mp hy
    have h := rect.property _ (hit i hu).1 _ (hit j hv).2
    simp only [rowTag,colTag,lift,hb i (hT hu),hb j (hT hv)] at h
    cases he : H ab.1 ab.2 <;> simpa [he] using h)
  rw [card_image_of_injOn hi] at hv
  apply hv.not_ge
  apply (hh.trans (Nat.mul_le_mul_left _ ht)).trans
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (by unfold Nested.price scale; omega))

theorem stop [Fintype X] [Fintype Y] (hr : (commMatrix f).rank ≤ r)
    (s : SparsePairs f l e c (scale a)) (q : Range a r n d m)
    (hW : Fintype.card Z^m ≤ 2^(3*a+5+a*m)*W.card)
    (h : ∀ w ∈ W, easy f l e n d w) : False := by
  have hn := q.min
  obtain _ | t := n
  · omega
  obtain ⟨H,V,hv,hw⟩ := tagged q hW h
  obtain ⟨_,_,hp,hs⟩ := PairedSample.common (lift_cap hr H) q.size hv hw
  apply fixed_color s q.hi hp
  convert hs using 1
  congr 2
  ext z
  simp only [mem_filter]

end LogRank.FlipTest
