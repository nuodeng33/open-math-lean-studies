module

public import RankCompetition.TR05.JetTerminalNetParts
public import RankCompetition.TR05.JetTerminalPlain

/-!
Fill the unused corner of a receiving row after realizing the primary positions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
namespace Net
variable {D : Net I} {i : I} {z : I → Seed (Fin a) (Fin b)}
    {M : D.Room i (Fin a) (Fin b)}

theorem View.receipt (h : D.View i z M) (Q : ↥(D.F i) → Finset (Fin a))
    {X : ↥(D.F i) → ℕ → Fin a} {Y : ↥(D.F i) → ℕ → Fin b}
    (hX : ∀ s x, x ∉ Q s → ∃ p < D.n s.val, X s p = x)
    (hz : ∀ s : ↥(D.F i), z s.val = sample (X s) (Y s) (D.n s.val)) :
    Paid M Q := by
  intro s x hx q
  obtain ⟨p,hp,rfl⟩ := hX s x hx
  have hw := h.ticket s p hp q
  rw [hz s,read_x _ _ hp,at_cell] at hw
  exact hw

theorem View.add_pieces (h : D.View i z M) (ha : 0<a) (hb : 0<b)
    {Q : ↥(D.F i) → Finset (Fin a)} (hp : Paid M Q) (hN : 0<D.n i)
    (h₀ : ∀ s, ∀ x ∈ Q s, upto (dx (z i)) (D.n i-1) x = 0)
    (hu : 0<u) (d : Fin (u-1) → ℕ) (hd : ∀ l, 1 ≤ d l ∧ d l+1 < D.n i)
    (hz : ∀ l s, ∀ x ∈ Q s, upto (dx (z i)) (D.n i-1-d l) x = 0)
    (hk : k ≤ a-D.n (D.f i)) (hl : L ≤ b)
    (hst : Stock (back M) r (fun x t => a-D.n (D.f i) ≤ x.val ∨ L ≤ t.val))
    (hi : LinearIndependent ℝ (fun l : Index (D.n i) u => fun p : Fin k × Fin L =>
      piece (z i) (D.n i) d l (early ha 0 p.1.val,early hb 0 p.2.val))) :
    r + (D.n i*u+1) ≤ finrank ℝ (back M) := by
  have hj := h.pieces hp h₀ hN d hd hz
  have he : Fintype.card (Index (D.n i) u) = D.n i*u+1 := by
    simp only [Index,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    rw [Nat.sub_add_cancel (by omega),mul_comm u]
  rw [← he]
  refine gain _ hst _ (fun p : Fin k × Fin L => (early ha 0 p.1.val,early hb 0 p.2.val)) hj ?_ hi
  intro p
  simp only [early,zero_add,Nat.mod_eq_of_lt (by omega : p.1.val<a),
    Nat.mod_eq_of_lt (by omega : p.2.val<b)]
  omega

theorem Valid.assign [Fintype I] (H : D.Valid a b r) (i : I)
    {Z : Type} [Zero Z] (u v : Z) (w : ↥(D.F i) → Z) :
    ∃ z : I → Z, z i = u ∧ z (D.f i) = v ∧
      (∀ s : ↥(D.F i), z s.val = w s) ∧ ∀ s ∉ D.keep i, z s = 0 := by
  let z := fun s => if h : s∈D.F i then w ⟨s,h⟩ else
    if s=i then u else if s=D.f i then v else 0
  refine ⟨z,by simp [z,H.own i],by simp [z,H.other i,H.diff i],?_,?_⟩
  · exact fun s => by simp [z,s.property]
  intro s hs
  simp only [keep,mem_insert,not_or] at hs
  simp [z,hs.1,hs.2.1,hs.2.2]

end Net

end Terminal

end RankCompetition.TR05.Jet
