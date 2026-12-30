module

public import LogRank.TurnsHardProjection
public import LogRank.JointAddressEncoding

/-! Eliminate the first message on an indexed table. The retained address
fiber becomes the next sender's set, and the word projection the receiver's set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset
open scoped Classical

variable {X Y : Type} {N w : ℕ} {l : List ℕ} {f : X → Y → Bool}

def indexed (N : ℕ) (f : X → Y → Bool) (u : Fin N → Y) (p : Fin N × X) : Bool :=
  f p.2 (u p.1)

private theorem message_fiber [Fintype X] (m : X → Fin (2^w)) :
    ∃ (i : Fin (2^w)) (U : Finset X), Fintype.card X ≤ 2^w * U.card ∧
      ∀ x ∈ U, m x = i := by
  let A (i : Fin (2^w)) := univ.filter (fun x => m x = i)
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (A i).card) univ_nonempty
  refine ⟨i,A i,?_,fun _ h => (mem_filter.mp h).2⟩
  have h := sum_le_card_nsmul univ (fun j => (A j).card) (A i).card hi
  unfold A at h
  rw [← card_eq_sum_card_fiberwise (f := m) (fun _ _ => mem_univ _),
    card_univ,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact h

theorem Play.drop_first [Fintype X] (hp : Play (w::l) f) :
    ∃ U : Finset X, Fintype.card X ≤ 2^w * U.card ∧
      Play l (fun y (u : ↥U) => f u.val y) := by
  cases hp with
  | send first g next he =>
    obtain ⟨i,U,hU,hi⟩ := message_fiber first
    have h : (fun y (u : ↥U) => g i y u.val) = (fun y (u : ↥U) => f u.val y) := by
      funext y u
      rw [← hi u.val u.property,he]
    exact ⟨U,hU,h ▸ (next i).pull id (Subtype.val : ↥U → X)⟩

variable [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem eliminate (hN : 4*(w+2) < N)
    {S : Finset (Fin N → Y)} {T : Finset (Fin N × X)}
    (hs : Fintype.card (Fin N → Y) ≤ 4*S.card)
    (ht : Fintype.card (Fin N × X) ≤ 2*T.card)
    (hp : Play (w::l) (fun (u : ↥S) (z : ↥T) => indexed N f u.val z.val)) :
    ∃ (A : Finset X) (B : Finset Y), Fintype.card X ≤ 4*A.card ∧
      Fintype.card Y < 2*B.card ∧ Play l (fun (x : ↥A) (y : ↥B) => f x.val y.val) := by
  obtain ⟨U,hU,hplay⟩ := hp.drop_first
  rw [Fintype.card_coe] at hU
  let g (u : ↥U) := u.val.val
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  have hu : Fintype.card (Fin N → Y) ≤ 2^(w+2) * Fintype.card ↥U := by
    rw [Fintype.card_coe,Nat.add_comm w,pow_add,Nat.mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left _ hU)
  have hj : Fintype.card (Fin N) ≤ 2^(1+1) * (JointAddress.large T (1+1)).card :=
    JointAddress.retain (b := 1) ht
  rw [Fintype.card_fin] at hj
  obtain ⟨i,hi,hb⟩ := free_position g hg hu
    (show w+2 < (JointAddress.large T (1+1)).card by omega)
  let A := JointAddress.sectionAt T i
  let B := alphabetAt g i
  let a (x : ↥A) : ↥T := ⟨(i,x.val),JointAddress.in_section x.property⟩
  have hr (y : ↥B) : ∃ u : ↥U, g u i = y.val := by
    obtain ⟨u,_,he⟩ := mem_image.mp y.property
    exact ⟨u,he⟩
  choose b he using hr
  refine ⟨A,B,(mem_filter.mp hi).2,hb,?_⟩
  have h : (fun (x : ↥A) (y : ↥B) => indexed N f (g (b y)) (a x).val) =
      (fun (x : ↥A) (y : ↥B) => f x.val y.val) := by
    funext x y
    change f x.val (g (b y) i) = _
    rw [he]
  rw [← h]
  exact hplay.pull a b

end LogRank.Turns
