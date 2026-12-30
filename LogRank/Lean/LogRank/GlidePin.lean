module

public import LogRank.GlideSix

/-! The change across the two selected words fixes the rounding rule
on every four-point test. It therefore fixes a single literal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Glide

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {g : Y → Bool} {δ : ℝ}
variable {l : Fin t → X} {c : (Fin t → Bool) → ℝ}

open Literals

theorem six_count {α : Type} [DecidableEq α] (a b c d e f : α) :
    ({a,b,c,d,e,f} : Finset α).card ≤ 6 := by
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  apply Nat.succ_le_succ
  apply (card_insert_le ..).trans
  simp

theorem fix_bit {u : ℝ} {p q z : Fin t → Bool} (h : 1/2 < c q-c p)
    (hp : ∃ e, |bit e-(u+c p)| < 1/4) (hq : ∃ e, |bit e-(u+c q)| < 1/4)
    (hz : ∃ e, |bit e-(u+c z)| < 1/4) :
    |bit (step c p z)-(u+c z)| < 1/4 := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  obtain ⟨e,he⟩ := hz
  have hh := (ordered h hi hj).1
  rw [hh] at hi
  rwa [decode hi he]

variable [Fintype Y] [Nonempty Y] {p q : Fin t → Bool}

theorem law (hr : 64 ≤ r) (hd : δ < 1/4)
    (h : ∀ b, thin r*(far (fun y => v y+c b) δ).card < 3*Fintype.card Y)
    (hc : AffineWords c) (hs : 1/2 < c q-c p) :
    LocalLaw (step c p) := by
  intro x y z w he
  obtain ⟨u,hu⟩ := realize hr h _ (six_count p q x y z w)
  have hv (b) (hb : b ∈ ({p,q,x,y,z,w} : Finset (Fin t → Bool))) :
      ∃ e : Bool, |bit e-(u+c b)| < 1/4 := by
    obtain ⟨e,hb'⟩ := hu b hb
    exact ⟨e,hb'.trans_lt hd⟩
  apply relation (u:=u) hc (step c p) he <;>
    exact fix_bit hs (hv p (by simp)) (hv q (by simp)) (hv _ (by simp))

theorem projection (hr : 64 ≤ r) (hd : δ < 1/4)
    (h : ∀ b, thin r*(far (fun y => v y+c b) δ).card < 3*Fintype.card Y)
    (hc : AffineWords c) (hs : 1/2 < c q-c p) :
    ∃ i, (∀ w, step c p w = w i) ∨ ∀ w, step c p w = !(w i) := by
  have hl := law hr hd h hc hs
  have hn : step c p (flatWord _ false) ≠ step c p (flatWord _ true) := by
    intro h'
    have he := (constant_law hl h' p).trans (constant_law hl h' q).symm
    norm_num [step,hs] at he
  obtain ⟨i,hi⟩ := local_pin hl hn
  refine ⟨i,?_⟩
  cases ha : step c p (flatWord _ false) <;>
    cases hb : step c p (flatWord _ true) <;> try exact (hn (ha.trans hb.symm)).elim
  · exact .inl (fun w => by rw [hi w];cases w i <;> simp [ha,hb])
  exact .inr (fun w => by rw [hi w];cases w i <;> simp [ha,hb])

end LogRank.Glide
