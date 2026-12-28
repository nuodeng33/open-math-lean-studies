module

public import LogRank.SelectorBarrier

/-! Partial binary labels on the cells of a single color.
A class of compatible cells gives an all-correct Cartesian hull.
No protocol or shared certificate is assumed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

abbrev Cell (f : X → Y → Bool) (b : Bool) := {z : X × Y // f z.1 z.2 = b}

def Guards (f : X → Y → Bool) (b : Bool) (P : Cell f b → Fin m → Bool → Prop) :=
  ∀ z w, Compatible P z w → f z.val.1 w.val.2 = b

def Dim {Z : Type} [Fintype Z] (P : Z → Fin m → Bool → Prop) (d : ℕ) :=
  ∀ D, Shattered P univ D → D.card ≤ d

def fee (m d : ℕ) := height (m+1)*(height (m+1)*d+1)

theorem hull (p : Cell f b → Fin k)
    (h : ∀ z w, p z = p w → f z.val.1 w.val.2 = b) :
    Covers f b k := by
  refine ⟨fun i => {x | ∃ z, p z = i ∧ z.val.1 = x},
    fun i => {y | ∃ z, p z = i ∧ z.val.2 = y},fun x y => ?_⟩
  constructor
  · intro he
    let z : Cell f b := ⟨(x,y),he⟩
    exact ⟨p z,⟨z,rfl,rfl⟩,z,rfl,rfl⟩
  rintro ⟨i,⟨z,hz,rfl⟩,w,hw,rfl⟩
  exact h z w (hz.trans hw.symm)

theorem fee_size (m d : ℕ) :
    Fintype.card (Code m (height (m+1)*d+1)) ≤ 2^fee m d := by
  rw [code_size,fee,pow_mul]
  exact Nat.pow_le_pow_left (lt_two_height _).le _

variable [Fintype X] [Fintype Y] {P : Cell f b → Fin m → Bool → Prop}

theorem covers (hp : Consistent P) (hg : Guards f b P) (hd : Dim P d) :
    Covers f b (2^fee m d) := by
  obtain ⟨p,h⟩ := color_vc hp hd
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (α := Code m (height (m+1)*d+1)) (β := Fin (2^fee m d))
    (by rw [Fintype.card_fin]; exact fee_size _ _)
  exact hull (fun z => j (p z)) fun z w he =>
    hg _ _ (h _ (mem_univ _) _ (mem_univ _) (j.injective he))

def Price (f : X → Y → Bool) (b : Bool) (h : ℕ) :=
  ∃ m d, fee m d ≤ h ∧
    ∃ P : Cell f b → Fin m → Bool → Prop, Consistent P ∧ Guards f b P ∧ Dim P d

theorem Price.cover (hp : Price f b h) : Covers f b (2^h) := by
  obtain ⟨m,d,hh,P,he,hp,hd⟩ := hp
  exact (covers he hp hd).mono (Nat.pow_le_pow_right (by decide) hh)

end LogRank.Literals
