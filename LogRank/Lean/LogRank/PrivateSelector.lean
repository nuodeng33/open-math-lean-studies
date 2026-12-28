module

public import LogRank.PublicReferences

/-! A selector over private control bits can represent every
reflexive graph. Reading an address word uses only one data bit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts.Selector

open Finset Address
variable {X : Type} [DecidableEq X] [Fintype X] {g : X → X → Bool}
variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty X] {c : X ↪ (J → Bool)}

def addr (g : X → X → Bool) (v : X) : J ⊕ X → Bool :=
  Sum.elim (fun _ => false) (fun i => g i v)

def word (c : X ↪ (J → Bool)) (v : X) : J ⊕ X → Bool :=
  Sum.elim (c v) (fun _ => true)

def read (c : X ↪ (J → Bool)) (S : Finset (J ⊕ X)) :=
  decide (Sum.inr (Function.invFun c (fun j => decide (Sum.inl j ∈ S))) ∈ S)

def change (i : X) : Finset (J ⊕ X) := {Sum.inr i}

theorem read_control (c : X ↪ (J → Bool)) (v : X) (S : Finset (J ⊕ X))
    (h : ∀ j, Sum.inl j ∉ S) :
    gates (read c) (word c) v S = decide (Sum.inr v ∉ S) := by
  unfold gates shift read
  simp [word,h,Function.leftInverse_invFun c.injective v]

theorem base (c : X ↪ (J → Bool)) (v : X) :
    gates (read c) (word c) v ∅ = true := by
  rw [read_control c v _ (by simp)]
  simp

theorem changed (c : X ↪ (J → Bool)) (v i : X) :
    gates (read c) (word c) v (change i) = decide (v ≠ i) := by
  rw [read_control c v _ (by simp [change])]
  simp [change]

theorem describes (c : X ↪ (J → Bool)) (hg : ∀ x, g x x = true) :
    Changes g (addr g) (gates (read c) (word c)) := by
  refine ⟨base c,fun x y h => Or.inl ⟨change x,by simp [changed],?_⟩⟩
  simp [change,addr,hg,h]

theorem trigger_change (c : X ↪ (J → Bool)) (i : X) :
    Trigger (gates (read c) (word c) i) (change i) := by
  refine ⟨by simp [changed],fun S hs he => ?_⟩
  rw [read_control c i S (fun j hj => by simpa [change] using hs hj)] at he
  simpa [change] using he

def index (c : X ↪ (J → Bool)) (i : X) : Keys (gates (read c) (word c)) :=
  ⟨(i,change i),trigger_change c i⟩

theorem response_lower (c : X ↪ (J → Bool)) :
    Fintype.card X ≤ (bitMatrix (responses (read c) (word c))).rank := by
  have he : bitMatrix (fun v i => responses (read c) (word c) v (index c i)) =
      (1 : Matrix X X ℝ) := by
    ext v i
    simp [responses,failures,key,index,changed,Matrix.one_apply]
  have hh := rank_pullInputs (responses (read c) (word c)) id (index c)
  rw [show bitMatrix (fun v i => responses (read c) (word c) (id v) (index c i)) = _
    from he,Matrix.rank_one] at hh
  exact hh

end LogRank.Contexts.Selector
