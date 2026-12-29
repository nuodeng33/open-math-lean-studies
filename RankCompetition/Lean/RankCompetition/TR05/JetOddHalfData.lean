module

public import RankCompetition.TR05.JetTerminalFlexData

/-!
Arrange the short rows first. A half-turn goes from a short to a long
row or conversely, except for one long-to-long transition. The second
turn selects the terminal receiver.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.OddHalf

variable {l q : ℕ}

def forward (i : Fin (2*l+1)) : Fin (2*l+1) :=
  ⟨if i.val ≤ l then i.val+l else i.val-(l+1),by split <;> omega⟩

def reverse (i : Fin (2*l+1)) : Fin (2*l+1) :=
  ⟨if i.val < l then i.val+(l+1) else i.val-l,by split <;> omega⟩

def turn (l : ℕ) : Equiv.Perm (Fin (2*l+1)) where
  toFun := forward
  invFun := reverse
  left_inv := by
    intro i
    apply Fin.ext
    simp only [forward,reverse]
    split_ifs <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    simp only [forward,reverse]
    split_ifs <;> omega

theorem first (hl : 0 < l) (i : Fin (2*l+1)) : turn l i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  change (forward i).val = i.val at he
  simp only [forward] at he
  split at he <;> omega

theorem second (hl : 0 < l) (i : Fin (2*l+1)) : turn l (turn l i) ≠ i := by
  intro h
  have he := congrArg Fin.val h
  change (forward (forward i)).val = i.val at he
  simp only [forward] at he
  split_ifs at he <;> omega

def size (q : ℕ) (i : Fin (2*l+1)) := if i.val < l then q else q+1

def net (l q : ℕ) : Net (Fin (2*l+1)) :=
  ⟨size q,fun i => {turn l i},(turn l).trans (turn l)⟩

theorem incoming (i : Fin (2*l+1)) : (net l q).inputs i = {turn l i} := by
  ext j
  simp [Net.inputs,net,eq_comm]

theorem slot (i : Fin (2*l+1)) : (net l q).slots i = size q (turn l i) := by
  rw [Net.slots,incoming,sum_singleton]
  rfl

theorem bounds (i : Fin (2*l+1)) : q ≤ size q i ∧ size q i ≤ q+1 := by
  unfold size
  split <;> omega

theorem crossed (i : Fin (2*l+1)) : 2*q+1 ≤ size q i + size q (turn l i) := by
  change 2*q+1 ≤ size q i + size q (forward i)
  simp only [size,forward]
  split_ifs <;> omega

theorem primary (i : Fin (2*l+1)) :
    (net l q).cost (2*q+1) i = 2*q+1-size q (turn l i)-1 := by
  simp [Net.cost,net]

private theorem count (l : ℕ) :
    (∑ i : Fin (2*l+1), if i.val < l then 1 else 0) = l := by
  let e : {i : Fin (2*l+1) // i.val < l} ≃ Fin l :=
    ⟨fun i => ⟨i.val.val,i.property⟩,fun i => ⟨i.castLE (by omega),i.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fin] at h
  rw [← sum_filter]
  simpa using h

theorem mass (l q : ℕ) : (∑ i, (net l q).n i) = (2*l+1)*q+l+1 := by
  have h (i : Fin (2*l+1)) : size q i + (if i.val < l then 1 else 0) = q+1 := by
    unfold size
    split <;> omega
  have he := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rw [sum_add_distrib,count] at he
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_add,mul_one] at he
  change (∑ i : Fin (2*l+1), size q i) = _
  omega

end RankCompetition.TR05.Jet.Terminal.OddHalf
