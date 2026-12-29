module

public import RankCompetition.TR05.JetClusterMidOddPack

/-!
The low rows precede the high rows. Rotation by the number of low rows
sends each low row to a high row and every remaining high row to a low one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

def size (q s : ℕ) (i : Fin A) := if i.val < A-s then q else q+1

namespace Bounds

variable (H : Bounds A q s)

include H in
theorem total : (∑ i : Fin A, size q s i) = A*q+s := by
  let e : {i : Fin A // i.val < A-s} ≃ Fin (A-s) :=
    ⟨fun i => ⟨i.val.val,i.property⟩,fun i => ⟨i.castLE (Nat.sub_le _ _),i.isLt⟩,
      fun _ => rfl,fun _ => rfl⟩
  have hc := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fin] at hc
  have h (i : Fin A) : size q s i + (if i.val < A-s then 1 else 0) = q+1 := by
    unfold size
    split <;> omega
  have he := sum_congr (s₁:=univ) rfl (fun i _ => h i)
  rw [sum_add_distrib,← sum_filter] at he
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_add,mul_one,hc] at he
  have := H.short
  omega

def rotate : Equiv.Perm (Fin A) where
  toFun i := ⟨if i.val<s then i.val+(A-s) else i.val-s,by
    have := H.short
    have := H.pos
    split <;> omega⟩
  invFun i := ⟨if i.val<A-s then i.val+s else i.val-(A-s),by
    have := H.short
    split <;> omega⟩
  left_inv i := by
    apply Fin.ext
    have := H.short
    dsimp only
    split_ifs <;> omega
  right_inv i := by
    apply Fin.ext
    have := H.short
    dsimp only
    split_ifs <;> omega

theorem step (i : Fin A) :
    (H.rotate i).val = if i.val<s then i.val+(A-s) else i.val-s := rfl

theorem turn (i : Fin A) : H.rotate i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  have := H.pos
  have := H.short
  rw [step] at he
  split at he <;> omega

end Bounds

abbrev Flights (A : ℕ) := Fin A → Fin A → Packet

def sent (P : Flights A) (i : Fin A) := ∑ j, (P i j).mass
def saved (P : Flights A) (i : Fin A) := ∑ j, (P i j).gain
def received (P : Flights A) (j : Fin A) := ∑ i, (P i j).mass
def bill (P : Flights A) (j : Fin A) := ∑ i, (P i j).cost

structure Fits (H : Bounds A q s) (P : Flights A) : Prop where
  apart : ∀ i j, 0 < (P i j).mass → j ≠ i ∧ j ≠ H.rotate i
  limit : ∀ i, sent P i ≤ size q s i
  high : ∀ i, A-s ≤ i.val → i.val < s → sent P i = q+1 ∧ s ≤ saved P i + 2
  width : ∀ j, received P j ≤ 2*q+1-size q s j
  low : ∀ j, j.val < A-s → bill P j ≤ q+(A-s)
  middle : ∀ i, i.val < A-s → bill P (H.rotate i)+s ≤ q+1+sent P i+saved P i
  top : ∀ j, 2*(A-s) ≤ j.val → bill P j = 0

end RankCompetition.TR05.Jet.Cluster.MidOdd
