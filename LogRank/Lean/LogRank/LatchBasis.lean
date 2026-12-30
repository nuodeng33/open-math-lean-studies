module

public import LogRank.LatchGuard

/-! Choose the basis after specifying a family of regions. It works
for every two regions, every two words and every ordering of the probes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

open LogRank.Bracket

def budget (h u m t : ℕ) := 8*(h*(u+6*t+2*m+6))

variable [Fintype X] [Fintype Y]

def Locked (f : X → Y → Bool) (D : Finset (Finset Y)) (l : Fin r ↪ X) (t n : ℕ) :=
  ∀ e : Fin (t+1) ↪ Fin r, ∀ A ∈ D, ∀ B ∈ D, ∀ b c : Fin t → Bool, Safe f A B b c n (l ∘ e)

theorem basis (hc : Stable f d a) (hr : 64 ≤ (bitMatrix f).rank)
    (hr' : (bitMatrix f).rank < 2^h) (ht : t+1 ≤ (bitMatrix f).rank)
    (ha : budget h u m t ≤ a) {D : Finset (Finset Y)}
    (hd : D.card ≤ (bitMatrix f).rank^m)
    (hw : ∀ A ∈ D, Fintype.card Y ≤ (bitMatrix f).rank^u*A.card) :
    let r := (bitMatrix f).rank
    ∃ l : Fin r ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      Locked f D l t (r^(fee u t+3)) := by
  let r := (bitMatrix f).rank
  let V := ↥D × (Fin t → Bool)
  have hV : Fintype.card V ≤ r^(m+t) := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul hd (Nat.pow_le_pow_left (by unfold r;omega) _)
  have hi : Fintype.card (V × V) ≤ r^(2*(m+t)) := by
    rw [Fintype.card_prod,two_mul,pow_add]
    exact Nat.mul_le_mul hV hV
  let P (i : V × V) := Safe f i.1.1.val i.2.1.val i.1.2 i.2.2 (r^(fee u t+3))
  have ha' : 8*(h*(fee u t+2+(2*(t+1)+2*(m+t)+1+1))) ≤ a := by
    rw [show fee u t+2+(2*(t+1)+2*(m+t)+1+1) = u+6*t+2*m+6 by unfold fee;omega]
    exact ha
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => by rw [hz,pow_zero] at hr';omega
  have hp : 0 < a := (by unfold budget;positivity : 0 < budget h u m t).trans_le ha
  obtain ⟨l,hl,he⟩ := SpanList.simultaneously hc hp (by omega) ht hi P
    (fun i => guard hc hr hr' (by omega) ha'
      (hw _ i.1.1.property) (hw _ i.2.1.property) i.1.2 i.2.2)
  exact ⟨l,hl,fun e A hA B hB b c => he e ((⟨A,hA⟩,b),(⟨B,hB⟩,c))⟩

end LogRank.Latch
