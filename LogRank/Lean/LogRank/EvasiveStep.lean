module

public import LogRank.EvasiveForce
public import LogRank.GreedyProtocol

/-! One input length for each rank gives a protocol at every size and every smaller rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Sparse

def Saves (r n : ℕ) : Prop :=
  ∀ f : Fin (2^n) → Fin (2^n) → Bool, (commMatrix f).rank = r → detCommComplexity f ≤ n

def OneBit : Prop :=
  ∃ A p : ℕ, ∀ r : ℕ, 2 ≤ r → ∃ n ≤ A*height r^p, r ≤ 2^n ∧ Saves r n

theorem cheap [Finite Y] (hr : 2 ≤ r) (hk : 0 < k) {f : X → Y → Bool}
    (hf : (commMatrix f).rank ≤ 1) : Direction f (retain 8 r) k := by
  left
  intro S
  have hx : 1 ≤ retain 8 r := (le_retain (by decide)).mpr (by omega)
  exact ⟨S,Subset.rfl,Nat.le_mul_of_pos_left _ hk,
    (rank_pullInputs f (Subtype.val : S → X) id).trans (hf.trans hx)⟩

theorem below {R : ℕ} (h : ∀ t ≤ R, 2 ≤ t → ∃ n ≤ b, t ≤ 2^n ∧ Saves t n)
    (hr : r ≤ R) (ht : 1 < r) :
    StripStep r (retain 8 r) (2^fee 8 b) := by
  intro X Y _ _ f hf
  by_cases hh : 2 ≤ (commMatrix f).rank
  · obtain ⟨n,hn,hm,hs⟩ := h _ (hf.trans hr) hh
    exact (extract (f := f) rfl hh hm hs).mono (retain_mono hf)
      (Nat.pow_le_pow_right (by decide) (by unfold fee;omega))
  exact cheap ht (Nat.two_pow_pos _) (by omega)

theorem scale {R : ℕ} (h : ∀ t ≤ R, 2 ≤ t → ∃ n ≤ b, t ≤ 2^n ∧ Saves t n) :
    AllBelow R (8*height R*(fee 8 b+height R)+2) :=
  fractional_protocol (by decide : 2 ≤ 8) (fun _ => below (b := b) h)

end LogRank.Evasive
