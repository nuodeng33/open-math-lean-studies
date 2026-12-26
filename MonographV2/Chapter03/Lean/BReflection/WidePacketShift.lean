module
public import BReflection.WidePacketLinear

/-!
A sparse witness of multiplication by one monomial. Each packed word
contains coefficient, old slot and new slot. Checking both packed sums
prevents either dropping or inserting a term. Indices need not be unique.
-/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 1200000

def transfer (s : Scheme) (δ tr : ℕ) : ℕ → Option (ℕ × ℕ × ℕ)
  | 0 => some (0,0,0)
  | d+1 =>
    let c := tr%65536
    let i := tr/65536%16777216
    let j := tr/1099511627776%16777216
    if Nat.blt i s.dim && Nat.blt j s.dim && mkeyExpsLe s.n 16 (s.key i) &&
        Nat.beq (s.key i + δ) (s.key j) then
      match transfer s δ (tr/18446744073709551616) d with
      | some (a,b,w) => some (c * B^i+a,c * B^j+b,c+w)
      | none => none
    else none

theorem transfer_sound {A : Type} [CommRing A] (s : Scheme) (x : ℕ → A)
    (δ : ℕ) (hδ : mkeyExpsLe s.n 15 δ = true) (tr d a b w : ℕ)
    (h : transfer s δ tr d = some (a,b,w)) (hw : w < B) :
    Bound a w ∧ Bound b w ∧
    dot (s.basis x) b s.dim = dot (s.basis x) a s.dim * evalMKey x s.n 0 δ := by
  induction d generalizing tr a b w with
  | zero =>
    simp only [transfer, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact ⟨bound_zero _, bound_zero _, by rw [dot_zero,zero_mul]⟩
  | succ d ih =>
    simp only [transfer] at h
    split at h
    · rename_i hi
      simp only [Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at hi
      obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hi
      split at h
      · rename_i y z v hy
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl,rfl⟩ := h
        obtain ⟨hy₁,hy₂,hy₃⟩ := ih _ _ _ _ hy (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hw)
        obtain ⟨ha,hea⟩ := cons (s.basis x) h₁ hy₁ hw
        obtain ⟨hb,heb⟩ := cons (s.basis x) h₂ hy₂ hw
        refine ⟨ha,hb,?_⟩
        rw [hea,heb,hy₃]
        have he := evalMKey_add_of_le x (by decide : 16+15 ≤ 31) s.n 0 _ _ h₃ hδ
        rw [h₄] at he
        unfold Scheme.basis
        rw [he]
        ring
      · contradiction
    · contradiction

theorem shift {s : Scheme} {a : ℕ} (hs : Valid s) (b δ tr d w : ℕ)
    (ha : Good s a) (hδ : mkeyExpsLe s.n 15 δ = true)
    (h : transfer s δ tr d = some (a,b,w)) (hw : w < B)
    (hm : b &&& s.coeffMask = b) : Good s b := by
  refine ⟨bound_mask hs.2.1 hm, ?_⟩
  intro A _ hp x h₀
  rw [(transfer_sound s x _ hδ _ _ _ _ _ h hw).2.2,ha.2 hp x h₀,zero_mul]

#print axioms transfer_sound
#print axioms shift
end MultiplicationBudget.BReflection.TransferWide.Packet
