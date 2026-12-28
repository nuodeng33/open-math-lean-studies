module

public import NormalB.Assemble

/-! A bijection of every ordered fiber above a degree-32 label with the full centered fiber. -/
@[expose] public section
namespace MultiplicationBudget.NormalB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K] {p : K[X]}

def asRaw (q : K[X]) (w : rawFiber q) : Solutions q :=
  ⟨encode w.val,(encode_value w.val).trans w.property⟩

theorem asRaw_inj (q : K[X]) : Function.Injective (asRaw q) := by
  intro x y h
  apply Subtype.ext
  have he := congrArg (fun z : Solutions q => unpack z.val) h
  simpa only [asRaw,unpack_encode] using he

variable [CharZero K]

theorem normalized_slots (hp : p.coeff 32 ≠ 0) (w : Solutions (normalized p)) :
    w.val 0 = 0 ∧ w.val 32 = 1 := by
  obtain ⟨⟨v,hv⟩,rfl⟩ :=
    (matchFiber p (offset p) (scale p) (inv_ne_zero hp)).surjective w
  change raw v = p at hv
  subst p
  exact change_slots v hp

theorem asRaw_surj (hp : p.coeff 32 ≠ 0) :
    Function.Surjective (asRaw (normalized p)) := by
  intro w
  obtain ⟨hg,hc⟩ := normalized_slots hp w
  have hv := encode_unpack w.val hg hc
  have he : raw (encode (unpack w.val)) = normalized p := hv.symm ▸ w.property
  rw [encode_value] at he
  exact ⟨⟨unpack w.val,he⟩,Subtype.ext hv⟩

def centerFiber (p : K[X]) (hp : p.coeff 32 ≠ 0) :
    Solutions p ≃ rawFiber (normalized p) :=
  (matchFiber p (offset p) (scale p) (inv_ne_zero hp)).trans
    (Equiv.ofBijective _ ⟨asRaw_inj _,asRaw_surj hp⟩).symm

def removeTwo (p : K[X]) (hp : p.coeff 32 ≠ 0) :
    Solutions p ≃ reducedFiber (normalized p) :=
  (centerFiber p hp).trans (reduceFiber _)

theorem preserved (hp : p.coeff 32 ≠ 0) :
    Nat.card (Solutions p) = Nat.card (rawFiber (normalized p)) ∧
    Nat.card (Solutions p) = Nat.card (reducedFiber (normalized p)) :=
  ⟨Nat.card_congr (centerFiber p hp),Nat.card_congr (removeTwo p hp)⟩

end
end MultiplicationBudget.NormalB
