import KSFinalDyBound

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter
variable {a : ℕ} {S : Word}

theorem pair_read (a : ℕ) (x : Letter) (v : ℤ) (hv : Odd v) :
    residues a v (pair x) = 2^(a+2) := by
  simp only [residues,pair,atom,Multiset.map_add,Multiset.sum_add,
    Multiset.map_singleton,Multiset.sum_singleton]
  cases x with
  | half =>
    rw [opposite,half_rem _ _ hv,pow_succ (2:ℤ) (a+1)]
    ring
  | node b e j =>
    have he : entry a (opposite (node b e j)) = - entry a (node b e j) := by
      cases b <;> simp [opposite,entry,multiplier]
    rw [he,mul_neg,signed_remainder _ _ (by positivity) (entry_not_zero _ hv _)]
    ring

def allSigns (a : ℕ) (S : Word) :=
  ∀ v : ℤ, Odd v → residues a v S=(S.card:ℤ)*2^(a+1)

theorem residues_add (a : ℕ) (v : ℤ) (S T : Word) :
    residues a v (S+T)=residues a v S+residues a v T := by
  simp [residues]

theorem pair_signs (a : ℕ) (x : Letter) : allSigns a (pair x) := by
  intro v hv
  rw [pair_read a x v hv,pow_succ (2:ℤ) (a+1)]
  simp only [pair,atom,Multiset.card_add,Multiset.card_singleton,Int.natCast_add,Int.natCast_one]
  ring

theorem made_signs (h : Makes a S) : allSigns a S := by
  induction h with
  | nil =>
    intro v _
    simp [residues]
  | duo x => exact pair_signs _ x
  | four b he j _ =>
    intro v hv
    rw [quartet he b j v hv,pow_succ (2:ℤ) (a+1)]
    simp only [cell,split,atom,Multiset.card_add,Multiset.card_singleton,Int.natCast_add,
      Int.natCast_one]
    ring
  | add _ _ ih ih' =>
    intro v hv
    rw [residues_add,ih v hv,ih' v hv,Multiset.card_add,Int.natCast_add,add_mul]
  | cancel x _ ih =>
    intro v hv
    have hh := ih v hv
    rw [residues_add,pair_signs a x v hv,Multiset.card_add,Int.natCast_add,add_mul] at hh
    exact add_right_cancel hh

/-- For every live tuple of even length and zero total residue,
    testing every odd multiplier is equivalent to assembly by pairs
    and quartets with cancellation of opposite pairs. -/
theorem criterion (hs : ∀ x∈S, live a x) (hl : 2∣S.card)
    (ht : (2:ℤ)^(a+2)∣total a S) :
    allSigns a S ↔ Makes a S :=
  ⟨fun h => (even_tuple hs hl ht).mpr (zero_of_conjugates hs fun v => h _ (five_odd v)),
   made_signs⟩

end Fermat

end Dyadic
end
end KSFinal
