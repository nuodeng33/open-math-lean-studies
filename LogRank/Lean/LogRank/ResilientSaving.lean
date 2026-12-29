module

public import LogRank.ResilientFraction

/-! It suffices to save on just one restriction per host, with freely chosen dimensions and a Boolean replacement whose difference has rank at most r/16. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

def Saving (r n : ℕ) (F : Fin (2^n) → Fin (2^n) → Bool) :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
    (l : X ↪ Fin (2^n)) (e : Y ↪ Fin (2^n)) (G : X → Y → Bool),
    Error F l e G (r/16) ∧ r ≤ Fintype.card X ∧ r ≤ Fintype.card Y ∧
    2^detCommComplexity G ≤ min (Fintype.card X) (Fintype.card Y)

theorem claim_iff_saving : Claim ↔ OneSquare Saving := by
  constructor
  · intro hc
    obtain ⟨A,p,h⟩ := one_of_claim hc
    refine ⟨A,p,fun r hr => ?_⟩
    obtain ⟨n,hn,hm,hs⟩ := h r hr
    refine ⟨n,hn,hm,fun F hf =>
      ⟨Fin (2^n),Fin (2^n),inferInstance,inferInstance,Function.Embedding.refl _,
      Function.Embedding.refl _,F,?_,by simpa,by simpa,?_⟩⟩
    · change (commMatrix F - commMatrix F).rank ≤ r/16
      simp
    rw [Fintype.card_fin,min_self]
    exact Nat.pow_le_pow_right (by decide) (hs F hf)
  intro hc
  refine claim_of_crowded (hc.imp ?_)
  rintro r n hr _ F hf ⟨X,Y,hi,hj,l,e,G,hd,hx,hy,ht⟩ hp
  exact ht.not_gt (heavy hp hf hr X Y l e G hd hx hy)

end LogRank.Resilient
