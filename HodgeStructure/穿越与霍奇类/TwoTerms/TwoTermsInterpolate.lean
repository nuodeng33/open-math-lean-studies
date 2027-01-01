import TwoTermsPower

namespace TwoTerms

open Polynomial

variable {A : Type*} [Ring A] [Algebra ℚ A]

theorem interpolate {m : ℕ} {f : ℚ → A} (hf : Bound m f)
    (s : Finset ℚ) (hs : m < s.card) (hz : ∀ t ∈ s, f t = 0) (u : ℚ) :
    f u = 0 := by
  by_contra he
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ he
  obtain ⟨p,hp,ep⟩ := hf l
  have hh : p = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s
    (fun t ht => by rw [ep,hz t ht,map_zero]) (lt_of_le_of_lt hp hs)
  have bad := ep u
  rw [hh,eval_zero,hl] at bad
  exact zero_ne_one bad

end TwoTerms
