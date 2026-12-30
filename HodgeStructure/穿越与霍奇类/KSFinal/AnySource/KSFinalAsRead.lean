import KSFinalAsLetters

namespace KSFinal
namespace AnySource

open HodgeWidth UniversalSource

variable {ι α : Type*}
namespace Tests
variable (t : Tests α ι)

def modulus (a : α) : ℤ := 2*(t.half a:ℤ)
def delta (a : α) (x : Vec ι) : ℤ := x (t.l a) - x (t.r a)
def pairing (a : α) (x : Vec ι) : ℤ := t.delta a x / t.modulus a

theorem modpos (a : α) : 0 < t.modulus a := by
  have := t.pos a
  unfold modulus
  omega

theorem delta_sum (a : α) (x y : Vec ι) :
    t.delta a (x+y) = t.delta a x + t.delta a y := by
  simp only [delta,Pi.add_apply]
  abel

theorem pair_eq (a : α) {x : Vec ι} (h : t.Integral x) :
    t.delta a x = t.modulus a * t.pairing a x := by
  obtain ⟨k,e⟩ := h a
  change t.delta a x = t.modulus a * k at e
  rw [pairing,e,Int.mul_ediv_cancel_left _ (ne_of_gt (t.modpos a))]

theorem all_exact {S : Set (Vec ι)} {U : Submodule ℚ (RatVec ι)}
    {x : Vec ι} (r : Reach (letters S U t) x) : t.Integral x := by
  obtain ⟨_,w⟩ := r
  induction w with
  | nil => exact fun _ => ⟨0,by simp⟩
  | @step n y s hs _ ih =>
    intro a
    obtain ⟨p,hp⟩ := ((letter_iff U t).mp hs).2 a
    obtain ⟨q,hq⟩ := ih a
    refine ⟨p+q,?_⟩
    rw [mul_add,← hp,← hq]
    exact t.delta_sum _ _ _

theorem integral_add {x y : Vec ι} (a : α) (h : t.Integral x) (k : t.Integral y) :
    t.pairing a (x+y) = t.pairing a x + t.pairing a y := by
  change t.delta a (x+y) / t.modulus a = _
  rw [delta_sum,t.pair_eq a h,t.pair_eq a k,← mul_add,
    Int.mul_ediv_cancel_left _ (ne_of_gt (t.modpos a))]

theorem one_of_pos {x : Vec ι} (a : α) (h : x ∈ cube ι) (q : t.Quiet x)
    (p : 0 < t.pairing a x) : t.pairing a x = 1 := by
  obtain ⟨k,_,hk,_,e⟩ := small_step (h _) (h _) (t.pos a) (q a)
  change t.delta a x = t.modulus a*k at e
  have eq := mul_left_cancel₀ (ne_of_gt (t.modpos a))
    ((t.pair_eq a ((t.quiet_iff h).mp q)).symm.trans e)
  omega

end Tests

end AnySource
end KSFinal
