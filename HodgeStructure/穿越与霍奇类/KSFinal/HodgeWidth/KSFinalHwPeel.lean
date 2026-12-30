import KSFinalHwFace
import Mathlib.Tactic.Positivity

namespace KSFinal
namespace HodgeWidth

variable {ι : Type*} {S : Set (Vec ι)}

def average (n : ℕ) (x : Vec ι) : RatVec ι := fun i => (x i : ℚ) / (n : ℚ)

theorem Word.known {n : ℕ} {x : Vec ι} (h : Word S n x) : Known S (lift x) := by
  let L := Submodule.span ℚ (lift '' S)
  induction h with
  | nil =>
    have h0 : lift (0 : Vec ι) = 0 := by funext i; simp [lift]
    rw [h0]; exact L.zero_mem
  | @step n x s hs _ ih =>
    have e : lift (s+x) = lift s + lift x := by funext i; simp [lift]
    rw [e]
    exact L.add_mem (known_letter hs) ih

theorem in_Q {n : ℕ} {x : Vec ι} (pos : 0 < n) (r : Reach S x) (h : Fits n x) :
    average n x ∈ Q S := by
  constructor
  · intro i
    have p : 0 < (n:ℚ) := by exact_mod_cast pos
    obtain ⟨u,v,_⟩ := h i
    unfold average
    rw [le_div_iff₀ p, div_le_iff₀ p,one_mul,neg_one_mul]
    exact ⟨by exact_mod_cast u, by exact_mod_cast v⟩
  · obtain ⟨_,w⟩ := r
    let L := Submodule.span ℚ (lift '' S)
    have e : average n x = (n:ℚ)⁻¹ • lift x := by
      funext i; simp [average,lift,div_eq_mul_inv,mul_comm]
    rw [e]
    exact L.smul_mem _ w.known

theorem peel_fit {n : ℕ} {x v : Vec ι} (h : Fits (n+1) x)
    (s : ∀ i, v i = 1 ∨ v i = -1) (f : OnFace v (average (n+1) x)) :
    Fits n (x-v) := by
  intro i
  obtain ⟨lo,hi,p⟩ := h i
  have n0 : ((n+1:ℕ) : ℚ) ≠ 0 := by positivity
  have upper : x i = ((n+1:ℕ) : ℤ) → v i = 1 := by
    intro e
    exact (f i).1 (by unfold average; rw [e,Int.cast_natCast,div_self n0])
  have lower : x i = -((n+1:ℕ) : ℤ) → v i = -1 := by
    intro e
    exact (f i).2 (by unfold average; rw [e,Int.cast_neg,Int.cast_natCast,neg_div,div_self n0])
  rw [Pi.sub_apply]
  have := s i
  omega

theorem peel {n : ℕ} {x : Vec ι} (sig : Signs S) (p : Paired S) (e : P S = Q S)
    (r : Reach S x) (h : Fits (n+1) x) :
    ∃ v ∈ S, Reach S (x-v) ∧ Fits n (x-v) := by
  have a := in_Q (Nat.succ_pos n) r h
  rw [← e] at a
  obtain ⟨v,hv,f⟩ := face_witness sig a
  have rn : Reach S (-v) := ⟨1,single (p _ hv)⟩
  exact ⟨v,hv,by simpa [sub_eq_add_neg] using r.plus rn,peel_fit h (sig _ hv) f⟩

theorem of_equality (sig : Signs S) (p : Paired S) (e : P S = Q S) : Exact S := by
  intro n x r h
  induction n generalizing x with
  | zero =>
    have z : x = 0 := by
      funext i
      have := h i
      simp only [Pi.zero_apply]; omega
    rw [z]
    exact Word.nil
  | succ n ih =>
    obtain ⟨v,hv,rr,hh⟩ := peel sig p e r h
    have y := Word.step hv (ih _ rr hh)
    rwa [add_sub_cancel] at y

end HodgeWidth
end KSFinal
