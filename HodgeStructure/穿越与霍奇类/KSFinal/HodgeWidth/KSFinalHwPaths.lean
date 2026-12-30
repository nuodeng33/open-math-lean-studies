import KSFinalHwChamber
import Mathlib.Data.Set.Finite.Lemmas

namespace KSFinal
namespace HodgeWidth

variable {ι α : Type*} {S : Set (Vec ι)}
namespace Chamber

variable (c : Chamber S α)

inductive Path : ℕ → Vec ι → Prop
  | nil : Path 0 0
  | step {n : ℕ} {x s : Vec ι} (hs : s ∈ S) (h : Path n x)
      (d : c.dominant (s+x)) : Path (n+1) (s+x)

theorem end_step (sig : Signs S) (fin : S.Finite) {n : ℕ} {x : Vec ι}
    (h : Word S (n+1) x) (d : c.dominant x) :
    ∃ s ∈ S, Word S n (x-s) ∧ c.dominant (x-s) := by
  let E := {s | s ∈ S ∧ Word S n (x-s)}
  have ne : E.Nonempty := by
    cases h with
    | @step _ y s hs hy =>
      exact ⟨s,hs,by rwa [add_sub_cancel_left]⟩
  have ff : E.Finite := fin.subset fun _ h0 => h0.1
  obtain ⟨s,⟨hs,r⟩,least⟩ := Set.exists_min_image E c.height ff ne
  refine ⟨s,hs,r,?_⟩
  intro i
  by_contra! neg
  have hx : s + (x-s) = x := add_sub_cancel _ _
  have h1 := c.additive i s (x-s) ⟨1,single hs⟩ ⟨_,r⟩
  rw [hx] at h1
  have := c.shift_bound sig i hs
  have := d i
  have zero : c.reading i x = 0 := by omega
  have one : c.reading i s = 1 := by omega
  have fixed : c.reflect i x = x := by simp [reflect,zero]
  have expr : c.reflect i s + c.reflect i (x-s) = x :=
    (c.reflect_add i ⟨1,single hs⟩ ⟨_,r⟩).symm.trans ((congrArg (c.reflect i) hx).trans fixed)
  have next : c.reflect i s ∈ E := by
    refine ⟨c.reflect_mem i s hs,?_⟩
    rw [show x - c.reflect i s = c.reflect i (x-s) from
      (sub_eq_iff_eq_add).mpr ((add_comm _ _).trans expr).symm]
    exact c.reflected i r
  have bad := least _ next
  rw [reflect,one,one_smul,map_sub] at bad
  have := c.positive i
  omega

theorem word_iff (sig : Signs S) (fin : S.Finite) (n : ℕ) (x : Vec ι)
    (d : c.dominant x) : Word S n x ↔ c.Path n x := by
  constructor
  · intro h
    induction n generalizing x with
    | zero => cases h; exact Path.nil
    | succ n ih =>
      obtain ⟨s,hs,r,f⟩ := c.end_step sig fin h d
      have y := Path.step hs (ih _ f r) (by rwa [add_sub_cancel])
      rwa [add_sub_cancel] at y
  intro h
  clear d
  induction h with
  | nil => exact Word.nil
  | step hs _ _ ih => exact Word.step hs ih

theorem path_exists (sig : Signs S) (p : Paired S) (fin : S.Finite)
    (e : P S = Q S) (n : ℕ) (x : Vec ι)
    (d : c.dominant x) (r : Reach S x) (h : Fits n x) : c.Path n x :=
  (c.word_iff sig fin n x d).mp (of_equality sig p e _ _ r h)

end Chamber

end HodgeWidth
end KSFinal
