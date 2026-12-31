import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.List.Basic

/-! Integer deletion identities. The list order can be significant. -/
namespace CurveTensor
open List

variable {E W B : Type*} [AddCommGroup W] [AddCommGroup B]

def partials (f : List E → B) : List E → B
  | [] => f []
  | e :: xs => partials f xs + partials (fun s => f (e :: s)) xs

theorem partials_mem (N : AddSubgroup B) (f : List E → B)
    (xs : List E) (h : ∀ s, s <+ xs → f s ∈ N) :
    partials f xs ∈ N := by
  induction xs generalizing f with
  | nil => exact h [] (List.Sublist.refl _)
  | cons e xs ih =>
    rw [partials]
    exact N.add_mem (ih f fun s hs => h _ (hs.cons e))
      (ih (fun s => f (e :: s)) fun s hs => h _ (hs.cons_cons e))

theorem deletion (N : AddSubgroup B) (f : List E → B)
    (xs : List E) (j : ℕ)
    (hhi : ∀ s, s <+ xs → j < s.length → f s ∈ N)
    (hlo : ∀ s, s <+ xs → xs.length ≤ s.length + j → partials f s ∈ N) :
    ∀ s, s <+ xs → f s ∈ N := by
  induction xs generalizing f j with
  | nil =>
    intro s hs
    obtain rfl := List.sublist_nil.mp hs
    exact hlo [] (List.Sublist.refl _) (by simp)
  | cons e xs ih =>
    let g := fun s => f (e :: s)
    have h1 : ∀ s, s <+ xs → g s ∈ N := by
      cases j with
      | zero =>
        intro s hs
        exact hhi _ (hs.cons_cons e) (by simp)
      | succ j =>
        apply ih g j
        · intro s hs h
          exact hhi _ (hs.cons_cons e) (by simp only [List.length_cons]; omega)
        intro s hs h
        have hm := hlo _ (hs.cons_cons e) (by simp only [List.length_cons]; omega)
        have hn := hlo _ (hs.cons e) (by simp only [List.length_cons]; omega)
        change partials f s + partials g s ∈ N at hm
        simpa only [add_sub_cancel_left] using N.sub_mem hm hn
    have h0 : ∀ s, s <+ xs → f s ∈ N := by
      apply ih f j
      · intro s hs
        exact hhi _ (hs.cons e)
      intro s hs h
      have hm := hlo _ (hs.cons_cons e) (by simp only [List.length_cons]; omega)
      have hn := partials_mem N g s (fun t ht => h1 _ (ht.trans hs))
      change partials f s + partials g s ∈ N at hm
      simpa only [add_sub_cancel_right] using N.sub_mem hm hn
    intro s hs
    rcases List.sublist_cons_iff.mp hs with h | ⟨t,rfl,h⟩
    · exact h0 _ h
    · exact h1 _ h

def steps (T : E → W →+ W) : List E → (W →+ W)
  | [] => AddMonoidHom.id W
  | e :: xs => (steps T xs).comp (T e)

def delta (T : E → W →+ W) (e : E) : W →+ W :=
  T e - AddMonoidHom.id W

theorem sum_steps (T : E → W →+ W) (obs : W →+ B) (w : W) (xs : List E) :
    partials (fun s => obs (steps (delta T) s w)) xs = obs (steps T xs w) := by
  induction xs generalizing w with
  | nil => rfl
  | cons e xs ih =>
    rw [partials]
    change partials (fun s => obs (steps (delta T) s w)) xs +
      partials (fun s => obs (steps (delta T) s (delta T e w))) xs =
        obs (steps T xs (T e w))
    rw [ih, ih, ← map_add, ← map_add]
    simp only [delta, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, add_sub_cancel]

theorem discard (T : E → W →+ W) (obs : W →+ B) (w : W)
    (N : AddSubgroup B) (xs : List E) (j : ℕ)
    (hhi : ∀ s, s <+ xs → j < s.length → obs (steps (delta T) s w) ∈ N)
    (hlo : ∀ s, s <+ xs → xs.length ≤ s.length + j → obs (steps T s w) ∈ N) :
    obs w ∈ N := by
  have h := deletion N (fun s => obs (steps (delta T) s w)) xs j hhi
    (fun s hs hj => by rw [sum_steps]; exact hlo s hs hj)
  exact h [] (List.nil_sublist _)

end CurveTensor
