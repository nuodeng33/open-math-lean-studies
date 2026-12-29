import JetSigns

namespace JetChoices

open Finset

variable {ι K L : Type} [Fintype ι] [DecidableEq ι] [Field K]
variable [AddCommGroup L]
variable {G : (ι → Bool) → Type} [∀ s, TopologicalSpace (G s)]
  {T : Tensor ι L} {e f : L}

def minus (s : ι → Bool) := (univ.filter (fun i => s i = false)).card
def flip (s : ι → Bool) : ι → Bool := fun i => !(s i)

omit [DecidableEq ι] in
theorem rescale (T : Tensor ι L) (e f : L) (a : ℤ) (s : ι → Bool) :
    weight T e (a • f) s = a ^ minus s * weight T e f s := by
  let c := fun i => if s i = false then a else 1
  have eq : (fun i => if s i then e else a • f) =
      (fun i => c i • (if s i then e else f)) := by
    funext i
    cases h : s i <;> simp [c,h]
  have p : ∏ i, c i = a^minus s := by
    unfold c minus
    rw [← prod_filter,prod_const]
  unfold weight
  rw [eq]
  have h := T.map_smul_univ c (fun i => if s i then e else f)
  simpa [p] using h

theorem onePower {a : ℤ} (ha : 1 ≤ a) (F : Family ι K L G T e (a • f)) (s : ι → Bool) :
    a^minus s ≤ weight T e (a • f) s := by
  have hp := (full F s).1
  rw [rescale] at hp ⊢
  have hg : 0 < a^minus s := pow_pos (by omega) _
  have hw : 0 < weight T e f s :=
    pos_of_mul_pos_right (show 0 < a^minus s * weight T e f s by omega) hg.le
  exact le_mul_of_one_le_right hg.le (by omega)

theorem polar {a : ℤ} (ha : 1 ≤ a) (F : Family ι K L G T e (a • f))
    (sym : ∀ s, weight T e (a • f) s = weight T e (a • f) (flip s)) :
    (∑ s : ι → Bool, a^max (minus s) (minus (flip s))) ≤ T (fun _ => e+a • f) := by
  rw [← telescope]
  apply sum_le_sum
  intro s _
  rcases le_total (minus s) (minus (flip s)) with h|h
  · rw [max_eq_right h,sym s]
    exact onePower ha F _
  · rw [max_eq_left h]
    exact onePower ha F _

end JetChoices
