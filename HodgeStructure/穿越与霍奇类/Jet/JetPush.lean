import JetAngle

namespace JetChoices
open Finset

variable {ι K L : Type} [Fintype ι] [DecidableEq ι] [Field K]
variable [AddCommGroup L]
variable {G : Word ι → Type} [∀ s, TopologicalSpace (G s)]
  {T : Tensor ι L} {e f : L}

def slack (T : Tensor ι L) (e f : L) (s : Word ι) := weight T e f s - 1

theorem slackSum (T : Tensor ι L) (e f : L) :
    ∑ s, slack T e f s = T (fun _ => e+f) - (2:ℤ)^Fintype.card ι := by
  simp [slack,sum_sub_distrib,telescope]

theorem skipFirst (F : Family ι K L G T e f) (hc : Fintype.card ι = 21)
    (i : ι) (hm : ∀ j, i ≠ j → moment (slack T e f) i j % 2048 = 1024)
    (ha : AngleTest (slack T e f) i) : T (fun _ => e+f) ≠ 2098176 := by
  have hn (s : Word ι) : 0 ≤ slack T e f s := sub_nonneg.mpr (full F s).1
  have h := cannot hc hn i hm ha
  rw [slackSum,hc] at h
  omega

theorem oddTable (F : Family ι K L G T e f) (hc : Fintype.card ι = 21)
    (i : ι) (hm : ∀ j, i ≠ j → moment (slack T e f) i j % 2048 = 1024)
    (ha : AngleTest (slack T e f) i) (hp : T (fun _ => e+f) % 2048 = 1024) :
    2100224 ≤ T (fun _ => e+f) := by
  have h0 := total F
  rw [hc] at h0
  have h1 := skipFirst F hc i hm ha
  omega

end JetChoices
