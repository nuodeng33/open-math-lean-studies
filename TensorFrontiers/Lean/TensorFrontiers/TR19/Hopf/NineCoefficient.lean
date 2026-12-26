module

public import TensorFrontiers.TR19.Hopf.NineCoefficient.Blocks

/-!
# The four simultaneous outputs in dimension seven

After extraction of each fifth power of Z, each trilinear block contributes
X² + Yᵢ². The six dot products contribute the six factors Yᵢ + Yⱼ.
The final kernel check works with these ten binary choices.
-/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.FourNine

open Borsuk Hopf Hopf.Many Hopf.FiveTest Hopf.NineCoefficient

namespace Blocks

def dots : List (Rule 9) := [dotRule 0, dotRule 1, dotRule 2, dotRule 3, dotRule 4, dotRule 5]

def equations : List (Fin 4) → List (Rule 9)
  | [] => dots
  | i :: js => seven (outputRule i) (equations js)

def vandermonde : Exps 9 → Bit :=
  two (yi 0) (yi 1) 1 (two (yi 0) (yi 2) 1 (two (yi 0) (yi 3) 1
    (two (yi 1) (yi 2) 1 (two (yi 1) (yi 3) 1 (two (yi 2) (yi 3) 1 (Many.coeff []))))))

theorem dot_coeff : Many.coeff dots = vandermonde := by
  rw [dots, diagonal, diagonal, diagonal, diagonal, diagonal, diagonal]
  rfl

def reduced : List (Fin 4) → Exps 9 → Bit
  | [] => vandermonde
  | i :: js => fun e => two 0 (yi i) 2 (reduced js) (dropBy e 5 (zi i))

private theorem absent (i : Fin 4) (js : List (Fin 4)) (hi : i ∉ js) :
    ∀ r ∈ equations js, r (zi i) = false := by
  induction js with
  | nil =>
    have h : ∀ j : Fin 6, dotRule j (zi i) = false :=
      (by decide : ∀ a : Fin 4, ∀ j : Fin 6, dotRule j (zi a) = false) i
    simp [equations, dots, h]
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at hi
    have hj : outputRule j (zi i) = false :=
      (by decide : ∀ a b : Fin 4, a ≠ b → outputRule b (zi a) = false) i j hi.1
    have ht := ih hi.2
    intro r hr
    simp only [equations, seven, List.mem_cons, or_self_left] at hr
    exact hr.elim (fun h => h.symm ▸ hj) (ht r)

private theorem untouched (i j : Fin 4) (hji : j ≠ i) {e : Exps 9} (he : e (zi j) = 5)
    (t : Fin 9) (ht : t = 0 ∨ t = yi i) :
    dropBy (dropBy e 5 (zi i)) 2 t (zi j) = 5 := by
  have hne : zi j ≠ zi i :=
    (by decide : ∀ u v : Fin 4, u ≠ v → zi u ≠ zi v) j i hji
  have hnt : zi j ≠ t :=
    (by decide : ∀ u v : Fin 4, ∀ x : Fin 9, x = 0 ∨ x = yi u → zi v ≠ x) i j t ht
  simp [dropBy, hne, hnt, he]

/-- Remove one Z variable at a time. No restriction on the other exponents
is needed, and all unprocessed Z variables keep exponent five. -/
theorem reduce (js : List (Fin 4)) (hd : js.Nodup) (e : Exps 9)
    (he : ∀ i ∈ js, e (zi i) = 5) : Many.coeff (equations js) e = reduced js e := by
  induction js generalizing e with
  | nil => rw [equations, reduced, dot_coeff]
  | cons i js ih =>
    obtain ⟨hne, htail⟩ := List.nodup_cons.mp hd
    have h (t : Fin 9) (ht : t = 0 ∨ t = yi i) :=
      ih htail (dropBy (dropBy e 5 (zi i)) 2 t) (fun j hj =>
        untouched i j (fun hji => hne (hji ▸ hj)) (he j (List.mem_cons_of_mem _ hj)) t ht)
    rw [equations, output i _ (absent i js hne) e (he i (by simp)), reduced]
    simp only [two, h 0 (Or.inl rfl), h (yi i) (Or.inr rfl)]

end Blocks

theorem coefficient :
    Many.coeff (List.ofFn rule) (fun i => sizes i - 1) = 1 := by
  have hr : List.ofFn rule = Blocks.equations [0,1,2,3] := by rfl
  rw [hr, Blocks.reduce _ (by decide) _ (by decide)]
  decide +kernel

end TensorFrontiers.TR19.FourNine
