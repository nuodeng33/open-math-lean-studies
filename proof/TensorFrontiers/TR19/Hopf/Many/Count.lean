module

public import TensorFrontiers.TR19.Hopf.Many.Step
public import TensorFrontiers.TR19.Hopf.Many.Boundary

/-! Evaluating the product cochain gives the coefficient of the corresponding product of linear forms, in characteristic two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf.Many

open Borsuk Function

variable {k : ℕ} {n : Fin k → ℕ}

variable (P : Families n) {ms : List (Label n)} {e : Exps k}

theorem total_congr {f g : Co n} (he : ∀ i, e i < (P i).top)
    (h : ∀ C : Box n, clean C → f C = g C) : total P e f = total P e g := by
  have hs : total P e (f+g) = 0 := by
    apply total_zero P he
    intro C hC
    have hh : clean C := fun i => (P i).away (C i) (hC i).2
    simp [h C hh]
  rw [map_add] at hs
  grind

theorem total_start (he : ∀ i, e i < (P i).top) :
    total P e start = coeff [] e := by
  rw [coeff]
  split
  · rename_i h
    have hz : e = 0 := funext h
    rw [hz]
    exact total_one P fun C hC => ite_eq_left hC
  rename_i h
  apply total_zero P he
  intro C hC
  apply ite_eq_right
  intro hz
  exact h (fun i => by have := (hC i).1; have := hz i; omega)

theorem lower_lt (he : ∀ i, e i < (P i).top) (j : Fin k) :
    ∀ i, lower e j i < (P i).top := by
  intro i
  have := he i
  unfold lower
  split <;> omega

theorem total_character {m : Label n} (i : Fin k)
    (he : ∀ j, e j < (P j).top) (ha : ∀ t ∈ m::ms, Law i t) :
    total P e ((factor m * prod ms) + pullback i (factor m * prod ms)) =
      bit (m.rule i) * total P e (prod ms) := by
  rw [total_congr P he (g := fun C => bit (m.rule i) * prod ms C) ?_]
  · cases h : m.rule i <;> simp [bit]
    exact map_zero _
  intro C hc
  exact reflected_term hc (ha m List.mem_cons_self)
    (reflected (fun t ht => ha t (List.mem_cons_of_mem _ ht)) hc)

theorem count (ha : ∀ i, ∀ m ∈ ms, Law i m) (he : ∀ i, e i < (P i).top) :
    total P e (prod ms) = coeff (ms.map Label.rule) e := by
  induction ms generalizing e with
  | nil => exact total_start P he
  | cons m ms ih =>
    rw [prod,diff,faces_apply,map_sum,List.map_cons,coeff]
    apply Finset.sum_congr rfl
    intro i _
    rw [total_edge P i e _ (fun C hC => by
      rw [Pi.mul_apply,prod_empty ms (fun h => h i hC),mul_zero])]
    have hl := lower_lt P he i
    by_cases hi : 0 < e i
    · rw [ite_eq_left hi,total_character P i hl (ha i),
        ih (fun j t ht => ha j t (List.mem_cons_of_mem _ ht)) hl]
      cases h : m.rule i <;> simp [bit,hi]
    simp [hi]

theorem obstruction (ha : ∀ i, ∀ m ∈ ms, Law i m) (he : ∀ i, e i < (P i).top)
    (ho : coeff (ms.map Label.rule) e = 1)
    (hf : ∀ C, (∀ i, supported P e i C) → ∃ m ∈ ms, ∃ b, fixed m C b) :
    False := by
  have hz : total P e (prod ms) = 0 := by
    apply total_zero P he
    intro C hc
    obtain ⟨m,hm,b,hb⟩ := hf C hc
    exact prod_zero hb hm
  rw [count P ha he,ho] at hz
  exact one_ne_zero hz

end TensorFrontiers.TR19.Hopf.Many
