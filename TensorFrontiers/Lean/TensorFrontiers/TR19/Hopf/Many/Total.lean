module

public import TensorFrontiers.TR19.Hopf.Many.Cells

/-! Integrate a cochain against the product of the hemisphere functionals. Only the coordinates in the remaining list have to be controlled. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf.Many

open Borsuk Function

variable {k : ℕ} {n : Fin k → ℕ}

abbrev Families (n : Fin k → ℕ) := ∀ i, Family (Point (n i))

variable (P : Families n)

def integrate (i : Fin k) (d : ℕ) : Co n →+ Co n :=
  AddMonoidHom.mk' (fun f C => (P i).run d fun l => f (update C i l))
    (by
      intro f g
      funext C
      exact map_add ((P i).run d) (fun l => f (update C i l)) (fun l => g (update C i l)))

theorem int_apply (i : Fin k) (d : ℕ) (f : Co n) (C : Box n) :
    integrate P i d f C = (P i).run d (fun l => f (update C i l)) := rfl

def run (e : Exps k) : List (Fin k) → (Co n →+ Co n)
  | [] => AddMonoidHom.id _
  | i :: l => (run e l).comp (integrate P i (e i))

theorem run_cons (e : Exps k) (i : Fin k) (l : List (Fin k)) (f : Co n) :
    run P e (i :: l) f = run P e l (integrate P i (e i) f) := rfl

theorem run_congr {l : List (Fin k)} {e e' : Exps k} (h : ∀ i ∈ l, e i = e' i) :
    run P e l = run P e' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [run,run,h i List.mem_cons_self,ih (fun t ht => h t (List.mem_cons_of_mem i ht))]

variable {e : Exps k} {l : List (Fin k)} {f : Co n}

def supported (e : Exps k) (i : Fin k) (C : Box n) : Prop :=
  (C i).length = e i + 1 ∧ (P i).good (C i)

theorem run_zero (hl : l.Nodup) (he : ∀ i, e i < (P i).top)
    (hf : ∀ C, (∀ i ∈ l, supported P e i C) → f C = 0) :
    run P e l f = 0 := by
  induction l generalizing f with
  | nil => exact funext fun C => hf C (by simp)
  | cons i l ih =>
    rw [run_cons]
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    refine ih hl (fun C hC => ?_)
    apply (P i).support _ (he i)
    intro x hx hg
    apply hf
    intro j hj
    rcases List.mem_cons.mp hj with rfl|ht
    · simp only [supported,update_self]
      exact ⟨hx,hg⟩
    have hji : j ≠ i := fun e => hi (e ▸ ht)
    simpa only [supported,update_of_ne hji] using hC j ht

theorem run_one (hl : l.Nodup)
    (hf : ∀ C, (∀ i ∈ l, (C i).length = 1) → f C = 1) : run P 0 l f = 1 := by
  induction l generalizing f with
  | nil => exact funext fun C => hf C (by simp)
  | cons i l ih =>
    rw [run_cons]
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    refine ih hl (fun C hC => ?_)
    obtain ⟨x,hx⟩ := (P i).single
    rw [int_apply,Pi.zero_apply,hx]
    apply hf
    intro j hj
    rcases List.mem_cons.mp hj with rfl|ht
    · simp
    rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ ht))]
    exact hC j ht

def total (e : Exps k) : Co n →+ Bit :=
  AddMonoidHom.mk' (fun f => run P e (List.finRange k) f (fun _ => []))
    (by intro f g; rw [map_add]; rfl)

theorem total_zero (he : ∀ i, e i < (P i).top)
    (hf : ∀ C, (∀ i, supported P e i C) → f C = 0) :
    total P e f = 0 := by
  change run P e (List.finRange k) f (fun _ => []) = 0
  rw [run_zero P (List.nodup_finRange k) he (fun C hC => hf C (fun i => hC i (List.mem_finRange i)))]
  rfl

theorem total_one (hf : ∀ C, (∀ i, (C i).length = 1) → f C = 1) :
    total P 0 f = 1 := by
  change run P 0 (List.finRange k) f (fun _ => []) = 1
  rw [run_one P (List.nodup_finRange k) (fun C hC => hf C (fun i => hC i (List.mem_finRange i)))]
  rfl

end TensorFrontiers.TR19.Hopf.Many
