module

public import TensorFrontiers.TR19.Hopf.Many.Total

/-! One coordinate boundary lowers one exponent and adds the antipodal translate. A zero exponent contributes nothing for cochains vanishing on empty factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf.Many

open Borsuk Function

variable {k : ℕ} {n : Fin k → ℕ}

variable (P : Families n)
variable {i j : Fin k} {e : Exps k} {l : List (Fin k)}

theorem int_edge (i : Fin k) (d : ℕ) (f : Co n) :
    integrate P i (d+1) (edge i f) = integrate P i d (f + pullback i f) := by
  funext C
  simp only [int_apply,edge_apply,update_self,update_idem,Pi.add_apply,
    pullback,move]
  exact (P i).step d (fun x => f (update C i x))

theorem int_edge_empty (i : Fin k) (f : Co n) (hf : ∀ C : Box n, C i = [] → f C = 0) :
    integrate P i 0 (edge i f) = 0 := by
  obtain ⟨x,hx⟩ := (P i).single
  funext C
  rw [int_apply,hx,edge_apply,update_self,cob_cons,cob_nil,add_zero,update_idem]
  exact hf _ (update_self ..)

theorem int_edge_ne (h : i ≠ j) (d : ℕ) (f : Co n) :
    integrate P i d (edge j f) = edge j (integrate P i d f) := by
  funext C
  simp only [int_apply,edge_apply,update_of_ne (Ne.symm h),
    update_comm (Ne.symm h)]
  exact (cob_through ((P i).run d) (fun x y => f (update (update C i y) j x)) (C j)).symm

theorem int_pull (h : i ≠ j) (d : ℕ) (f : Co n) :
    integrate P i d (pullback j f) = pullback j (integrate P i d f) := by
  funext C
  simp only [int_apply,pullback,move,update_of_ne (Ne.symm h),update_comm h]

theorem run_empty (hl : l.Nodup) (hi : i ∈ l) (he : e i = 0)
    (f : Co n) (hf : ∀ C : Box n, C i = [] → f C = 0) : run P e l (edge i f) = 0 := by
  induction l generalizing f with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rw [run_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · rw [he,int_edge_empty P _ _ hf,map_zero]
    have hji : j ≠ i := fun eq => hj (eq.symm ▸ hi)
    rw [int_edge_ne P hji]
    refine ih hl hi _ (fun C hC => ?_)
    rw [int_apply]
    have hz : (fun x => f (update C j x)) = 0 :=
      funext fun x => hf _ ((update_of_ne (Ne.symm hji) x C).trans hC)
    rw [hz,map_zero]

theorem run_step (hl : l.Nodup) (hi : i ∈ l) (he : 0 < e i)
    (f : Co n) : run P e l (edge i f) = run P (lower e i) l (f + pullback i f) := by
  induction l generalizing f with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    rw [run_cons,run_cons]
    rcases List.mem_cons.mp hi with rfl|hi
    · have ht : run P e l = run P (lower e i) l := run_congr P (fun a ha => by
        rw [lower,ite_eq_right]; exact fun eq => hj (eq ▸ ha))
      rw [ht,← Nat.sub_add_cancel he,int_edge]
      simp [lower]
    have hji : j ≠ i := fun eq => hj (eq.symm ▸ hi)
    rw [int_edge_ne P hji,ih hl hi,map_add (integrate P j (lower e i j)),int_pull P hji]
    simp only [lower,ite_eq_right hji]

theorem total_edge (i : Fin k) (e : Exps k) (f : Co n)
    (hf : ∀ C : Box n, C i = [] → f C = 0) :
    total P e (edge i f) =
      if 0 < e i then total P (lower e i) (f + pullback i f) else 0 := by
  by_cases he : 0 < e i
  · rw [ite_eq_left he]
    exact congrFun (run_step P (List.nodup_finRange k) (List.mem_finRange i) he f) (fun _ => [])
  rw [ite_eq_right he]
  exact congrFun (run_empty P (List.nodup_finRange k) (List.mem_finRange i)
    (e:=e) (by omega) f hf) (fun _ => [])

end TensorFrontiers.TR19.Hopf.Many
