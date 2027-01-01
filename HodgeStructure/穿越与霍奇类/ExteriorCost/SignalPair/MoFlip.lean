import MoRigid

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {M : I → I → ℤ} {t h r : ℤ} {x y : I → ℤ}
variable [DecidableEq I]

def Main (M : I → I → ℤ) (i j : I) := (if j=i then 2 else (0 : ℤ)) - M i j

def Back (M : I → I → ℤ) (i j : I) := - M i j

theorem flipped (M : I → I → ℤ) (x y : I → ℤ) (i : I) :
    readout (Main M) (Back M) x y i = 2*x i - ∑ j, M i j * (x j + y j) := by
  unfold readout Main Back
  calc
    _ = ∑ j, ((if j=i then 2 else (0 : ℤ)) * x j - M i j * (x j + y j)) := by
      apply sum_congr rfl
      intro j _
      ring
    _ = _ := by simp [sum_sub_distrib]

theorem kernel (T : Table M h t) (pt : 1 ≤ t)
    (hx : ∀ i, readout (Main M) (Back M) x y i = 0)
    (hy : ∀ i, readout (Main M) (Back M) y x i = 0) :
    ∀ i, x i = 0 ∧ y i = 0 := by
  have xy : x = y := by
    funext i
    have f := hx i
    have g := hy i
    rw [flipped] at f g
    simp_rw [add_comm (y _) (x _)] at g
    omega
  subst y
  have f : Fixed M x := by
    intro i
    have a := hx i
    simp only [flipped,mul_add,sum_add_distrib] at a
    omega
  intro i
  exact ⟨rigid T f pt i,rigid T f pt i⟩

theorem checks (T : Table M h t) (pt : 1 ≤ t) :
    Rows (Main M) (Back M) h (2*t) := by
  refine ⟨?_,?_,by omega,fun _ _ a b => kernel T pt a b⟩
  · intro i j
    have k := T.1 i j
    have q := T.2.1 i
    simp only [Main,Back,abs_le] at *
    split <;> first | omega | subst j; omega
  · intro i
    rw [show (∑ j, (Main M i j + Back M i j)) =
          readout (Main M) (Back M) (fun _ => 1) (fun _ => 1) i by simp [readout]]
    simp only [flipped,mul_add,mul_one,sum_add_distrib,T.2.2]
    omega

theorem ready (T : Table M h t) (pt : 1 ≤ t) (tr : t ≤ r) :
    AllTypes (Main M) (Back M) r := by
  intro c sc
  let u := fun i => (1 + c i)/2
  let v := fun i => 1-u i
  have s i : u i + v i = 1 := by dsimp [v]; omega
  have s' i : v i + u i = 1 := by rw [add_comm, s i]
  refine ⟨u,v,-t,by rw [abs_neg,abs_of_pos (by omega)]; exact tr,?_,?_,?_⟩
  · intro i
    have k := sc i
    simp only [abs_le,v,u]
    omega
  · intro i
    simp only [flipped,s,mul_one,T.2.2]
    dsimp [u]
    have k := sc i
    omega
  · intro i
    simp only [flipped,s',mul_one,T.2.2]
    dsimp [v,u]
    have k := sc i
    omega

end SignalPair
