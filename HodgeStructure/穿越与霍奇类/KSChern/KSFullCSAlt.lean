import KSFullCSFiniteCoord

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

variable {A K : Forms N}

attribute [local irreducible] field
set_option maxHeartbeats 450000 in
theorem continuousTriangle (K : Forms N) (s : smooth A) (x : V) :
    Continuous (fun v : Fin 3 → V => triangle K A (v 0) (v 1) (v 2) x) := by
  have c (i : Fin 3) : Continuous (fun v : Fin 3 → V => v i) := continuous_apply i
  have p (i : Fin 3) : Continuous (fun v : Fin 3 → V => K (v i) x) :=
    (continuousA K x).comp (c i)
  have q (i j : Fin 3) : Continuous (fun v : Fin 3 → V => field A (v i) (v j) x) :=
    (continuousField s x).comp ((c i).prodMk (c j))
  have z (i j k : Fin 3) : Continuous (fun v : Fin 3 → V => pair (K (v i) x)
      (field A (v j) (v k) x)) := (tau N).continuous.comp ((p i).mul (q j k))
  exact ((z 0 1 2).sub (z 1 0 2)).add (z 2 0 1)

def threeDec : DecidableEq (Fin 3) := inferInstance

def triMulti (K : Forms N) (s : smooth A) (x : V) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => V) ℝ where
  toFun v := triangle K A (v 0) (v 1) (v 2) x
  map_update_add' := by
    intro h m i u v
    have e : h = threeDec := Subsingleton.elim _ _
    subst h
    fin_cases i <;>
      simp [triangle,Function.update,map_add,fieldAdd s,fieldAdd' s,pairAdd,pairAdd'] <;> ring
  map_update_smul' := by
    intro h m i c u
    have e : h = threeDec := Subsingleton.elim _ _
    subst h
    fin_cases i <;>
      simp [triangle,Function.update,map_smul,fieldScale s,fieldScale' s,pairScale,pairScale'] <;> ring
  cont := continuousTriangle K s x

def triForm (K : Forms N) (s : smooth A) (x : V) : Flat C 3 where
  toContinuousMultilinearMap := triMulti K s x
  map_eq_zero_of_eq' := by
    intro v i j h e
    change triangle K A (v 0) (v 1) (v 2) x = 0
    have front (u t : V) : triangle K A u u t x = 0 := by
      simp [triangle,fieldDiagonal,pair]
    have last (u t : V) : triangle K A u t t x = 0 := by
      simp [triangle,fieldDiagonal,pair]
    have middle (u t : V) : triangle K A u t u x = 0 := by
      rw [triangle,fieldDiagonal,skewField A t u,Pi.neg_apply,pairNeg']
      simp [pair]
    have k : ∀ l : Fin 3, l=0 ∨ l=1 ∨ l=2 := by decide
    rcases k i with rfl|rfl|rfl <;> rcases k j with rfl|rfl|rfl <;>
      first | contradiction | (rw [h]; first | rw [front] | rw [middle] | rw [last])

end
end KSChern
