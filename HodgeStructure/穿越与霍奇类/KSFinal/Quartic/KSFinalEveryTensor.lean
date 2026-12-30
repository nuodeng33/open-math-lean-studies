import KSFinalTensorAction

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


variable {n : ℕ}

theorem dot_actual (d : ℚ) (x y : Fin 8 → ℝ) :
    ∑ i, x i*y i*(nuV d i:ℝ) = vDot ℝ d x y := by
  have h : nuV d = ![-d,1,1,-1,-1,-1,-1,-1] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  simp [Fin.sum_univ_succ,vDot]
  ring

theorem all_actions (d : ℚ) (T : ArrayT ℚ n)
    (h : ∀ i j, i≠j → action (eV d i * eV d j) T=0)
    (x y : Fin 8 → ℝ) (he : vDot ℝ d x y=0) :
    action (periodV ℝ d x y) (liftArray T) = 0 := by
  let f := linearAction (liftArray T)
  have hh (i j : Fin 8) (hij : i≠j) :
      f (base ℝ (eV d i) * base ℝ (eV d j)) = 0 := by
    rw [← map_mul]
    unfold f
    rw [action_cast,h _ _ hij]
    funext k
    simp [liftArray]
  have ha (i : Fin 8) :
      f (base ℝ (eV d i)*base ℝ (eV d i)) = (nuV d i:ℝ) • f 1 := by
    rw [← map_mul,eV_square,change_smul,map_one,map_smul]
    rfl
  change f _ = _
  rw [periodV,KSClifford.System.rotation,expandV,expandV,Finset.sum_mul,map_sum]
  have hu (i : Fin 8) :
      f (x i • base ℝ (eV d i) * (∑ j, y j • base ℝ (eV d j))) =
      (x i*y i*(nuV d i:ℝ)) • f 1 := by
    rw [Finset.mul_sum,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro j _ hj
      rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,hh i j (Ne.symm hj),
        smul_zero,smul_zero])]
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,ha,smul_smul,smul_smul]
  rw [Finset.sum_congr rfl (fun i _ => hu i),← Finset.sum_smul,dot_actual,he,zero_smul]

theorem universal_tensor (hd : 0 < d) (p : Parameters d) (T : ArrayT ℚ n) :
    action (periodV ℝ d (X p) (Y p)) (liftArray T) = 0 ↔
      ∀ x y : Fin 8 → ℝ, vDot ℝ d x x=1 → vDot ℝ d y y=1 → vDot ℝ d x y=0 →
        action (periodV ℝ d x y) (liftArray T) = 0 := by
  constructor
  · intro h x y _ _ he
    rw [frame_expand] at h
    obtain ⟨a,b,c,e⟩ := quit_rational T _ _ _ _ h
    apply all_actions d T _ x y he
    exact lie_generation hd p _ (stabilizer_closed T) ⟨a,b,c,e⟩
  · intro h
    obtain ⟨a,b,c⟩ := frame_norm p
    exact h _ _ a b c

end Quartic
end
end KSFinal
