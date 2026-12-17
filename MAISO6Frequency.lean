module

public import MAISO6Model

@[expose] public section

/-! A delta lookup cannot be a constant plus one harmonic on a cyclic
group of order ≥ 4. No primality assumption and no Fourier search. -/
namespace MAIS.O6
noncomputable section
open Real
variable {p : ℕ}

def spike (v : ℝ) (a x : Fin p) := if a=x then v else 0

private theorem angles [NeZero p] (k : ℕ) (x d : Fin p) :
    C k (x+d) = Real.cos (phase p k * (x.val + (d.val:ℝ))) ∧
    S k (x+d) = Real.sin (phase p k * (x.val + (d.val:ℝ))) := by
  have hh : (x+d).val + p*((x.val+d.val)/p) = x.val+d.val := Nat.mod_add_div _ _
  have hr : ((x+d).val:ℝ) + p*(((x.val+d.val)/p:ℕ):ℝ) = x.val+(d.val:ℝ) := by
    exact_mod_cast hh
  have ha : phase p k * (x+d).val = phase p k * (x.val + (d.val:ℝ)) -
      ((k*((x.val+d.val)/p):ℕ):ℝ) * (2*π) := by
    have hp : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    rw [← hr,Nat.cast_mul]
    unfold phase
    field_simp
    ring
  rw [C,S,ha,cos_sub_nat_mul_two_pi,sin_sub_nat_mul_two_pi]
  exact ⟨rfl,rfl⟩

private theorem harmonic_step (A B D u v : ℝ) :
    let g := fun z => A+B*cos z + D*sin z
    g (u+2*v) + g u = 2*A+2*cos v * (g (u+v)-A) := by
  dsimp only
  rw [show u+2*v = u+v+v by ring,cos_add (u+v),sin_add (u+v),cos_add,sin_add]
  linear_combination (-B*cos u - D*sin u) * Real.sin_sq_add_cos_sq v

theorem spike_mixed [NeZero p] (hp : 4 ≤ p) (k : ℕ) {v : ℝ} (hv : v ≠ 0)
    (a : Fin p) : ¬ harmonic k (spike v a) := by
  rintro ⟨A,B,D,h⟩
  let u := phase p k * a.val
  let w := phase p k
  let g := fun z => A+B*cos z + D*sin z
  have hz : g u = v := by simpa [g,u,C,S,spike] using (h a).symm
  have hh (n : ℕ) (hn : 0 < n) (hl : n < p) : g (u + n*w) = 0 := by
    let d : Fin p := ⟨n,hl⟩
    have hd : d ≠ 0 := fun e => hn.ne' (congrArg Fin.val e)
    have ha : a ≠ a+d := fun e => hd (add_left_cancel (e.symm.trans (add_zero a).symm))
    specialize h (a+d)
    rw [spike,if_neg ha,(angles k a d).1,(angles k a d).2] at h
    rw [show u+n*w = phase p k * (a.val+(d.val:ℝ)) by unfold u w d; dsimp; ring]
    exact h.symm
  have h1 : g (u+w) = 0 := by simpa only [Nat.cast_one,one_mul] using hh 1 (by omega) (by omega)
  have h2 : g (u+2*w) = 0 := by simpa using hh 2 (by omega) (by omega)
  have h3 : g (u+3*w) = 0 := by simpa using hh 3 (by omega) (by omega)
  have m : g (u+2*w)+g u = 2*A + 2*cos w * (g (u+w)-A) := harmonic_step _ _ _ _ _
  have n : g (u+w+2*w)+g (u+w) = 2*A + 2*cos w * (g (u+w+w)-A) := harmonic_step _ _ _ _ _
  rw [h2,hz,h1] at m
  rw [show u+w+2*w=u+3*w by ring,show u+w+w=u+2*w by ring,h3,h1,h2] at n
  apply hv
  linarith

#print axioms spike_mixed
end
end MAIS.O6
