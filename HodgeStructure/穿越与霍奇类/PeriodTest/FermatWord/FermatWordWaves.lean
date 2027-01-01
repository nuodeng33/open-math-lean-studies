import FermatWordPhase

namespace FermatWord
noncomputable section

variable {I : Type} [Fintype I]

def dot (h : I → ℤ) (z : I → ℝ) : ℝ := ∑ i, (h i : ℝ) * z i

theorem dot_add (h : I → ℤ) (y z : I → ℝ) :
    dot h (y+z) = dot h y + dot h z := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem add_dot (g h : I → ℤ) (z : I → ℝ) :
    dot (g+h) z = dot g z + dot h z := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem dot_scale (h : I → ℤ) (x : ℝ) (z : I → ℝ) :
    dot h (x • z) = x * dot h z := by
  simp [dot, mul_left_comm x, Finset.mul_sum]

def Waves (P : (I → ℝ) → ℂ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (a : T → ℂ) (h : T → I → ℤ),
    ∀ z : I → ℝ, P z = ∑ j, a j * phase (dot (h j) z)

theorem atom (a : ℂ) (h : I → ℤ) :
    Waves (fun z => a * phase (dot h z)) := by
  refine ⟨Unit, inferInstance, fun _ => a, fun _ => h, ?_⟩
  intro z
  simp

theorem waves_const (a : ℂ) : Waves (fun _ : I → ℝ => a) := by
  simpa only [dot, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero,
    phase_zero,mul_one] using atom a (0 : I → ℤ)

variable {P Q : (I → ℝ) → ℂ}

theorem Waves.add (hp : Waves P) (hq : Waves Q) : Waves (fun z => P z + Q z) := by
  obtain ⟨A,_,a,h,ha⟩ := hp
  obtain ⟨B,_,b,k,hb⟩ := hq
  refine ⟨A ⊕ B, inferInstance, Sum.elim a b, Sum.elim h k, ?_⟩
  intro z
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,ha,hb]

theorem Waves.mul (hp : Waves P) (hq : Waves Q) : Waves (fun z => P z * Q z) := by
  obtain ⟨A,_,a,h,ha⟩ := hp
  obtain ⟨B,_,b,k,hb⟩ := hq
  refine ⟨A × B, inferInstance, fun i => a i.1 * b i.2, fun i => h i.1 + k i.2, ?_⟩
  intro z
  simp only [ha,hb, Finset.sum_mul_sum, Fintype.sum_prod_type,add_dot,phase_add]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_mul_mul_comm _ _ _ _

theorem Waves.pow (hp : Waves P) (n : ℕ) : Waves (fun z => P z ^ n) := by
  induction n with
  | zero => simpa using (waves_const (I := I) 1)
  | succ n ih => simpa only [pow_succ] using ih.mul hp

theorem waves_prod {J : Type} (f : J → (I → ℝ) → ℂ) (h : ∀ i, Waves (f i))
    (s : Finset J) : Waves (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (waves_const (I := I) 1)
  | @insert j s hj ih => simpa only [Finset.prod_insert hj] using (h j).mul ih

end
end FermatWord
