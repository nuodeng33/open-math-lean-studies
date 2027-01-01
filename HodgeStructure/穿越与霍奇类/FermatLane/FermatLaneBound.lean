import FermatLaneHours

namespace FermatLane

variable {A : Type*} [AddCommGroup A]

theorem represent (x : Word) :
    (∑ i : Fin 110, x i • unit i) = x := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply]
  have he (i : Fin 110) : at110 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [Finset.sum_eq_single j]
  · simp [unit, he]
  · intro i _ hn
    simp [unit, he, Pi.single_eq_of_ne (Ne.symm hn)]
  · simp

theorem decomposition (x : Word) :
    ∃ a ∈ enlarged, ∃ c : Fin 20 → ℤ, a + free c = x := by
  have hx : x ∈ big := by
    rw [← represent x]
    exact Submodule.sum_mem big (fun i _ => big.smul_mem _ (one_step i.val i.isLt))
  obtain ⟨a,ha,b,⟨c,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
  exact ⟨a,ha,c,he⟩

def evaluate (f : ℕ → ℤ) : Word →ₗ[ℤ] ℤ :=
  ∑ i : Fin 110, (LinearMap.proj i).smulRight (f i.val)

theorem evaluate_at (f : ℕ → ℤ) (i : ℕ) :
    evaluate f (unit i) = f (i%110) := by
  simp only [evaluate, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single (at110 i)]
  · simp [unit,at110]
  · intro j _ hj
    simp [unit, Pi.single_eq_of_ne hj]
  · simp

end FermatLane
