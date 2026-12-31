import OddIntegral

namespace OddSource

def cyclicRows : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, 0,-1; -1, 2, 0; 0,-1, 2]

theorem cyclicEquation (u : Fin 3 → ℤ) :
    u ∈ Submodule.span ℤ (Set.range (fun i => cyclicRows i)) ↔ 7 ∣ u 0+4*u 1+2*u 2 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      fin_cases i <;> norm_num [cyclicRows]
    | zero => simp
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      simp only [Pi.add_apply]
      exact ⟨a+b,by omega⟩
    | smul a x _ hx =>
      obtain ⟨d,hd⟩ := hx
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨a*d, by linarith [congrArg (fun t : ℤ => a*t) hd]⟩
  · rintro ⟨b,hb⟩
    let c := 2*b-u 1
    let a := 2*c-u 2
    have he : u = a • cyclicRows 0 + b • cyclicRows 1 + c • cyclicRows 2 := by
      funext i
      fin_cases i <;> norm_num [Pi.smul_apply, cyclicRows, a, c] <;> omega
    let S := Submodule.span ℤ (Set.range (fun i => cyclicRows i))
    have hd (t : ℤ) (i : Fin 3) : t • cyclicRows i ∈ S :=
      S.smul_mem t (Submodule.subset_span ⟨i,rfl⟩)
    rw [he]
    exact S.add_mem (S.add_mem (hd _ _) (hd _ _)) (hd _ _)

theorem cyclicFails : Submodule.span ℤ (Set.range (fun i => cyclicRows i)) ≠ ⊤ := by
  intro h
  have hd := (cyclicEquation ![1, 0, 0]).mp (by rw [h]; exact Submodule.mem_top)
  norm_num at hd

end OddSource
