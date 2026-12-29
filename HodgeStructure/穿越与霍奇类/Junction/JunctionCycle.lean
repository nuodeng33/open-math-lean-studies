import JunctionBase

noncomputable section

namespace StarGlue

open Module

variable {d : ℕ}

def jump (i : Fin d) : Fin d :=
  ⟨(i.val+1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem fixed_free (hd : 2 ≤ d) (i : Fin d) : i ≠ jump i := by
  intro hf
  have he : i.val = (i.val+1) % d := congrArg Fin.val hf
  by_cases h : i.val+1 < d
  · rw [Nat.mod_eq_of_lt h] at he
    omega
  · have h' : i.val+1 = d := by omega
    rw [h',Nat.mod_self] at he
    omega

theorem circulate (P : Fin d → Prop) (i : Fin d) (hi : P i)
    (hn : ∀ j, P j → P (jump j)) : ∀ j, P j := by
  have hd := Nat.zero_lt_of_lt i.isLt
  let u (n : ℕ) : Fin d := ⟨n % d, Nat.mod_lt n hd⟩
  have step (n : ℕ) : u (n+1) = jump (u n) := by
    apply Fin.ext
    exact (Nat.mod_add_mod n d 1).symm
  have all (n : ℕ) (h : i.val ≤ n) : P (u n) := by
    induction n, h using Nat.le_induction with
    | base =>
      have e : u i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
      rwa [e]
    | succ n _ ih => rw [step]; exact hn _ ih
  intro j
  have ej : u (d + j.val) = j := by
    apply Fin.ext
    simp only [u,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]
  rw [← ej]
  exact all _ (by omega)

variable (K : Type*) [Field K]

def coeff {k : ℕ} : Fin (k+2) → K := Fin.cases (-((k+1 : ℕ) : K)) (fun _ => 1)

theorem coeff_ne [CharZero K] {k : ℕ} (j : Fin (k+2)) : coeff K j ≠ 0 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simp only [coeff,Fin.cases_zero,neg_ne_zero,Nat.cast_ne_zero]
    omega
  · simp [coeff]

theorem coeff_sum (k : ℕ) : ∑ j : Fin (k+2), coeff K j = 0 := by
  rw [Fin.sum_univ_succ]
  simp [coeff]

theorem pin_basis {I : Type*} [DecidableEq I] [Fintype I] (v : I → K) :
    ∑ i, v i • (Pi.single i 1 : I → K) = v := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hn
    simp [Pi.single_eq_of_ne (Ne.symm hn)]
  · simp

end StarGlue
