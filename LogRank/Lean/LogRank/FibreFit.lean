module

public import LogRank.FibreModel

/-! Interpolating on a list of tests makes their value vectors independent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fibre

open Finset Matrix Module Switchboard Axis LogRankConjecture
open scoped Classical
variable {X Y Z A B I J : Type} {s q u a b c d h k m n r p : ℕ}

variable {g : (Fin q → X) → B → Bool} {S : Finset B}
variable {M : Model g a} {t w : Fin k → Fin q × X}

def Model.bank (M : Model g a) (S : Finset B) :=
  Submodule.span ℝ (M.d '' (↑S : Set B))

def Model.Fits (M : Model g a) (S : Finset B) (t : Fin k → Fin q × X) :=
  ∀ v : Fin k → ℝ, ∃ F ∈ M.bank S, ∀ i, F (t i) = v i

def vectors (M : Model g a) (S : Finset B) (t : Fin k → Fin q × X) (i : Fin k) (z : S) :=
  M.d z.val (t i)

theorem Model.Fits.independent (h : M.Fits S t) : Independent (vectors M S t) := by
  intro c hc i
  let L := ∑ j, c j • (LinearMap.proj (t j) : (Fin q × X → ℝ) →ₗ[ℝ] ℝ)
  have he (F : Fin q × X → ℝ) : L F = ∑ j, c j * F (t j) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  have hn : M.bank S ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    change L (M.d z) = 0
    rw [he]
    exact hc ⟨z,hz⟩
  obtain ⟨F,hF,hf⟩ := h (fun j => if j = i then 1 else 0)
  have hh := LinearMap.mem_ker.mp (hn hF)
  simpa [he,hf] using hh

theorem Model.enlarge (M : Model g a) (S : Finset B) (z : B) :
    M.bank S ≤ M.bank (insert z S) ∧ M.d z ∈ M.bank (insert z S) :=
  ⟨Submodule.span_mono (Set.image_mono (by simp)),
    Submodule.subset_span ⟨z,mem_insert_self _ _,rfl⟩⟩

theorem Model.Fits.zero (M : Model g a) : M.Fits ∅ (Fin.elim0 : Fin 0 → Fin q × X) :=
  fun _ => ⟨0,Submodule.zero_mem _,fun i => Fin.elim0 i⟩

end LogRank.Fibre
