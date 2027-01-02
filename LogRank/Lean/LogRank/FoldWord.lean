module

public import LogRank.GradeBasic

/-! Letter injections induce compatible isometries on all finite word spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Moment Grade
variable {X Y Z V I L H : Type} {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}


def along (d : ℕ) (e : Z ↪ V) : Key Z d ↪ Key V d where
  toFun a := ⟨a.val.map e,by rw [List.length_map]; exact a.property⟩
  inj' := by
    intro a b h
    exact Subtype.ext ((List.map_injective_iff.mpr e.injective) (congrArg Subtype.val h))

def inject (d : ℕ) (e : Z ↪ V) : Matrix (Key V d) (Key Z d) ℝ :=
  Matrix.of fun a b => if a = along d e b then 1 else 0

theorem along_length (e : Z ↪ V) (a : Key Z d) :
    (along d e a).val.length = a.val.length := List.length_map e

theorem along_empty (d : ℕ) (e : Z ↪ V) :
    along d e (empty Z d) = empty V d := rfl

theorem along_wt (e : Z ↪ V) (he : ∀ a, u (e a) = w a) (a : Key Z d) :
    wt u (along d e a) = wt w a := by
  change ((a.val.map e).map u).sum = _
  rw [List.map_map,show u ∘ e = w from funext he]
  rfl

theorem along_trans (e : Z ↪ V) (g : V ↪ I) (a : Key Z d) :
    along d (e.trans g) a = along d g (along d e a) := by
  apply Subtype.ext
  change a.val.map (g ∘ e) = (a.val.map e).map g
  rw [List.map_map]

theorem inject_refl (d : ℕ) (Z : Type) : inject d (Function.Embedding.refl Z) = 1 := by
  have ha (a : Key Z d) : along d (Function.Embedding.refl Z) a = a := by
    apply Subtype.ext
    exact List.map_id _
  ext a b
  simp only [inject,of_apply,ha,Matrix.one_apply]

theorem inject_pull [Fintype V] (e : Z ↪ V) (v : Key V d → ℝ) (a : Key Z d) :
    ((inject d e)ᵀ *ᵥ v) a = v (along d e a) := by
  change (∑ i, inject d e i a * v i) = _
  rw [sum_eq_single_of_mem (along d e a) (mem_univ _) (fun i _ hi => by simp [inject,hi])]
  simp [inject]

theorem inject_mulVec [Fintype Z] (e : Z ↪ V) (v : Key Z d → ℝ) (a : Key Z d) :
    (inject d e *ᵥ v) (along d e a) = v a := by
  simp [mulVec,dotProduct,inject,ite_mul]

theorem inject_zero [Fintype Z] (e : Z ↪ V) (v : Key Z d → ℝ) (a : Key V d)
    (ha : a ∉ Set.range (along d e)) : (inject d e *ᵥ v) a = 0 := by
  exact sum_eq_zero fun i _ => by
    have hi : a ≠ along d e i := fun h => ha ⟨i,h.symm⟩
    simp [inject,hi]

theorem inject_trans [Fintype V] (d : ℕ) (e : Z ↪ V) (g : V ↪ I) :
    inject d (e.trans g) = inject d g * inject d e := by
  ext a b
  rw [Matrix.mul_apply,sum_eq_single_of_mem (along d e b) (mem_univ _)
    (fun i _ hi => by simp [inject,hi])]
  simp only [inject,of_apply,along_trans,↓reduceIte,mul_one]

theorem inject_left [Fintype Z] [Fintype V] (e : Z ↪ V) (v : Key Z d → ℝ) :
    (inject d e)ᵀ *ᵥ inject d e *ᵥ v = v := by
  funext a
  rw [inject_pull,inject_mulVec]

end LogRank.Fold
