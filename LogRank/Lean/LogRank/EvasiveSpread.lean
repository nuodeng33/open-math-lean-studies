module

public import LogRank.EvasivePath
public import LogRank.SampleRank

/-! Every short sublist retains most of its rank. Positions are distinct even when sampling with replacement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {M : Matrix X Y ℝ} {a : Fin m → X} {g : ℕ}

def Spread (M : Matrix X Y ℝ) (r g : ℕ) (a : Fin m → X) : Prop :=
  ∀ (k : ℕ), 0 < k → k ≤ r → ∀ e : Fin k ↪ Fin m,
    g*k < g*(M.submatrix (a ∘ e) id).rank + k

variable [Finite Y]

theorem Spread.injective (h : Spread M r g a) (hr : 2 ≤ r) (hg : 2 ≤ g) :
    Function.Injective a := by
  intro i j he
  by_contra hij
  let e : Fin 2 ↪ Fin m := ⟨![i,j],by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [hij,Ne.symm hij]⟩
  have hc : (M.submatrix (a ∘ e) id).rank ≤ 1 := by
    let u : Unit → X := fun _ => a j
    have hf : a ∘ e = u ∘ (fun _ => ()) := by
      funext k
      fin_cases k
      · exact he
      · rfl
    rw [hf]
    exact (Matrix.rank_submatrix_le (M.submatrix u id) (fun _ : Fin 2 => ()) id).trans
      ((rank_le_card_height _).trans (by simp))
  have hh := h 2 (by decide) hr e
  have ht := Nat.mul_le_mul_left g hc
  omega

theorem Spread.large {U : Finset (Fin m)} (h : Spread M r g a)
    (hk : 0 < k) (hr : k ≤ r) (hu : k ≤ U.card) :
    g*k < g*(M.submatrix (fun i : U => a i.val) id).rank + k := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card ↥U by simpa)
  have h₁ := h k hk hr (e.trans (Function.Embedding.subtype _))
  have h₂ := Matrix.rank_submatrix_le (M.submatrix (fun i : U => a i.val) id) e id
  exact h₁.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ h₂) _)

end LogRank.Evasive
