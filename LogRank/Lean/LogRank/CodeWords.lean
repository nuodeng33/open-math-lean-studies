module

public import LogRank.StartCharts

/-! Convert words to the exact feature alphabet in the list criterion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


def symbols (e : Z ≃ V) (w : Key Z k) : Angle.words V (k+1) :=
  ⟨⟨w.val.length,Nat.lt_succ_of_le w.property⟩,fun i => e (w.val.get i)⟩

omit [Fintype Z] [Fintype V] in
theorem symbols_back (e : Z ≃ V) (w : Key Z k) :
    (ofWord (symbols e w)).val.map e.symm = w.val := by
  change (List.ofFn (fun i : Fin w.val.length => e (w.val.get i))).map e.symm = _
  rw [List.map_ofFn]
  simp [Function.comp_def]

def codeWord (e : Z ≃ V) (k : ℕ) : Key Z k ↪ Angle.words V (k+1) where
  toFun := symbols e
  inj' := by
    intro w u h
    exact Subtype.ext (by rw [← symbols_back e w,h,symbols_back])

def relabel (e : Z ≃ V) (z : X → Z → ℝ) := fun x => z x ∘ e.symm

theorem relabel_en (e : Z ≃ V) (z : X → Z → ℝ) (x : X) : en (relabel e z x) = en (z x) :=
  Equiv.sum_comp e.symm (fun i => z x i * z x i)

def costWord (w : Key Z k) : ℝ := w.val.length.factorial

omit [Fintype Z] in
theorem cost_pos (w : Key Z k) : 0 < costWord w := by
  unfold costWord
  exact_mod_cast Nat.factorial_pos w.val.length

omit [Fintype Z] in
theorem cost_le (w : Key Z k) : costWord w ≤ k.factorial := by
  unfold costWord
  exact_mod_cast Nat.factorial_le w.property

omit [Fintype Z] [Fintype V] in
theorem code_feature (e : Z ≃ V) (z : X → Z → ℝ) (x i : X) (w : Key Z k) :
    Angle.features (relabel e z) 1 x (k+1) i (codeWord e k w) =
      √(1 / costWord w) * Jet.eval (z i-z x) w := by
  change √((1:ℝ)^w.val.length / costWord w) *
    (∏ j : Fin w.val.length, (z i (e.symm (e (w.val.get j))) -
        z x (e.symm (e (w.val.get j))))) = _
  simp only [one_pow,Equiv.symm_apply_apply]
  congr 1
  have hv := List.map_ofFn (g := z i-z x) (f := w.val.get)
  rw [List.ofFn_get] at hv
  rw [Jet.eval,hv,Fin.prod_ofFn]
  rfl

end LogRank.Rounds
