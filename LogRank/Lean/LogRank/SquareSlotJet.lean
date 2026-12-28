module

public import LogRank.JetUnits
public import LogRank.PairEnergy

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression


variable {Z : Type} [Fintype Z] {d : ℕ}

def mixChain : {s : ℕ} → (Fin s → (Key Z d → ℝ)) → Key Z d → ℝ
  | 0, _ => one Z d
  | _ + 1, u => mix (u 0) (mixChain (fun i => u i.succ))

def read {I : Type} (H : Matrix (Key Z d) I ℝ) (p : Key Z d → ℝ)
    (s : ℕ) (y : Fin s → I) : ℝ :=
  p ⬝ᵥ mixChain (fun i => H.col (y i))

open scoped Classical in
/-- Delete the empty row, keeping the empty column. -/
def hankel (v : Key Z d → ℝ) : Matrix (Key Z d) (Key Z d) ℝ :=
  Matrix.of fun a b => if a = empty Z d then 0 else
    ((merge Z d)ᵀ *ᵥ v) (a,b)

def Tiny (f v : Key Z d → ℝ) (ε : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ d → ∀ B : Matrix (Key Z d) (Key Z d) ℝ,
    ∀ t : ℝ, 1 ≤ t → Moment.opLE B t → Moment.Contractive (hankel v * B) →
    en (read (hankel v * B) (concat f f) s) ≤ (ε*t)^2

def Inverts (d : ℕ) (C : ℝ) : Prop :=
  ∀ {Z : Type} [Fintype Z] (f v : Key Z d → ℝ) (k : ℕ),
    en f ≤ 1 → en v ≤ 1 →
    v ∈ Submodule.span ℝ (Set.range (Jet.eval (Z := Z) (d := d))) → f (empty Z d) = 0 →
    DegreeLE f k → 2*k ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Tiny f v ε →
    |f ⬝ᵥ v|^4 ≤ C * ε

end LogRank.Square
