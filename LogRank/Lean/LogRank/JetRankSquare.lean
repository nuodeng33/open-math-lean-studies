module

public import LogRank.JetRankRules

/-! The quadratic identity has span at most r squared plus r independently of its individual scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {K L Y : Type} [Fintype K] [Fintype L]

theorem listRank_tens (b : Y → K → ℝ) (c : Y → L → ℝ) :
    listRank (fun y => tens (b y) (c y)) ≤ listRank b * listRank c := by
  obtain ⟨D,u,hu⟩ := listRank_factor b
  obtain ⟨G,v,hv⟩ := listRank_factor c
  have hh := listRank_generated (kronecker D G) (fun y => tens (u y) (v y))
  simpa only [kron_tens,← hu,← hv,Fintype.card_prod,Fintype.card_fin] using hh

variable [Fintype Z]

theorem listRank_concat (f g : Y → Key Z d → ℝ) :
    listRank (fun y => concat (f y) (g y)) ≤ listRank f * listRank g :=
  (listRank_mulVec (merge Z d) (fun y => tens (f y) (g y))).trans (listRank_tens f g)

theorem listRank_quadratic (f : Y → Key Z d → ℝ) (a b : Y → ℝ) :
    listRank (fun y => b y • (concat (f y) (f y) + a y • f y)) ≤
      listRank f ^ 2 + listRank f := by
  rw [sq]
  exact (listRank_smul b _).trans
    ((listRank_add (fun y => concat (f y) (f y)) (fun y => a y • f y)).trans
      (Nat.add_le_add (listRank_concat f f) (listRank_smul a f)))

theorem listRank_column (I : Type) (f : Y → K → ℝ) :
    listRank (fun y => flat (Matrix.of fun w (_ : I) => f y w)) ≤ listRank f :=
  listRank_reindex (Prod.fst : K × I → K) f

end LogRank.Jet
