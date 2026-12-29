module

public import RankCompetition.TR05.JetTerminalPairs

/-!
A linear relation recording both projected and residual columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Terminal
open Circuit Polynomial RankCompetition.TR05.Group
variable {I A B : Type} {N u k L a b d r : ℕ}
abbrev Aux (A : Type) (N : ℕ) := Grid A (Fin N)
abbrev Desk (A B : Type) (N : ℕ) := Submodule ℝ (Aux A N × Grid A B)

def stamp (z : Seed A B) (p : ℕ) (q : Fin N) : Aux A N :=
  outer (upto (dx z) p) (basisPoint q)

def pair (z : Seed A B) (p : ℕ) (q : Fin N) : Aux A N × Grid A B :=
  (stamp z p q,lastCell z p q.val)

variable {s j v : ℕ}

/-- A trial only uses one last row. The auxiliary grid records the cost
in the preceding row of revealing each last-row derivative. -/
structure View (N s j u v : ℕ) (z y w : Seed A B) (M : Desk A B N) : Prop where
  ownX : ∀ p < j, ∀ t, (0,outer (dx w p) t) ∈ M
  ownY : ∀ p < j, ∀ t, (0,outer t (dy w p)) ∈ M
  cell : ∀ p q, p+q<s → (0,mainCell y p q) ∈ M
  step : ∀ p q, p+1<s → q+1<s → (0,mainCell y (p+1) q-mainCell y p (q+1)) ∈ M
  spread : 0<v → ∀ p < s, ∀ t, (0,outer t (upto (dy y) p)) ∈ M
  radial : ∀ p < N, (0,line z p) ∈ M
  fill : u=0 → ∀ x, (x,0) ∈ M
  ticket : ∀ p < s, ∀ q : Fin N, (stamp y p q,0) ∈ M
  whole : 0<u → ∀ (p : ℕ) (q : Fin N), p+q.val<N → pair z p q ∈ M
  cut : 0<u → ∀ (p : ℕ) (q t : Fin N), p<N → p+q.val=N-1+t.val →
    pair z p q - pair z (N-1) t ∈ M

def trial (N s j u v : ℕ) (z y w : Seed A B) : Desk A B N where
  carrier := {x | ∀ M, View N s j u v z y w M → x ∈ M}
  zero_mem' := fun M _ => M.zero_mem
  add_mem' := fun hx hy M h => M.add_mem (hx M h) (hy M h)
  smul_mem' := fun c _ hx M h => M.smul_mem c (hx M h)

theorem base (N s j u v : ℕ) (z y w : Seed A B) :
    View N s j u v z y w (trial N s j u v z y w) where
  ownX := fun p hp t _ h => h.ownX p hp t
  ownY := fun p hp t _ h => h.ownY p hp t
  cell := fun p q hp _ h => h.cell p q hp
  step := fun p q hp hq _ h => h.step p q hp hq
  spread := fun hv p hp t _ h => h.spread hv p hp t
  radial := fun p hp _ h => h.radial p hp
  fill := fun hu x _ h => h.fill hu x
  ticket := fun p hp q _ h => h.ticket p hp q
  whole := fun hu p q hp _ h => h.whole hu p q hp
  cut := fun hu p q t hp hq _ h => h.cut hu p q t hp hq

def front (M : Desk A B N) : Space A (Fin N) := M.map (LinearMap.fst ..)

def back (M : Desk A B N) : Space A B := M.comap (LinearMap.inr ..)

theorem balance (M : Desk A B N) [Fintype A] [Fintype B] :
    finrank ℝ M = finrank ℝ (front M) + finrank ℝ (back M) := by
  let l := (LinearMap.fst ℝ (Aux A N) (Grid A B)).comp M.subtype
  let e : (back M) ≃ₗ[ℝ] l.ker :=
    { toFun := fun x => ⟨⟨(0,x.val),x.property⟩,rfl⟩
      invFun := fun x => ⟨x.val.val.2,by
        change (0,x.val.val.2) ∈ M
        rw [← show x.val.val.1 = 0 from x.property]
        exact x.val.property⟩
      left_inv := by intro x; rfl
      right_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (show x.val.val.1 = 0 from x.property).symm rfl
      map_add' := by intro x y; ext <;> simp
      map_smul' := by intro c x; ext <;> simp }
  have hr : l.range = front M := by
    rw [show l=(LinearMap.fst ..).comp M.subtype from rfl,LinearMap.range_comp,
      Submodule.range_subtype]
    rfl
  rw [← hr,e.finrank_eq,l.finrank_range_add_finrank_ker]

end Terminal

end RankCompetition.TR05.Jet
