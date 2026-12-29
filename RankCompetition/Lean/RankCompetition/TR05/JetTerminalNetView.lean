module

public import RankCompetition.TR05.JetTerminalNetData
public import RankCompetition.TR05.JetTerminalViews

/-!
Independent auxiliary grids record every primary row of a source.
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
namespace Net

abbrev Board (T A : Type) (N : ℕ) := T → Aux A N
abbrev Study (T A B : Type) (N : ℕ) := Submodule ℝ (Board T A N × Grid A B)

def list (N : ℕ) (z : Seed A B) (p : ℕ) : Aux A N :=
  fun x => if x.2.val ≤ p then upto (dx z) (p-x.2.val) x.1 else 0

def joiner (T : Type) (z : Seed A B) (p : ℕ) (q : Fin N) : Board T A N × Grid A B :=
  (fun _ => stamp z p q,lastCell z p q.val)

variable (D : Net I) (i : I)

abbrev Room (A B : Type) := Study (↥(D.F i)) A B (D.n i)

structure View (z : I → Seed A B) (M : D.Room i A B) : Prop where
  ownX : ∀ p < D.n (D.f i), ∀ t, (0,outer (dx (z (D.f i)) p) t) ∈ M
  ownY : ∀ p < D.n (D.f i), ∀ t, (0,outer t (dy (z (D.f i)) p)) ∈ M
  spread : ∀ s ∈ D.F i, ∀ p < D.n s, ∀ t, (0,outer t (dy (z s) p)) ∈ M
  radial : ∀ s, ∀ p < D.n s, (0,line (z s) p) ∈ M
  ticket : ∀ s : ↥(D.F i), ∀ p < D.n s.val, ∀ q : Fin (D.n i),
    (Pi.single s (outer (dx (z s.val) p) (basisPoint q)),0) ∈ M
  initial : ∀ s : ↥(D.F i), ∀ p < D.n i, (Pi.single s (list (D.n i) (z i) p),0) ∈ M
  whole : ∀ (p : ℕ) (q : Fin (D.n i)), p+q.val<D.n i →
    joiner (↥(D.F i)) (z i) p q ∈ M
  cut : ∀ (p : ℕ) (q t : Fin (D.n i)), p<D.n i → p+q.val=D.n i-1+t.val →
    joiner (↥(D.F i)) (z i) p q - joiner (↥(D.F i)) (z i) (D.n i-1) t ∈ M

def test (z : I → Seed A B) : D.Room i A B where
  carrier := {x | ∀ M, D.View i z M → x ∈ M}
  zero_mem' := fun M _ => M.zero_mem
  add_mem' := fun hx hy M h => M.add_mem (hx M h) (hy M h)
  smul_mem' := fun c _ hx M h => M.smul_mem c (hx M h)

theorem base (z : I → Seed A B) : D.View i z (D.test i z) where
  ownX := fun p hp t _ h => h.ownX p hp t
  ownY := fun p hp t _ h => h.ownY p hp t
  spread := fun s hs p hp t _ h => h.spread s hs p hp t
  radial := fun s p hp _ h => h.radial s p hp
  ticket := fun s p hp q _ h => h.ticket s p hp q
  initial := fun s p hp _ h => h.initial s p hp
  whole := fun p q hp _ h => h.whole p q hp
  cut := fun p q t hp hq _ h => h.cut p q t hp hq

variable {T : Type}

def front (M : Study T A B N) : Submodule ℝ (Board T A N) := M.map (LinearMap.fst ..)

def back (M : Study T A B N) : Space A B := M.comap (LinearMap.inr ..)

theorem balance (M : Study T A B N) [Fintype T] [Fintype A] [Fintype B] :
    finrank ℝ M = finrank ℝ (front M) + finrank ℝ (back M) := by
  let l := (LinearMap.fst ℝ (Board T A N) (Grid A B)).comp M.subtype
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

end Net

end Terminal

end RankCompetition.TR05.Jet
