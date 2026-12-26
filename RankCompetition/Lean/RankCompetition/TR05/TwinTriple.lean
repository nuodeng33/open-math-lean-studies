module

public import RankCompetition.TR05.TwinSystem
public import RankCompetition.TR05.MixedChart

/-!
Pass to all three factors of the actual Segre chart in a fixed order.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

open Block Growth Mixed
variable {n : Fin 3 → ℕ} {k : ℕ}

abbrev Row (n : Fin 3 → ℕ) (D : Type) :=
  ArrayData (Fin (n 0)) (Fin (n 1)) (Fin (n 2)) D
abbrev Index (n : Fin 3 → ℕ) :=
  Fin (n 2) × Fin (n 0) × Fin (n 1)

def three {T : Fin 3 → Type} (x : T 0) (y : T 1) (z : T 2) : ∀ i, T i :=
  Fin.cons (α:=T) x (Fin.cons (α:=fun i => T i.succ) y
    (Fin.cons (α:=fun i => T i.succ.succ) z (fun i => i.elim0)))

def atCell (q : Index n) : Cell n univ :=
  fun i => three (T:=fun i => Fin (n i)) q.2.1 q.2.2 q.1 i.val

def pack (a : Fin (n 0) → ℝ) (b : Fin (n 1) → ℝ)
    (c : Fin (n 2) → ℝ) : Raw n univ :=
  fun i => three (T:=fun i => Fin (n i) → ℝ) a b c i.val

variable (a : Fin (n 0) → ℝ) (b : Fin (n 1) → ℝ) (c : Fin (n 2) → ℝ)

theorem prod_pack (q : Index n) :
    prodCell (pack (n:=n) a b c) (atCell q) = a q.2.1 * b q.2.2 * c q.1 := by
  let f (i : Fin 3) := three (T:=fun i => Fin (n i) → ℝ) a b c i
    (three (T:=fun i => Fin (n i)) q.2.1 q.2.2 q.1 i)
  change (∏ i : ↥(univ : Finset (Fin 3)), f i) = _
  rw [← prod_subtype univ (fun _ => Iff.rfl) f,Fin.prod_univ_three]
  rfl

theorem ell_pack (q : Index n) :
    ell (pack (n:=n) a b c) (atCell q) = a q.2.1 + b q.2.2 + c q.1 := by
  let f (i : Fin 3) := three (T:=fun i => Fin (n i) → ℝ) a b c i
    (three (T:=fun i => Fin (n i)) q.2.1 q.2.2 q.1 i)
  change (∑ i : ↥(univ : Finset (Fin 3)), f i) = _
  rw [← sum_subtype univ (fun _ => Iff.rfl) f,Fin.sum_univ_three]
  rfl

theorem pack_clean (ha : ∀ x, a x ≠ 0) (hb : ∀ y, b y ≠ 0) (hc : ∀ z, c z ≠ 0) :
    Nonvanishing (pack (n:=n) a b c) := by
  rintro ⟨i,_⟩
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

end RankCompetition.TR05.Twin
