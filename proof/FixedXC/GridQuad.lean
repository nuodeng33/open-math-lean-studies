module

public import FixedXC.GridFold
public import PolygonXC.Planar
public import Mathlib.Tactic.FinCases

/-! A single dictionary for all nonnegative quadratics on the integer grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

namespace Spatial.Grid
open PolygonXC PolygonXC.Share

variable {N k : ℕ} {J : Type}

def slopes (N : ℕ) : Dictionary (Fin N) (Fin 2) where
  row i := ![max ((i.val:ℝ)-(reflect i).val) 0,max (((reflect i).val:ℝ)-i.val) 0]
  nn i j := by fin_cases j <;> exact le_max_right _ _

theorem fold_step (L : Fin N → J → ℝ) (hq : ∀ j, Quad (fun i => L i j))
    (hw : Width (fun i j => folded (fun a => L a j) i) k) : Width L (k+2) := by
  obtain ⟨U,hn,he⟩ := hw
  let D : Dictionary (Fin N) (Fin k) := ⟨fun i => U (small i),fun i => hn _⟩
  refine (D.join (slopes N)).width (by simp) (fun j => ?_)
  obtain ⟨c,hc,heq⟩ := he j
  obtain ⟨_,b,hb⟩ := fold_data (hq j)
  let a : Fin 2 → ℝ := ![max b 0,max (-b) 0]
  have ha : ∀ i, 0 ≤ a i := by intro i; fin_cases i <;> exact le_max_right _ _
  refine ⟨Sum.elim c a,Sum.rec hc ha,fun i => ?_⟩
  rw [Fintype.sum_sum_type,Fin.sum_univ_two]
  change L i j = (∑ g, U (small i) g * c g) + _
  rw [←heq]
  exact hb i

/-- Two new nonnegative generators per halving, with the initial
one- or two-point alphabet handled by coordinate generators. -/
theorem quad_width (hk : 0 < k) (hs : N ≤ 2^k) (L : Fin N → J → ℝ)
    (hn : ∀ i j, 0 ≤ L i j) (hq : ∀ j, Quad (fun i => L i j)) : Width L (2*k) := by
  induction k, hk using Nat.le_induction generalizing N with
  | base =>
    refine Width.pad (s := N) ?_ (by simpa using hs)
    refine ⟨fun i j => if i = j then 1 else 0,fun i j => ?_,
      fun j => ⟨fun i => L i j,fun i => hn i j,fun i => by simp [ite_mul]⟩⟩
    by_cases h : i = j <;> simp [h]
  | succ k _ ih =>
    rw [Nat.mul_succ]
    apply fold_step L hq
    apply ih
    · rw [pow_succ] at hs
      unfold half
      omega
    · exact fun i j => le_min (hn _ j) (hn _ j)
    · exact fun j => (fold_data (hq j)).1

end Spatial.Grid

end FixedXC
