module

public import StructureCompetition.PencilSelection.Unique

/-!
# Removing the six extra columns of the fifth square

ONE-DIRECTION-SHARED.md §4. The deleting map fixes the fourth
square pointwise, kills precisely the specified columns on the
fifth square, and preserves limits already in the fourth square.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

structure Removes (D : Data) (a : ℝ[X]) (π : PolyEnd) : Prop where
  keeps : ∀ f ∈ D.v*D.v, π f = f
  sq : π (a*a) = 0
  top : π (a*D.t) = 0
  octic : π (a*D.h) = 0
  quartic : π (a*D.q) = 0
  square : π (a*X^2) = 0
  linear : π (a*X) = 0

def deleteWide (D : Data) (a : ℝ[X]) (u v w x y z : PolyRow) : PolyEnd :=
  LinearMap.id - u.smulRight (a*a) - v.smulRight (a*D.t) - w.smulRight (a*D.h) -
    x.smulRight (a*D.q) - y.smulRight (a*X^2) - z.smulRight (a*X)

variable {B : ℕ → Data} {D : Data} {p q : ℕ → ℝ[X]} {a : ℝ[X]}

theorem removes_rows {u v w x y z : PolyRow}
    (hu : (D.wide a).reads u [1,0,0,0,0,0])
    (hv : (D.wide a).reads v [0,1,0,0,0,0])
    (hw : (D.wide a).reads w [0,0,1,0,0,0])
    (hx : (D.wide a).reads x [0,0,0,1,0,0])
    (hy : (D.wide a).reads y [0,0,0,0,1,0])
    (hz : (D.wide a).reads z [0,0,0,0,0,1]) :
    Removes D a (deleteWide D a u v w x y z) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro f hf
    simp [deleteWide,hu.1 f hf,hv.1 f hf,hw.1 f hf,hx.1 f hf,hy.1 f hf,hz.1 f hf]
  all_goals
    simp only [Table.reads,Data.wide,List.map_cons,List.map_nil,List.cons.injEq,and_true]
      at hu hv hw hx hy hz
    simp [deleteWide,hu,hv,hw,hx,hy,hz]

theorem Chosen.delete (h : Chosen B p) (hg : CoeffLimit q G) :
    ∃ π : ℕ → PolyEnd, (∀ᶠ n in atTop, Removes (B n) (p n) (π n)) ∧
      CoeffLimit (fun n => π n (q n)) G := by
  have hf := h.wideFit
  obtain ⟨u,lu,hu,eu,tu⟩ := hf.fit [1,0,0,0,0,0] rfl
  obtain ⟨v,lv,hv,ev,tv⟩ := hf.fit [0,1,0,0,0,0] rfl
  obtain ⟨w,lw,hw,ew,tw⟩ := hf.fit [0,0,1,0,0,0] rfl
  obtain ⟨x,lx,hx,ex,tx⟩ := hf.fit [0,0,0,1,0,0] rfl
  obtain ⟨y,ly,hy,ey,ty⟩ := hf.fit [0,0,0,0,1,0] rfl
  obtain ⟨z,lz,hz,ez,tz⟩ := hf.fit [0,0,0,0,0,1] rfl
  refine ⟨fun n => deleteWide (B n) (p n) (u n) (v n) (w n) (x n) (y n) (z n),?_,?_⟩
  · filter_upwards [hu,hv,hw,hx,hy,hz] with n u₀ v₀ w₀ x₀ y₀ z₀
    exact removes_rows u₀ v₀ w₀ x₀ y₀ z₀
  have hG : G ∈ (origin.wide A).base := by
    change G ∈ origin.v*origin.v
    rw [origin_v]
    exact G_square
  have hc₁ := hg.sub ((h.limit.mul h.limit).smul (tu hg))
  have hc₂ := hc₁.sub ((h.limit.mul h.near.fourth).smul (tv hg))
  have hc₃ := hc₂.sub ((h.limit.mul h.near.octic).smul (tw hg))
  have hc₄ := hc₃.sub ((h.limit.mul h.near.quartic).smul (tx hg))
  have hc₅ := hc₄.sub ((h.limit.mul (limit_const (X^2))).smul (ty hg))
  have hc₆ := hc₅.sub ((h.limit.mul (limit_const X)).smul (tz hg))
  simp only [eu.1 _ hG,ev.1 _ hG,ew.1 _ hG,ex.1 _ hG,ey.1 _ hG,ez.1 _ hG,zero_smul,sub_zero] at hc₆
  exact hc₆

end
end StructureCompetition.PencilSelection
