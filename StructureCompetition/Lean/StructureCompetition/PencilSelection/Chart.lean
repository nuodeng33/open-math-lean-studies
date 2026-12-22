module

public import StructureCompetition.PencilSelection.Repair

/-!
# Quadratic coordinates of a pencil

TWO-MARK-PROJECTION.md §1 and PENCIL-SELECTION.md §1. The first
three rows of a square use p and 2b, the last three use 2z and 2w.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure Chart where
  r : ℝ
  beta : Pair
  linear : Entry
  base : Entry

def Prefix.drops (P : Prefix) : Pair := (P.u,P.v)

def Chart.top (C : Chart) (P : Prefix) : Entry :=
  ⟨1,C.beta,C.r • C.beta - (C.r^2/2) • P.drops,
    crossTerm C.beta - P.h/2*C.r^2⟩

def combineRows (x y z : Entry) (t : ℝ) : Entry :=
  ⟨x.p+t*y.p+t^2*z.p,x.b+t • y.b+t^2 • z.b,
    x.z+t • y.z+t^2 • z.z,x.w+t*y.w+t^2*z.w⟩

def Chart.fiber (D : Chart) (P : Prefix) (t : ℝ) : Entry :=
  combineRows D.base D.linear (D.top P) t

def Chart.rev (D : Chart) (P : Prefix) (t : ℝ) : Entry :=
  combineRows (D.top P) D.linear D.base t

def Realizes (P : Prefix) (F G : ℝ[X]) (D : Chart) : Prop :=
  ∀ t : ℝ, squareAt P F G t (D.fiber P t)

def Rows.entry (M : Rows) : Entry :=
  ⟨M.p,(M.i/2,M.j/2),(M.x/2,M.y/2),M.z/2⟩

def Rows.combine (m n : Rows) (a b : ℝ) : Rows :=
  ⟨a*m.p+b*n.p,a*m.i+b*n.i,a*m.j+b*n.j,
    a*m.x+b*n.x,a*m.y+b*n.y,a*m.z+b*n.z⟩

theorem Rows.entry_rows (M : Rows) : M.entry.rows = M := by
  simp only [Rows.entry,Entry.rows]
  congr 1 <;> ring

theorem read_combine (P : Prefix) (m n : Rows) (a b : ℝ) :
    P.rows (m.combine n a b) = C a*P.rows m + C b*P.rows n := by
  simp only [Rows.combine,Prefix.rows,Prefix.low,map_add,map_mul]
  ring

theorem read_fiber (P : Prefix) (D : Chart) (t : ℝ) :
    P.rows (D.fiber P t).rows = P.rows D.base.rows + C t * P.rows D.linear.rows +
      C t^2 * P.rows (D.top P).rows := by
  simp only [Chart.fiber,combineRows,Entry.rows,Prefix.rows,Prefix.low,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    map_add,map_mul,map_pow]
  ring

def modelChart (P : Prefix) (Y Z : Quad) (M N : Rows) : Chart :=
  ⟨Z.b,(Z.c,Z.d),((polar P.u P.v P.h Y Z).combine N 2 (-4)).entry,
    ((polar P.u P.v P.h Y Y).combine M 1 (-4)).entry⟩

theorem model_top (P : Prefix) (Y Z : Quad) (M N : Rows) (hz : Z.a = 1) :
    ((modelChart P Y Z M N).top P).rows = polar P.u P.v P.h Z Z := by
  simp only [modelChart,Chart.top,Entry.rows,polar,Prefix.drops,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,crossTerm,hz]
  congr 1 <;> ring

theorem model_fiber (P : Prefix) (Y Z : Quad) (M N : Rows) (hz : Z.a = 1) (t : ℝ) :
    P.rows ((modelChart P Y Z M N).fiber P t).rows =
      (P.rows (polar P.u P.v P.h Y Y) - 4*P.rows M) +
      C t * (2*P.rows (polar P.u P.v P.h Y Z) - 4*P.rows N) +
      C t^2 * P.rows (polar P.u P.v P.h Z Z) := by
  rw [read_fiber,model_top P Y Z M N hz]
  simp only [modelChart,Rows.entry_rows,read_combine,map_one,map_neg,map_ofNat]
  ring

end
end StructureCompetition.PencilSelection
