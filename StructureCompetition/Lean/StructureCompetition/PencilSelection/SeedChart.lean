module

public import StructureCompetition.PencilSelection.LowerReading

/-!
# Explicit chart coordinates before undoing the dilation

PENCIL-SELECTION.md §1. Use the genuine product A as origin. In the
linear entry of the chart use the entire residual of G. The top
coefficient of its cross operand is one.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def seedOperand (x : SeedVector) (j : ℕ) : Quad :=
  ⟨slot j x,slot (j+1) x,slot (j+2) x-slot (j+1) x*(seedPrefix x).d,
    slot (j+3) x-slot (j+1) x*(seedPrefix x).e⟩

def addQuad (u v : Quad) : Quad := ⟨u.a+v.a,u.b+v.b,u.c+v.c,u.d+v.d⟩

def productRows (P : Prefix) (u v : Quad) := polar P.u P.v P.h u v

def seedChart (x : SeedVector) :=
  let P := seedPrefix x
  let u := seedOperand x 7
  let v := seedOperand x 11
  let a := seedShort x 16
  modelChart P (addQuad u v) (a.cross P) (productRows P u v)
    (pencilRows P a (seedShort x 23) (slot 15 x))

theorem seedOperand_eq (x : SeedVector) (j : ℕ) :
    (seedPrefix x).operand (seedOperand x j) = seedU j x := by
  simp only [seedOperand,seedU,Prefix.operand,Prefix.L,quartic,map_sub,map_mul]
  ring

theorem addQuad_eq (P : Prefix) (u v : Quad) :
    P.operand (addQuad u v) = P.operand u+P.operand v := by
  simp only [Prefix.operand,addQuad,map_add]
  ring

theorem upper_reading (P : Prefix) (u v : Quad) :
    (P.T+P.operand u)*(P.T+P.operand v) -
      (P.T^2+P.T*P.operand (addQuad u v)+P.rows (productRows P u v)) ∈ P.V := by
  rw [addQuad_eq,productRows]
  convert polar_mem P u v using 1
  ring

theorem seed_realizes {x : SeedVector} (hx : x ∈ jetBox seedCenter) :
    Realizes (seedPrefix x) (seedA x) (seedG x) (seedChart x) := by
  unfold seedChart
  dsimp only
  apply model_realizes _ rfl
  · have he := upper_reading (seedPrefix x) (seedOperand x 7) (seedOperand x 11)
    rw [seedOperand_eq,seedOperand_eq] at he
    exact he
  exact lower_reading (seed_residue hx).ne (seedShort x 16) (seedShort x 23) (slot 15 x)

theorem seedA_monic (x : SeedVector) : (seedA x).Monic ∧ (seedA x).natDegree = 24 := by
  obtain ⟨hm,hd⟩ := (twelve_input _ (seedU_mem 7 x)).2
  obtain ⟨hn,he⟩ := (twelve_input _ (seedU_mem 11 x)).2
  exact ⟨hm.mul hn,by rw [seedA,hm.natDegree_mul hn,hd,he]⟩

theorem seedA_mark (x : SeedVector) : mark (seedPrefix x) (seedA x) (seedG x) 0 :=
  mark_of_offsets _ (seedU_mem 7 x) (seedU_mem 11 x) (by simp [seedA])

end
end StructureCompetition.PencilSelection
