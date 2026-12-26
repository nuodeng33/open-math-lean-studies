module

public import RankCompetition.NR01.TransferRays
public import RankCompetition.NR01.TransferRotated
public import RankCompetition.NR01.TransferInteraction

/-! The polar form of the deficit on the active rays. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice Quadratic

variable {n r : ℕ} [NeZero n] {p : Pair n r} {S : Finset (Finset (Fin r))}

namespace SimplexBlocks

variable (hs : SimplexBlocks p S) (x : LiftVertices p)

def ax (i) := coordA p x (hs.endpoint x i)
def bx (i) := coordB p x (hs.endpoint x i)
def pointSymbol (i) := (hs.ax x i,hs.bx x i)

lemma point_origin (i) (hi : i ∉ act p x) : hs.pointSymbol x i = (0,0) := by
  rw [pointSymbol,ax,bx,endpoint,dite_eq_right hi,coordA,coordB,sub_self,map_zero,map_zero]

lemma point_circle (hu : UnitStar p x) (i) :
    2 * hs.ax x i - hs.ax x i ^ 2 - hs.bx x i ^ 2 = 0 :=
  (coord_deficit hu.center _).trans (hs.endpoint_unit x hu i)

lemma sum_ax (y : LiftVertices p) :
    ∑ i, hs.ax x i * hs.rayWeight x y i = coordA p x y := by
  rw [coordA,hs.expansion x y,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm];rfl

lemma sum_bx (y : LiftVertices p) :
    ∑ i, hs.bx x i * hs.rayWeight x y i = coordB p x y := by
  rw [coordB,hs.expansion x y,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm];rfl

def cost := interaction (hs.ax x) (hs.bx x) (hs.rate x)

lemma cost_symm (i j) : hs.cost x i j = hs.cost x j i := interaction_symm _ _ _ _ _

lemma cost_zero {i} (hi : i ∉ act p x) (j) : hs.cost x i j = 0 := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj (hs.point_origin x i hi)
  rw [cost,interaction,ha,hb,hs.rate_zero x j hi]
  ring

lemma cost_diag (hu : UnitStar p x) (i) : hs.cost x i i = 0 := by
  by_cases hi : i ∈ act p x
  · have ht : hs.origin x i ≠ i := fun h => hs.origin_ne x i (h.symm ▸ hi)
    have he : i ∉ act p (hs.endpoint x i) :=
      fun h => (hs.endpoint_pos x i).ne' (mem_active.mp h)
    have hz := hs.other_active (hs.endpoint x i) (hs.owner_mem i) (hs.mem_owner i)
      he (hs.origin_mem x i) ht
    have hk : x.val (hs.origin x i) ≠ 0 := fun h => hs.origin_ne x i (mem_active.mpr h)
    rw [cost,interaction,rate,mem_active.mp hz,sub_zero,div_self hk]
    linarith only [hs.point_circle x hu i]
  exact hs.cost_zero x hi i

lemma related (y : LiftVertices p) :
    relates (hs.ax x) (hs.rate x) (hs.rayWeight x y) (hs.rayWeight x y) := by
  intro i hi ha
  by_cases he : i ∈ act p x
  · exact hs.rate_one x y he hi
  exact (ha (Prod.mk.inj (hs.point_origin x i he)).1).elim

lemma cost_formula (hx : deficit p x = 0) (y : LiftVertices p) :
    form (hs.cost x) (hs.rayWeight x y) = deficit p y := by
  rw [form,cost,cross_sum _ _ _ _ _ (hs.related x y) (hs.related x y),hs.sum_ax,hs.sum_bx]
  linarith only [coord_deficit hx y]

end SimplexBlocks
end RankCompetition.NR01.Transfer
