module

public import RankCompetition.TR05.FanBasis

/-!
Evaluate the affine chart at the midpoint of two coordinate sites.
Its expansion is the uniform sum over all choices of endpoints in
each mode, with multiplicity when the endpoints agree.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} (p : Full n)

def pick (a b : Cell n S) (f : S → Bool) : Cell n S :=
  fun i => if f i then b i else a i

def mid (a b : Cell n S) : Coord p S → ℝ :=
  fun i => (lift (chart p S) a i + lift (chart p S) b i) / 2

def bit (a q : Cell n S) (i : S) : ℝ :=
  if q i = p i ∨ a i = q i then 1 else 0

theorem at_point (a q : Cell n S) :
    point (chart p S) a q = ∏ i, bit p a q i := by
  rw [point,val_eq]
  refine prod_congr rfl ?_
  intro i _
  by_cases h : q i = p i <;> simp [bit,lift,chart,h]

theorem bit_pick (a b q : Cell n S) (f : S → Bool) (i : S) :
    bit p (pick a b f) q i = if f i then bit p b q i else bit p a q i := by
  cases he : f i <;> simp [bit,pick,he]

theorem average (a b : Cell n S) :
    ∑ f : S → Bool, point (chart p S) (pick a b f) =
      (2:ℝ)^S.card • (chart p S).val (mid p a b) := by
  funext q
  simp only [Finset.sum_apply,at_point,bit_pick,Pi.smul_apply,smul_eq_mul]
  rw [← Fintype.prod_sum (κ:=fun _ : S => Bool)
    (fun i j => if j then bit p b q i else bit p a q i),val_eq,
    ← Fintype.card_coe S,← card_univ,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro i _
  rw [Fintype.sum_bool]
  by_cases h : q i = p i
  · simp [h,bit];norm_num
  simp [h,bit,mid,lift,chart]
  ring

end Vertices

end RankCompetition.TR05.Fan
