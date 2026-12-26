module

public import RankCompetition.TR05.FanKernel

/-!
The normalization in the homogeneous matrix can be replaced by a
normalization of the coefficient of the velocity ray. This agrees
with the distinguished pivot used in the affine tensor chart.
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

variable [Fintype I] (C : Chart K Q) (H : Labels I) (e : K)

def zeroAt (x z : X I K) (t : ℝ) : X I K :=
  fun i => if i = H.a then z i - t • x i else z i

def addAt (g u : I → ℝ) (t : ℝ) (i : I) :=
  if i = H.b then u i + t * g i else u i

theorem row_update (x z : X I K) (g u : I → ℝ) (t : ℝ) :
    row C H x (zeroAt H x z t) g (addAt H g u t) = row C H x z g u := by
  apply sum_congr rfl
  intro i _
  by_cases hb : i = H.b
  · subst i
    rw [move_apply,move_apply]
    simp only [addAt,ite_true,H.ne.symm,ite_false,zeroAt,ray,map_sub,map_smul,
      add_smul,smul_add,smul_sub,smul_smul,mul_comm t]
    abel
  by_cases ha : i = H.a
  · subst i
    simp [addAt,move_apply,H.ne,H.ne.symm,zeroAt]
  simp [addAt,move_apply,hb,ha,zeroAt]

variable {C H e} {x : X I K} {g : Coeff L I}

theorem Test.free (h : Test C H e univ x g) {o : L} (ha : x H.a e ≠ 0)
    (hb : g o H.b ≠ 0) (z : X I K) (u : Coeff L I) (hu : u o H.b = 0)
    (hr : ∀ j, row C H x z (g j) (u j) = 0) : z = 0 ∧ u = 0 := by
  let t := z H.a e / x H.a e
  have he : zeroAt H x z t H.a e = 0 := by simp [zeroAt,t,div_mul_cancel₀ _ ha]
  obtain ⟨hz,hw⟩ := test_iff.mp h (zeroAt H x z t) (fun j => addAt H (g j) (u j) t) he
    (by simp) (fun j => (row_update C H x z (g j) (u j) t).trans (hr j))
  have hh : t * g o H.b = 0 := by
    simpa [addAt,hu] using congrFun (congrFun hw o) H.b
  have ht := (mul_eq_zero.mp hh).resolve_right hb
  constructor
  · funext i
    simpa [zeroAt,ht] using congrFun hz i
  funext j i
  simpa [addAt,ht] using congrFun (congrFun hw j) i

end RankCompetition.TR05.Fan
