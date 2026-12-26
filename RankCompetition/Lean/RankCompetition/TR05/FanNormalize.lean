module

public import RankCompetition.TR05.FanGauge

/-!
Change the homogeneous coefficient vectors to affine coordinates.
Subtracting a multiple of the base from the displacement is absorbed
by the angular motion of the velocity, with no loss of rank.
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

def normalize (g : Coeff L I) (o j : L) (i : I) : ℝ :=
  if i = H.a then (g j H.a - g o H.a / g o H.b * g j H.b) / g o H.b else
    g j i / g o i

def turn (g : Coeff L I) (o : L) (z : X I K) (i : I) : K → ℝ :=
  if i = H.a then
    (g o H.b)⁻¹ • (z H.a - (g o H.a / g o H.b) • z H.b)
  else (g o i)⁻¹ • z i

omit [Fintype I] in
theorem turn_inj (g : Coeff L I) (o : L) (z : X I K)
    (hg : ∀ i, g o i ≠ 0) (ht : turn H g o z = 0) : z = 0 := by
  have hz (i) (hi : i ≠ H.a) : z i = 0 := by
    have h : (g o i)⁻¹ • z i = 0 := by simpa [turn,hi] using congrFun ht i
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (hg _))
  funext i
  by_cases hi : i = H.a
  · subst i
    have h : (g o H.b)⁻¹ • z H.a = 0 := by
      simpa [turn,hz H.b H.ne.symm] using congrFun ht H.a
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero (hg _))
  exact hz _ hi

theorem normalize_row (x z : X I K) (g : Coeff L I) (o j : L) (u : I → ℝ) :
    row C H x z (normalize H g o j) u = row C H x (turn H g o z) (g j) u := by
  unfold row
  rw [sum_add_distrib,sum_add_distrib]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ H.a),← add_sum_erase _ _ (mem_univ H.a),
    ← add_sum_erase _ _ (show H.b ∈ univ.erase H.a by simp [H.ne.symm]),
    ← add_sum_erase _ _ (show H.b ∈ univ.erase H.a by simp [H.ne.symm]),
    ← add_assoc,← add_assoc]
  congr 1
  · simp only [move_apply,ite_true,H.ne.symm,ite_false,normalize,turn,map_smul,map_sub]
    change _ = _ + _ • (_ + polar C (x H.b) (x H.a) ((g o H.b)⁻¹ • z H.b))
    rw [map_smul]
    ext q
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,polar,
      LinearMap.coe_mk,AddHom.coe_mk]
    ring
  apply sum_congr rfl
  intro i hi
  obtain ⟨hb,ha,_⟩ := show i ≠ H.b ∧ i ≠ H.a ∧ i ∈ univ from by
    simpa only [mem_erase] using hi
  simp only [move_apply,normalize,hb,ha,ite_false,turn,map_smul,smul_smul,div_eq_mul_inv]

variable {C H e} {x : X I K} {g : Coeff L I}

theorem Test.normal (h : Test C H e univ x g) {o : L} (ha : x H.a e ≠ 0)
    (hg : ∀ i, g o i ≠ 0) (z : X I K) (u : Coeff L I) (hu : u o H.b = 0)
    (hr : ∀ j, row C H x z (normalize H g o j) (u j) = 0) : z = 0 ∧ u = 0 := by
  obtain ⟨hz,hw⟩ := h.free ha (hg H.b) (turn H g o z) u hu
    (fun j => (normalize_row C H x z g _ _ _).symm.trans (hr j))
  exact ⟨turn_inj H g o z hg hz,hw⟩

end RankCompetition.TR05.Fan
