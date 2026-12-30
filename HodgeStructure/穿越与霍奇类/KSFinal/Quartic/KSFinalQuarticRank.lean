import KSFinalQuarticRecovery

namespace KSFinal
noncomputable section
namespace Quartic

open KSFull KSFinal.Actual
variable {d : ℚ}


def cast8 (x : Vec8) : Fin 8 → ℝ := fun i => (x i:ℝ)

theorem real_vector (d : ℚ) (x : Vec8) :
    (fibre ℝ).vec (includeV ℝ d (cast8 x)) = base ℝ (vecQ d x) := by
  rw [expandV]
  change _ = base ℝ (∑ i, x i • eV d i)
  simp only [map_sum,change_smul]
  rfl

theorem transverse (x y : Fin 8 → ℝ) (v : Vec8)
    (hx : vDot ℝ d x (cast8 v)=0) (hy : vDot ℝ d y (cast8 v)=0) :
    intertwines ℝ d x y (vecQ d v) := by
  rw [← isometryV] at hx hy
  have ha := (fibre ℝ).swap hx
  have hb := (fibre ℝ).swap hy
  rw [intertwines,periodV,KSClifford.System.rotation,← real_vector,
    ← mul_assoc ((fibre ℝ).vec (includeV ℝ d (cast8 v))),ha,neg_mul,
    mul_assoc ((fibre ℝ).vec (includeV ℝ d x)) ((fibre ℝ).vec (includeV ℝ d (cast8 v))),
    hb,mul_neg,neg_neg,mul_assoc]

variable (S : Submodule ℚ ℝ)

def dotS (d : ℚ) (x : Fin 8 → S) : Vec8 →ₗ[ℚ] S where
  toFun v := (-d * v 0) • x 0 + v 1 • x 1 + v 2 • x 2 - v 3 • x 3 -
    v 4 • x 4 - v 5 • x 5 - v 6 • x 6 - v 7 • x 7
  map_add' v w := by
    simp only [Pi.add_apply,mul_add,add_smul]
    abel
  map_smul' a v := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    module

theorem dotS_val (d : ℚ) (x : Fin 8 → ℝ) (hx : ∀ i, x i∈S) (v : Vec8) :
    (dotS S d (fun i => ⟨x i,hx i⟩) v).val = vDot ℝ d x (cast8 v) := by
  simp only [dotS,LinearMap.coe_mk,AddHom.coe_mk,Submodule.coe_sub,Submodule.coe_add,
    Submodule.coe_smul_of_tower,Rat.smul_def,cast8,vDot]
  push_cast
  ring

theorem dependent [FiniteDimensional ℚ S] (hs : Module.finrank ℚ S < 4)
    (x y : Fin 8 → ℝ) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S) (d : ℚ) :
    ∃ v : Vec8, v≠0 ∧ vDot ℝ d x (cast8 v) = 0 ∧ vDot ℝ d y (cast8 v) = 0 := by
  let T := (dotS S d (fun i => ⟨x i,hx i⟩)).prod (dotS S d (fun i => ⟨y i,hy i⟩))
  have hn : ¬Function.Injective T := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Fintype.card_fin,Module.finrank_prod] at hh
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hn
  obtain ⟨v,hv⟩ := not_forall.mp hn
  obtain ⟨h0,hne⟩ := not_imp.mp hv
  refine ⟨v,hne,?_,?_⟩
  · rw [← dotS_val S d x hx]
    exact congrArg (fun w : S × S => w.1.val) h0
  · rw [← dotS_val S d y hy]
    exact congrArg (fun w : S × S => w.2.val) h0

theorem rank_obstruction [FiniteDimensional ℚ S] (hd : d ≠ 0)
    (x y : Fin 8 → ℝ) (hx : ∀ i, x i ∈ S) (hy : ∀ i, y i ∈ S)
    (h : complete d x y) : 4 ≤ Module.finrank ℚ S := by
  by_contra! hle
  obtain ⟨v,hv,hx',hy'⟩ := dependent S hle x y hx hy d
  have hu := (h _).mp (transverse x y v hx' hy')
  apply hv
  funext i
  have he := weightedInverse hd v i
  change KSFull.pairing (eV d i) (vecQ d v) / nuV d i = v i at he
  rw [orthogonal_universal ℝ hd _ hu,zero_div] at he
  exact he.symm

end Quartic
end
end KSFinal
