import PrefixTwentyPolynomial
import StructureCompetition.PrefixFamilies.FiniteUpper
noncomputable section
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
namespace MF25.Prefix22
def twist (a : ℝ) (θ : Parameters) : Parameters := ⟨a*θ.u,a^2*θ.v,a^3*θ.w⟩
def mov (a : ℝ) (p : Polynomial ℝ) := p.comp (C a⁻¹*X)
theorem mov_deg {a : ℝ} (ha : a≠0) (p : Polynomial ℝ) : (mov a p).natDegree=p.natDegree := by
  simp [mov,natDegree_comp,natDegree_C_mul (inv_ne_zero ha)]
theorem mov_mem {a : ℝ} (ha : a≠0) {θ : Parameters} {p : Polynomial ℝ} (h : p∈space θ) :
    mov a p ∈ space (twist a θ) := by
  obtain ⟨q,m⟩ := (mem_space _).mp h
  apply (mem_space _).mpr
  refine ⟨(mov_deg ha _).trans_le q,?_⟩
  change p.coeff 3-θ.u*p.coeff 4-θ.v*p.coeff 5-θ.w*p.coeff 6=0 at m
  simp only [missing,LinearMap.coe_mk,AddHom.coe_mk,twist,mov,comp_C_mul_X_coeff]
  field_simp
  linear_combination m

theorem move_program {a : ℝ} (ha : a≠0) {θ : Parameters} {n : ℕ} {S : Reg}
    (pr : Program (space θ) n S) :
    ∃ T, Program (space (twist a θ)) n T ∧ ∀ p∈S, mov a p ∈ T := by
  induction pr with
  | start => exact ⟨_,Program.start,fun _ h => mov_mem ha h⟩
  | @gate n S f g h hf hg ih =>
    obtain ⟨T,pr,inc⟩:=ih
    refine ⟨_,pr.gate (inc f hf) (inc g hg),?_⟩
    intro p hp
    obtain ⟨q,hq,r,hr,rfl⟩:=Submodule.mem_sup.mp hp
    obtain ⟨c,rfl⟩:=Submodule.mem_span_singleton.mp hr
    change (q+c • (f*g)).comp _ ∈ _
    rw [smul_eq_C_mul,add_comp,mul_comp,C_comp,mul_comp]
    exact (augment T (mov a f*mov a g)).add_mem (old_mem (inc q hq))
      (mul_C_mem _ (new_mem _ _))

def vecScale (a : ℝ) {r : ℕ} (x : VectorAt r) : VectorAt r := fun i => x i*a^i.val
theorem vec_other (a : ℝ) (ha : a≠0) (r : ℕ) (x : VectorAt r) :
    vecScale a⁻¹ (vecScale a x)=x := by
  funext i; simp [vecScale,ha]
theorem vcont (a : ℝ) (r : ℕ) : Continuous (vecScale a (r:=r)) := by unfold vecScale;fun_prop

theorem scale_dense {Θ : Set Parameters} {a : ℝ} (ha : a≠0) {r j : ℕ}
    (hd : hasDense Θ j r) : hasDense (twist a '' Θ) j r := by
  intro x hx
  have h₀ : vecScale a x ∈ domain r := mul_ne_zero hx (pow_ne_zero _ ha)
  have h := mem_closure_image (vcont a⁻¹ r).continuousAt (hd h₀)
  rw [vec_other a ha] at h
  apply closure_mono _ h
  rintro _ ⟨_,⟨p,d,hp,⟨θ,hθ,S,pr,mem⟩,rfl⟩,rfl⟩
  obtain ⟨T,pt,inc⟩:=move_program ha pr
  have nz : mov a p≠0 := by
    intro eq
    have co := congrArg (fun f : Polynomial ℝ => f.coeff p.natDegree) eq
    simp only [mov,comp_C_mul_X_coeff,coeff_natDegree,coeff_zero] at co
    exact (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ (inv_ne_zero ha))) co
  exact ⟨_,(mov_deg ha _).trans d,nz,⟨_,⟨θ,hθ,rfl⟩,T,pt,inc p mem⟩,
    funext (fun i => comp_C_mul_X_coeff)⟩
#print axioms scale_dense
end MF25.Prefix22
