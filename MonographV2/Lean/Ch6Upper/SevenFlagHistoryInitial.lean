module
public import Ch6Upper.SevenFlagHistoryHelper
public import Ch6Upper.SevenFlagPhysical45

@[expose] public section
namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

def V1Flag : Space ℝ := adjoin (inputs ℝ) (X^2)
def QFlag (t : ℝ) : ℝ[X] := X^4+C t*X^3
def V2Flag (t : ℝ) : Space ℝ := adjoin V1Flag (QFlag t)
def RFlag (t a b c : ℝ) : ℝ[X] :=
  X^8+C (2*t)*X^7+C a*X^6+C b*X^5+C c*X^3
def V3Flag (t a b c : ℝ) : Space ℝ := adjoin (V2Flag t) (RFlag t a b c)

theorem actual_clean_degree_one {V : Space ℝ} {p : ℝ[X]}
    (h : Clean V p) (hd : p.natDegree=1) : p=X := by
  rw [h.normal.eq_X_add_C hd,h.zero,map_zero,add_zero]

theorem V1Flag_lower (p : ℝ[X]) (hp : p∈V1Flag) :
    ∃ u v w : ℝ, p=C u*X^2+C v*X+C w := by
  unfold V1Flag at hp
  obtain ⟨q,hq,u,rfl⟩ := split_mem hp
  obtain ⟨v,w,he⟩ := exists_eq_X_add_C_of_natDegree_le_one (inputs_degree_le_one q hq)
  refine ⟨u,v,w,?_⟩
  rw [smul_eq_C_mul,he]
  ring

theorem V1Flag_degree (p : ℝ[X]) (hp : p∈V1Flag) : p.natDegree≤2 := by
  obtain ⟨u,v,w,rfl⟩ := V1Flag_lower p hp
  compute_degree!

theorem V1Flag_clean_two {p : ℝ[X]} (hp : Clean V1Flag p) (hd : p.natDegree=2) :
    ∃ u : ℝ, p=X^2+C u*X := by
  obtain ⟨u,v,w,he⟩ := V1Flag_lower p hp.mem
  have hu : p.coeff 2=1 := by rw [←hd,hp.normal.coeff_natDegree]
  rw [he] at hu
  simp [coeff_C_mul,coeff_X_pow] at hu
  have hw := hp.zero
  rw [he] at hw
  simp [coeff_X_pow,coeff_X] at hw
  exact ⟨v,by rw [he,hu,hw,map_zero,map_one,one_mul,add_zero]⟩

theorem flagQ_monic (t : ℝ) : (QFlag t).Monic := by
  unfold QFlag
  apply monic_X_pow_add
  compute_degree!

theorem flagQ_degree (t : ℝ) : (QFlag t).natDegree=4 := by
  unfold QFlag
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · have h := natDegree_C_mul_le t (X^3:ℝ[X])
    simp at h ⊢
    omega

theorem V2Flag_clean_four (t : ℝ) {p : ℝ[X]} (hp : Clean (V2Flag t) p) (hd : p.natDegree=4) :
    ∃ u v : ℝ, p=QFlag t+C u*X^2+C v*X := by
  obtain ⟨q,hq,he⟩ := monic_head_of_extension
    (V:=V1Flag) (q:=QFlag t)
    (fun q hq=> (V1Flag_degree q hq).trans_lt (by rw [flagQ_degree]; decide))
    hp.mem (flagQ_monic t) hp.normal (hd.trans (flagQ_degree t).symm)
  obtain ⟨u,v,w,h⟩ := V1Flag_lower q hq
  have hw := hp.zero
  rw [he,h] at hw
  simp [QFlag,coeff_X_pow,coeff_X] at hw
  exact ⟨u,v,by rw [he,h,hw,map_zero,add_zero]; ring⟩

/-- Actual second monic gate, with no new constraints on its two clean factors. -/
theorem flagQ_actual_reduction (u v : ℝ) :
    (X^2+C u*X)*(X^2+C v*X) = QFlag (u+v)+C (u*v)*X^2 := by
  unfold QFlag
  simp only [map_add,map_mul]
  ring

/-- Actual third monic gate, eliminating exactly the old Q,X² coefficients. -/
theorem flagR_actual_reduction (t u v s z : ℝ) :
    (QFlag t+C u*X^2+C v*X)*(QFlag t+C s*X^2+C z*X) =
    RFlag t (t^2+u+s) (t*(u+s)+v+z) (u*z+s*v-t*(u*s+t*(v+z)))+
      C (u*s+t*(v+z))*QFlag t+C (v*z)*X^2 := by
  unfold QFlag RFlag
  simp only [map_add,map_sub,map_mul,map_pow,Polynomial.C_ofNat]
  ring

#print axioms actual_clean_degree_one
#print axioms V1Flag_clean_two
#print axioms V2Flag_clean_four
#print axioms flagR_actual_reduction
end
end MF25.SevenFlag
