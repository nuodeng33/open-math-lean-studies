import KSFinalGapMass

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

def move (i : Axis) : Module.End ℚ Actual.O := LinearMap.mulRight ℚ ((system hd).τ i)

theorem move_val (i : Axis) (M : Actual.O) (x : QMat) :
    move hd i M x=M ((system hd).τ i x) := rfl

theorem move_twice (i : Axis) (M : Actual.O) : move hd i (move hd i M)=M := by
  apply LinearMap.ext
  intro x
  rw [move_val,move_val,Family.τ_involution]

theorem move_comm (i k : Axis) (M : Actual.O) : move hd i (move hd k M)=move hd k (move hd i M) := by
  apply LinearMap.ext
  intro x
  rw [move_val,move_val,move_val,move_val,Family.τ_commute]

theorem drops (s t : Finset Axis) (M : Actual.O) (hm : labels (move hd) s M)
    (x : QMat) (hx : (system hd).signs t x) (hst : s≠t) : M x=0 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext hst)
  have hh := DFunLike.congr_fun (hm i) x
  rw [move_val,hx] at hh
  have he : M x= -M x := by
    by_cases h : i∈s
    · have h' : i∉t := fun e => hi ⟨fun _ => e,fun _ => h⟩
      rw [ite_eq_left h,ite_eq_right h',LinearMap.neg_apply] at hh
      exact hh
    have h' : i∈t := Classical.byContradiction fun e => hi ⟨fun u => (h u).elim,fun u => (e u).elim⟩
    rw [ite_eq_left h',ite_eq_right h,map_neg] at hh
    exact hh.symm
  have h2 : (2:ℚ) • M x=0 := by
    rw [two_smul]
    exact (congrArg (·+M x) he).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem move_values (s : Finset Axis) :
    ∃ c : ℚ, c*c*c=256*c ∧ ∀ M, labels (move hd) s M →
      LinearMap.mulRight ℚ (residue hd B) M=c • M := by
  obtain ⟨c,hc,he⟩ := values hd B s
  refine ⟨c,hc,?_⟩
  intro M hm
  let F := system hd
  have ht : ∀ x, x∈LinearMap.ker (M*residue hd B-c • M) := by
    apply signs_span F.τ F.τ_involution F.τ_commute
    intro t x hx
    rw [LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,LinearMap.smul_apply]
    change M (residue hd B x)=_
    by_cases h : s=t
    · subst t; rw [he x hx,map_smul]
    rw [residue_val hd B t x hx,map_smul,drops hd s t M hm x hx h,smul_zero,smul_zero]
  exact LinearMap.ext fun x => sub_eq_zero.mp
    (show (M*residue hd B) x-(c • M) x=0 from LinearMap.mem_ker.mp (ht x))

theorem residue_bound (G : Energy ℚ Actual.O)
    (hg : ∀ i X Y, G.B (move hd i X) (move hd i Y)=G.B X Y) (M : Actual.O) :
    G.B M (M*residue hd B) ≤16*G.sq M :=
  spectral G (move hd) (move_twice hd) (move_comm hd) hg _
    (move_values hd B) M

end Gap
end
end KSFinal
