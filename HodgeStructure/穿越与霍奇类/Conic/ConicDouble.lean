import ConicSurvive
namespace Conic
open MvPolynomial
noncomputable section
variable {I K : Type*} [Field K]

def pair (a b : K) : More I → K
  | none => a
  | some none => b
  | some (some _) => 0

theorem pair_plane (a b : K) {Q : MvPolynomial I K}
    (h : eval (fun _ => 0) Q = 0) :
    eval (pair a b) (plane Q) = a*b := by
  rw [plane,map_add,map_mul,eval_X,eval_X,eval_rename]
  change a*b+eval (fun _ => 0) Q = _
  rw [h,add_zero]

theorem bent_plane {Q : MvPolynomial I K}
    (h : eval (fun _ => 0) Q = 0) : bent (plane Q) := by
  have t : (fun _ : More I => (0 : K)) = pair 0 0 := by
    funext i
    cases i with
    | none => rfl
    | some j => cases j <;> rfl
  refine ⟨by rw [t,pair_plane _ _ h,mul_zero],pair 1 0,pair 0 1,?_⟩
  have e : (fun i : More I => pair (1:K) 0 i + pair 0 1 i) = pair 1 1 := by
    funext i
    cases i with
    | none => simp [pair]
    | some j => cases j <;> simp [pair]
  rw [e, pair_plane _ _ h, pair_plane _ _ h, pair_plane _ _ h]
  simp

end
end Conic
