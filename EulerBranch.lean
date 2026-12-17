module

public import EulerBranchJacobian

@[expose] public section

/-! Construct the actual analytic polynomial-coefficient solution through
a certified coalescent solution, preserving determinant and coefficients. -/
open Matrix Polynomial Filter Topology
open scoped BigOperators ContDiff

namespace IE28
noncomputable section

def eulerFirst {n : ℕ} (x : Fin (n+1) → ℝ) (ρ : ℝ) (a : EulerParam n → ℝ)
    (z : EulerParam n) (j : Fin n) : ℝ :=
  plusCoefficient (companionPolynomial (branchNodes x z.2) (Fin.cons (a z) z.1)*shiftedEuler) (j.val+1) -
    ((n+1).choose (j.val+1) : ℝ)*ρ^(j.val+1)

theorem eulerFirst_smooth {n : ℕ} (x : Fin (n+1) → ℝ) (ρ : ℝ) (a : EulerParam n → ℝ)
    (u : Fin n → ℝ) (ha : ContDiffAt ℝ ω a (u,0)) :
    ContDiffAt ℝ ω (eulerFirst x ρ a) (u,0) := by
  let Z : EulerParam n → ConfluentParams (n+1) := fun z => (z.2,Fin.cons (a z) z.1,0)
  have hZ : ContDiffAt ℝ ω Z (u,0) := by
    apply ContDiffAt.prodMk contDiff_snd.contDiffAt
    apply ContDiffAt.prodMk _ contDiffAt_const
    apply contDiffAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · exact ha
    · change ContDiffAt ℝ ω (fun z : EulerParam n => z.1 k) (u,0)
      exact ((contDiff_apply ℝ (fun _ => ℝ) k).comp contDiff_fst).contDiffAt
  have hP (i j : Fin (n+1)) : ContDiffAt ℝ ω
      (fun z : EulerParam n => companionPolynomial (branchNodes x z.2) (Fin.cons (a z) z.1) i j) (u,0) := by
    exact (IE28.local_companionPoly x (Z (u,0)) i j).comp _ hZ
  apply contDiffAt_pi.mpr
  intro j
  unfold eulerFirst
  apply ContDiffAt.sub _ contDiffAt_const
  apply local_plusCoefficient
  intro i k
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum (fun l _ => (hP i l).mul contDiffAt_const)

theorem collisionFirst_smooth {n : ℕ} (x : Fin (n+1) → ℝ) (ρ : ℝ) (u : Fin n → ℝ) :
    ContDiffAt ℝ ω (collisionFirst ρ) u := by
  have H := (eulerFirst_smooth x ρ (fun _ => 1) u contDiffAt_const).comp u
    (contDiff_id.contDiffAt.prodMk contDiffAt_const)
  have he : (fun w : Fin n → ℝ => eulerFirst x ρ (fun _ => 1) (w,0)) = collisionFirst ρ := by
    funext w j
    have hz : branchNodes x 0 = 0 := by funext i; simp [branchNodes]
    simp [eulerFirst,collisionFirst,shiftedCollision,hz]
  change ContDiffAt ℝ ω (fun w : Fin n → ℝ => eulerFirst x ρ (fun _ => 1) (w,0)) u at H
  rwa [he] at H

theorem actual_euler_branch {n : ℕ} (x p : Fin (n+1) → ℝ) (ρ : ℝ)
    (hp : p 0 = 1)
    (hP : ∀ j : Fin n, plusCoefficient (shiftedCollision p) (j.val+1) =
      ((n+1).choose (j.val+1) : ℝ)*ρ^(j.val+1)) :
    ∃ g : ℝ → Fin (n+1) → ℝ, g 0 = p ∧ ContDiffAt ℝ ω g 0 ∧
      ∀ᶠ δ : ℝ in 𝓝 0,
        (∏ i, (coeffPolynomial (g δ)).eval (branchNodes x δ i)) = 1 ∧
        ∀ j : Fin n, plusCoefficient (companionPolynomial (branchNodes x δ) (g δ)*shiftedEuler) (j.val+1) =
          ((n+1).choose (j.val+1) : ℝ)*ρ^(j.val+1) := by
  let u : Fin n → ℝ := fun i => p i.succ
  have hu : (Fin.cons 1 u : Fin (n+1) → ℝ) = p := by
    funext i
    refine Fin.cases hp.symm (fun j => rfl) i
  obtain ⟨a,ha,ha',hProd,hzero⟩ := analytic_euler_constant x u
  have hz : branchNodes x 0 = 0 := by funext i; simp [branchNodes]
  have he : ∀ᶠ w in 𝓝 u, eulerFirst x ρ a (w,0) = collisionFirst ρ w := by
    filter_upwards [hzero] with w hw
    funext j
    simp [eulerFirst,collisionFirst,shiftedCollision,hz,hw]
  have h0 : eulerFirst x ρ a (u,0) = 0 := by
    funext j
    simp only [eulerFirst,ha,hz,hu,Pi.zero_apply]
    rw [← shiftedCollision,hP j,sub_self]
  obtain ⟨E,hE⟩ := collisionFirst_regular ρ u (collisionFirst_smooth x ρ u)
  have hDer : HasFDerivAt (fun w => eulerFirst x ρ a (w,0)) (E : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) u :=
    hE.congr_of_eventuallyEq he
  obtain ⟨r,hr,hr',hrE,-⟩ := regular_zero_graph (eulerFirst x ρ a) u 0
    (eulerFirst_smooth x ρ a u ha') h0 E hDer
  let g : ℝ → Fin (n+1) → ℝ := fun δ => Fin.cons (a (r δ,δ)) (r δ)
  have hg0 : g 0 = p := by simp [g,hr,ha,hu]
  have hR : Tendsto (fun δ => (r δ,δ)) (𝓝 0) (𝓝 (u,0)) := by
    simpa only [hr,id_eq] using hr'.continuousAt.tendsto.prodMk_nhds tendsto_id
  have hg : ContDiffAt ℝ ω g 0 := by
    apply contDiffAt_pi.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change ContDiffAt ℝ ω (fun δ => a (r δ,δ)) 0
      have H : ContDiffAt ℝ ω (fun δ => (r δ,δ)) 0 := hr'.prodMk contDiffAt_id
      have ha'' := ha'
      rw [← hr] at ha''
      exact ContDiffAt.comp (f := fun δ : ℝ => (r δ,δ)) 0 ha'' H
    · change ContDiffAt ℝ ω (fun δ => r δ j) 0
      exact (contDiff_apply ℝ (fun _ => ℝ) j).contDiffAt.comp _ hr'
  refine ⟨g,hg0,hg,?_⟩
  filter_upwards [hR.eventually hProd,hrE] with δ hpδ heδ
  refine ⟨sub_eq_zero.mp hpδ,fun j => ?_⟩
  exact sub_eq_zero.mp (congrFun heδ j)

#print axioms IE28.actual_euler_branch

end
end IE28
