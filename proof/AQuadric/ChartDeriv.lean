module

public import AQuadric.Chart
public import AQuadric.Arcs

/-! A-QUADRIC-INFINITY. The two rational chart derivatives are the actual derivatives of the restricted potential. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (d : Input 𝕜) {u l : 𝕜}

lemma chart_u (hu : u ≠ 0) (l : 𝕜) :
    HasDerivAt (fun s => d.wChart s l) (-d.wChart u l/u) u := by
  have h := (hasDerivAt_const u (d.conic l)).div
    ((hasDerivAt_id' u).const_mul 2) (by exact mul_ne_zero (by norm_num) hu)
  convert h using 1
  · rfl
  norm_num [wChart]
  field_simp

lemma chart_l (u l : 𝕜) :
    HasDerivAt (d.wChart u) (-d.normal l/(2*u)) l := by
  have h := hasDerivAt_id' l
  have he := ((((h.pow 2).const_mul d.T).sub (h.const_mul d.middle)).add_const
    d.offset).div_const (2*u)
  convert he using 1
  · funext s
    simp only [Pi.sub_apply,Pi.pow_apply]
    rfl
  norm_num [normal]
  ring

lemma psi_u (hu : u ≠ 0) (l : 𝕜) :
    HasDerivAt (fun s => d.psi s l) (d.ru u l) u := by
  convert d.potential_path (hasDerivAt_id' u) (d.chart_u hu l)
    (hasDerivAt_const u l) using 1
  · rfl
  unfold ru
  ring

lemma psi_l (u l : 𝕜) : HasDerivAt (d.psi u) (d.rl u l) l := by
  convert d.potential_path (hasDerivAt_const l u) (d.chart_l u l)
    (hasDerivAt_id' l) using 1
  · rfl
  unfold rl
  ring

theorem true_chart (hk : d.κ ≠ 0) (hu : u ≠ 0) (w l g : 𝕜) :
    d.system ⟨u,w,l,g⟩ ↔ w = d.wChart u l ∧ g = d.multiplier u l ∧
      u^4 * deriv (fun s => d.psi s l) u = 0 ∧
      2*u^3 * deriv (d.psi u) l = 0 := by
  rw [d.chart_system hk hu,(d.psi_u hu l).deriv,(d.psi_l u l).deriv]
  rfl

end Input

end
end MultiplicationBudget.AQuadric
