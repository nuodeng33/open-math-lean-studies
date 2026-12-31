import MovingRestrict

noncomputable section

namespace MovingSource

open Module Filter Topology

open scoped Matrix Matrix.Norms.Elementwise

variable {I N : Type*} [Fintype I] [Fintype N]

def slice (g : Blocks I N) : Blocks I N →ₗ[ℂ] Blocks I N := (turn g).comp symm

theorem span_of_avoid (U : Submodule ℂ (Blocks I N)) (g : Blocks I N)
    (hg : ∀ x ∈ ann U, (∀ i, g i*x i+(g i*x i)ᵀ=0) → x=0) :
    U ⊔ (slice (tr g)).range=⊤ := by
  let A := U ⊔ (slice (tr g)).range
  refine Submodule.dualAnnihilator_eq_bot_iff.mp (le_bot_iff.mp ?_)
  intro v hv
  obtain ⟨x,rfl⟩ := perfect v
  have h := (Submodule.mem_dualAnnihilator _).mp hv
  have hu : x ∈ ann U := (Submodule.mem_dualAnnihilator _).mpr fun y hy =>
    h y (show y ∈ A from (show U ≤ A from le_sup_left) hy)
  have ht : test g x=0 := by
    apply faithful
    rw [map_zero]
    apply LinearMap.ext
    intro y
    rw [←pair_test]
    exact h _ ((show (slice (tr g)).range ≤ A from le_sup_right) (show slice (tr g) y ∈ (slice (tr g)).range from ⟨y,rfl⟩))
  have hz := hg x hu (fun i => congrFun ht i)
  rw [hz,map_zero]
  exact Submodule.zero_mem _

omit [Fintype I] in
theorem tr_inverse [DecidableEq N] {g k : Blocks I N} (h : k*g=1) :
    tr g * tr k=1 := by
  funext i
  have h' : k i*g i=1 := congrFun h i
  change (g i)ᵀ*(k i)ᵀ=1
  rw [← Matrix.transpose_mul,h',Matrix.transpose_one]


omit [Fintype I] [Fintype N] in
theorem symm_valued (y : Blocks I N) (i : I) : (symm y i)ᵀ=symm y i := by
  change (y i+(y i)ᵀ)ᵀ=y i+(y i)ᵀ
  rw [Matrix.transpose_add, Matrix.transpose_transpose,add_comm]

omit [Fintype I] [Fintype N] in
theorem tr_star (x : Blocks I N) : star (tr x) = tr (star x) := by
  funext i
  ext a b
  rfl

theorem transverse [DecidableEq N] (U : Submodule ℂ (Blocks I N))
    (h : ∀ J : Finset I, J.card*(Fintype.card N-1)^2 ≤ finrank ℂ (U.map (restrict J))) :
    ∃ g : Blocks I N, star g*g=1 ∧ g*star g=1 ∧
      ∀ x : Blocks I N, ∃ u ∈ U, ∃ s : Blocks I N, (∀ i, (s i)ᵀ=s i) ∧ x=u+g*s := by
  obtain ⟨g,ha,hb,hg⟩ := unit_avoid _ (budget U h)
  have hs := span_of_avoid U g hg
  refine ⟨tr g,by rw [tr_star,tr_inverse hb],by rw [tr_star,tr_inverse ha],?_⟩
  intro x
  obtain ⟨u,hu,_,⟨y,rfl⟩,he⟩ := (Submodule.sup_eq_top_iff _ _).mp hs x
  exact ⟨u,hu,symm y,symm_valued y,he⟩

end MovingSource
