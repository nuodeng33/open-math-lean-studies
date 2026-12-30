import LoomWitness
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]

theorem loss_families (K : Type*) [Field K] (n : ℕ) :
    (∀ c d t, (∀ u v, exactJet (copies3 K true n) u v → c*u+d*v ≤ t) ↔
               (∀ u v, exactJet (copies3 K false n) u v → c*u+d*v ≤ t)) ∧
    (∀ c d, rectangular (copies3 K true n) c d = rectangular (copies3 K false n) c d) ∧
    ∀ i<n, let u:=3*n+3*i+1; let v:=6*n-3*i-2
           exactJet (copies3 K true n) u v ∧
           (∀ x y, u ≤ x → v ≤ y → exactJet (copies3 K true n) x y → x=u ∧ y=v) ∧
           (∀ x y, u ≤ x → v ≤ y → ¬ exactJet (copies3 K false n) x y) ∧
           ∀ c d, 0<c+d → ∃ x y, exactJet (copies3 K true n) x y ∧ c*u+d*v < c*x+d*y := by
  refine ⟨same_totals n K,fun c d => by rw [common_rank3,common_rank3],?_⟩
  intro i hi u v
  obtain ⟨h,h1,h2⟩ := omitted K hi
  refine ⟨h,h1,h2,?_⟩
  intro c d hcd
  obtain ⟨x,y,hx,he⟩ := (all_weights true n K c d).1
  exact ⟨x,y,hx,he.symm ▸ missed hi hcd⟩

end
end Sections
