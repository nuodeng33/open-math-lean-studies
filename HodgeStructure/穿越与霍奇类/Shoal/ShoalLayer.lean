import ShoalMult

namespace LocalArity
open Finset
noncomputable section
variable {R : Type*} [CommRing R] {ι η : Type} [Fintype ι] [Fintype η]
  {J : η → Ideal R} {M : Ideal R}

def layers (J : η → Ideal R) (S : Finset η) : Ideal R :=
  ⨅ j ∈ S, J j

omit [Fintype η] in
theorem in_layer {S : Finset η} {a : R} : a ∈ layers J S ↔ ∀ i ∈ S, a ∈ J i := by
  simp only [layers,Submodule.mem_iInf]

omit [Fintype η] in
theorem flat_bound (h : ∀ j, branch M (J j)) (hM : M.IsMaximal)
    (S : Finset η) : branches M (layers J S) S.card := by
  classical
  refine ⟨S.toList.map J,by simp,?_,?_⟩
  · intro K hk
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hk
    exact h j
  · intro x hx
    refine ⟨1,hM.isPrime.one_notMem,?_⟩
    rw [one_mul,in_layer]
    exact fun j hj => hx (J j) (List.mem_map.mpr ⟨j,mem_toList.mpr hj,rfl⟩)

theorem all_arity (h : ∀ M : Ideal R, M.IsMaximal → ∀ j, branch M (J j))
    (z : ι → R) :
    localRows (relations z (layers J univ)) (Fintype.card η+1) = relations z (layers J univ) := by
  apply arity
  intro M hM
  simpa using flat_bound (h M hM) hM univ

theorem mask (h : ∀ M : Ideal R, M.IsMaximal → ∀ j, branch M (J j))
    (z : ι → R) (S : Finset η) {a : R} (ha : ∀ i ∉ S, a ∈ J i) :
    a ∈ multipliers (relations z (layers J univ)) (S.card+1) := by
  apply transfer (J := layers J S) _ (fun _ hM => flat_bound (h _ hM) hM S) _ z
  · exact fun _ hx => in_layer.mpr fun i _ => in_layer.mp hx i (mem_univ i)
  · intro x hx
    apply in_layer.mpr
    intro i _
    by_cases hi : i ∈ S
    · exact (J i).mul_mem_left a (in_layer.mp hx _ hi)
    · rw [mul_comm]
      exact (J i).mul_mem_left x (ha i hi)

theorem all_kill (h : ∀ M : Ideal R, M.IsMaximal → ∀ j, branch M (J j))
    (z : ι → R) :
    (⨆ i, J i) ≤ multipliers (relations z (layers J univ)) (Fintype.card η) := by
  classical
  refine iSup_le fun i a ha => ?_
  have hq : (univ.erase i).card + 1 = Fintype.card η := by
    rw [card_erase_add_one (mem_univ _),card_univ]
  rw [← hq]
  apply mask h z
  intro j hj
  have e : j = i := by
    by_contra hn
    exact hj (mem_erase.mpr ⟨hn,mem_univ _⟩)
  rwa [e]

end
end LocalArity
