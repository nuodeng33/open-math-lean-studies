module

public import ProjectiveSections.Cover

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

variable {K : Type} [Field K] {R : Subring K} {I : Ideal R}
  {M : Submodule R K} {H : Finset K} {z : K} {O : ValuationSubring K}

structure Minimal (M : Submodule R K) (I : Ideal R) (H : Finset K) : Prop extends Cover M I H where
  best : ∀ G : Finset K, Cover M I G → H.card ≤ G.card

theorem minimal {ι : Type} [Fintype ι] (x : ι → K) (I : Ideal R)
    (eq : M = span R (Set.range x)) : ∃ H, Minimal M I H := by
  classical
  let P := fun n : ℕ => ∃ H, Cover M I H ∧ H.card = n
  have ex : ∃ n, P n := ⟨_,_,covers x I eq,rfl⟩
  obtain ⟨H,hH,best⟩ := Nat.find_spec ex
  exact ⟨H,hH,fun G h => best.trans_le (Nat.find_min' ex ⟨G,h,rfl⟩)⟩

lemma Cover.live {ι : Type} [Finite ι] {x : ι → K} (h : Cover M I H)
    (eq : M = span R (Set.range x)) (small : I ≤ Ring.jacobson R)
    (nz : ∃ i, x i ≠ 0) : ∃ z ∈ H, z ≠ 0 := by
  have no : ¬∃ n : ℕ, M^(n+1) ≤ (⊥ : Submodule R K)*M^n := by
    rintro ⟨n,le⟩
    obtain ⟨i,nonzero⟩ := nz
    have hit : x i ∈ M := by rw [eq];exact subset_span (Set.mem_range_self _)
    have bad := le (M.pow_mem_pow hit (n+1))
    rw [bot_mul,Submodule.mem_bot] at bad
    exact pow_ne_zero _ nonzero bad
  obtain ⟨B,i,ext,ne,integral,_⟩ := projective x eq bot_le small no
  have mem : x i ∈ M := by rw [eq];exact subset_span (Set.mem_range_self _)
  obtain ⟨w,hw,unit⟩ := h.cover B (x i) ⟨ext,mem,ne,integral⟩
  exact ⟨w,hw,fun e => unit (by rw [e,zero_div];exact B.nonunits.zero_mem)⟩

lemma Point.change (p : Point M I O z) {h : K} (hh : h ∈ M) (good : h/z ∉ O.nonunits) :
    Point M I O h := by
  obtain ⟨ne,inv⟩ := unscale good
  have hn : h ≠ 0 := fun eq => ne (by rw [eq,zero_div])
  have zn := p.nz
  refine ⟨p.above,hh,hn,?_⟩
  intro w hw
  rw [show w/h = (h/z)⁻¹ * (w/z) by field_simp]
  exact O.toSubring.mul_mem inv (p.into w hw)

end
end MultiplicationBudget.ProjectiveSections
