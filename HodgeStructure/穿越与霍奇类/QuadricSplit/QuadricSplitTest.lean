import QuadricSplitSegment

noncomputable section

open TensorProduct

namespace QuadricSplit

variable {k A B C D V W Z : Type*} [Field k]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module k A] [Module k B] [Module k C] [Module k D]
  [Module k V] [Module k W] [Module k Z]

variable (S : Segment V A k)

def contract (l : A →ₗ[k] k) (V : Type*) [AddCommGroup V] [Module k V] :
    V ⊗[k] A →ₗ[k] V :=
  TensorProduct.lift
    { toFun := fun x => l.smulRight x
      map_add' := by intro x y; ext; simp [smul_add]
      map_smul' := by intro t x; ext y; exact smul_comm (l y) t x }

theorem contract_pure (l : A →ₗ[k] k) (x : V) (y : A) :
    contract l V (x ⊗ₜ[k] y) = l y • x := by
  simp [contract]

structure Test (l : A →ₗ[k] k) : Prop where
  generated : S.terms ≤ Submodule.span k
    {z : V ⊗[k] A | ∃ x y, z = x ⊗ₜ[k] y ∧
        (x ∈ S.lower ∨ l y = 0) ∧ (S.sign x ∈ S.upper ∨ l (S.δ y) = 0)}

variable {l : A →ₗ[k] k}

theorem contract_chain (h : Test S l) {u : V ⊗[k] A} (hu : u ∈ S.terms) :
    contract l V u ∈ S.lower ∧
      contract l V (total S u) - S.d (contract l V u) ∈ S.upper := by
  have hU := h.generated hu
  clear hu
  induction hU using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x,y,rfl,ha,hb⟩ := hz
    rw [total_tmul,map_add,contract_pure,contract_pure,contract_pure,map_smul,
      add_sub_cancel_left]
    constructor
    · rcases ha with hx|hy
      · exact S.lower.smul_mem _ hx
      · rw [hy,zero_smul]; exact S.lower.zero_mem
    · rcases hb with hx|hy
      · exact S.upper.smul_mem _ hx
      · rw [hy,zero_smul]; exact S.upper.zero_mem
  | zero =>
    simp only [map_zero,sub_zero]
    exact ⟨S.lower.zero_mem,S.upper.zero_mem⟩
  | add x y _ _ hx hy =>
    simp only [map_add,add_sub_add_comm]
    exact ⟨S.lower.add_mem hx.1 hy.1,S.upper.add_mem hx.2 hy.2⟩
  | smul a z _ hz =>
    simp only [map_smul,← smul_sub]
    exact ⟨S.lower.smul_mem a hz.1,S.upper.smul_mem a hz.2⟩

theorem detect_cycle (h : Test S l) {t : A} (ht : l t = 0) (hp : l (S.δ t) = 1)
    (x : V) (he : ∃ u ∈ S.terms, total S u = cycle S x t) :
    ∃ a ∈ S.lower, x - S.d a ∈ S.upper := by
  obtain ⟨u,hu,he⟩ := he
  obtain ⟨h₀,h₁⟩ := contract_chain S h hu
  refine ⟨_,h₀,?_⟩
  rwa [he,cycle,map_add,contract_pure,contract_pure,ht,hp,one_smul,zero_smul,add_zero] at h₁

end QuadricSplit
