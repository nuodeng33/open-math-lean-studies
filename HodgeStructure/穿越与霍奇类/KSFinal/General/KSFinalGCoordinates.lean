import KSFinalGGeneration

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}


def enough (m : ℕ) (A : Type*) [AddCommGroup A] [Module ℚ A] : Prop :=
  FiniteDimensional ℚ A → m+1 ≤ Module.finrank ℚ A

structure Chart (m : ℕ) (A : Type*) [CommRing A] [Algebra ℚ A] where
  coeff : Fin m → A
  centre : A →ₗ[ℚ] ℚ
  get : Fin m → A →ₗ[ℚ] ℚ
  centre_one : centre 1=1
  centre_zero : ∀ i, centre (coeff i)=0
  get_zero : ∀ i, get i 1=0
  get_value : ∀ i j, get i (coeff j) = if i=j then 1 else 0

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem off_one {J : Type*} (b : Module.Basis J ℚ A) (i : J) (h : FiniteDimensional ℚ A → m + 1 ≤ Module.finrank ℚ A) :
    Nonempty (Fin m ↪ {j : J // j≠i}) := by
  classical
  cases finite_or_infinite J with
  | inl hJ =>
    let _ := Fintype.ofFinite J
    apply Function.Embedding.nonempty_of_card_le
    have hh := h (Module.Finite.of_basis b)
    rw [Module.finrank_eq_card_basis b] at hh
    rw [Fintype.card_fin]
    change m ≤ Fintype.card {j : J // ¬j=i}
    rw [Fintype.card_subtype_compl]
    have hone : Fintype.card {j : J // j=i} = 1 := by simp
    omega
  | inr hJ =>
    have hs : ({i}ᶜ : Set J).Infinite := (Set.finite_singleton i).infinite_compl
    exact ⟨Fin.valEmbedding.trans (Set.Infinite.natEmbedding _ hs)⟩

theorem coordinate_data [Nontrivial A]
    (h : FiniteDimensional ℚ A → m + 1 ≤ Module.finrank ℚ A) :
    ∃ c : Fin m → A, ∃ b : A →ₗ[ℚ] ℚ, ∃ f : Fin m → A →ₗ[ℚ] ℚ,
      b 1 = 1 ∧ (∀ i, b (c i)=0) ∧ (∀ i, f i 1=0) ∧
      ∀ i j, f i (c j)=if i=j then 1 else 0 := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ A
  have hn : ¬∀ i, b.coord i (1:A) = 0 := by
    intro ht
    apply one_ne_zero (α:=A)
    apply b.repr.injective
    ext i
    rw [map_zero,zero_apply]
    exact ht i
  obtain ⟨i,hi⟩ := not_forall.mp hn
  obtain ⟨f⟩ := off_one (m:=m) b i h
  let M := (b.coord i 1)⁻¹ • b.coord i
  have hm : M 1 = 1 := inv_mul_cancel₀ hi
  have hj (k) : M (b (f k).val) = 0 := by
    unfold M
    rw [LinearMap.smul_apply]
    have hz : b.coord i (b (f k).val) = 0 := by
      rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply]
      exact ite_eq_right (f k).property.symm
    rw [hz,smul_zero]
  refine ⟨fun k => b (f k).val,M,fun k => b.coord (f k).val - b.coord (f k).val 1 • M,
    hm,hj,?_,?_⟩
  · intro j
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hm,smul_eq_mul,mul_one,sub_self]
  · intro j k
    change (b.coord (f j).val - b.coord (f j).val 1 • M) (b (f k).val) = _
    have he : (f j).val = (f k).val ↔ j=k :=
      ⟨fun e => f.injective (Subtype.ext e),fun e => by rw [e]⟩
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,hj,smul_zero,sub_zero,
      Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply,he]

theorem chart_exists [Nontrivial A] (h : enough m A) : Nonempty (Chart m A) := by
  obtain ⟨v,b,f,h1,h2,h3,h4⟩ := coordinate_data h
  exact ⟨⟨v,b,f,h1,h2,h3,h4⟩⟩

def ia : Option (Fin m) → Axis m r
  | none => a
  | some i => c i

def ib : Option (Fin r) → Axis m r
  | none => b
  | some j => e j

end Standard
end
end KSFinal
