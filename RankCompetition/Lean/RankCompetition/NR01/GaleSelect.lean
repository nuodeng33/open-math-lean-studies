module

public import RankCompetition.NR01.GaleDual
public import RankCompetition.NR01.GaleLimit

/-!
The minimizing vertex has an incident partner. Pulling it back through the coordinate change gives a cost inequality in the original space.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Odd.Slice Filter Topology

variable {V W : Submodule ℝ E} {x y u v c b z : E}

variable {A B : E ≃ₗ[ℝ] E} {f : E}

theorem selected (ha : Dual A B) (hf : Perp V ≤ W) (hu : u ∈ W) (hv : v ∈ W)
    (h : Anchor (V.map A.toLinearMap) (B u) b) (g : General (V.map A.toLinearMap))
    (h' : Anchor (W.map B.toLinearMap) f c)
    (he : ∃ z ∈ V, weight u z ≠ 0 ∧ weight v z = 0)
    (ht : ∃ z ∈ V, weight v z ≠ 0) (hx : x ∈ V) (hp : Positive (A x)) :
    ∃ p : Points (tangent (V.map A.toLinearMap) (B u)) b,
      (∃ q : Points (tangent (W.map B.toLinearMap) f) c,
        Disjoint (support p.val) (support q.val)) ∧
      weight (B v) p.val ≤ (weight u x)⁻¹ * weight v x ∧
      Sample V u v (support p.val) A ((weight u x)⁻¹ * weight v x) := by
  have hf' := scale_feasible h ((map_iff A _ _).mpr hx) hp
  have h₁ : ∃ z ∈ V.map A.toLinearMap, weight (B u) z ≠ 0 ∧ weight (B v) z = 0 := by
    obtain ⟨a,ha',h₀,h₁⟩ := he
    exact ⟨A a,(map_iff _ _ _).mpr ha',by rwa [ha.symm],by rwa [ha.symm]⟩
  have h₂ : ∃ z ∈ V.map A.toLinearMap, weight (B v) z ≠ 0 := by
    obtain ⟨a,ha',h₀⟩ := ht
    exact ⟨A a,(map_iff _ _ _).mpr ha',by rwa [ha.symm]⟩
  obtain ⟨p,hp',hopp⟩ := minimize h g h' (ha.perp hf)
    ((map_iff _ _ _).mpr hu) ((map_iff _ _ _).mpr hv) h₁ h₂ hf'
  obtain ⟨hm,he⟩ := (h.normalized _).mp p.property.1.1
  obtain ⟨y,hy,hz⟩ := Submodule.mem_map.mp hm
  change A y = p.val at hz
  rw [← hz,ha.symm] at he
  rw [← hz,map_smul,smul_eq_mul,ha.symm,ha.symm,ha.symm] at hp'
  refine ⟨p,hopp,by rwa [← hz,ha.symm],y,hy,?_,?_,?_,?_⟩
  · intro h'
    rw [h',map_zero] at he
    exact zero_ne_one he
  · rw [hz]
    exact p.property.1.2
  · rw [hz]
  rwa [he,mul_one]

end RankCompetition.NR01.Gale.Flag
