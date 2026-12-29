module

public import RankCompetition.TR05.JetDuoRoute

/-!
Leading and higher differences for a single group, both within a jet and between its jets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Duo
open RankCompetition.TR05.Group Polynomial Circuit
variable {I A B : Type} {s d r a b : ℕ}

namespace Data
variable {D : Data I} {M : ℝ → Bands I A B}
    {u v w : Grid A B} {j : Key I} {i : I}

theorem constant (h : ∀ t, D.patch j t u v ∈ M t) :
    Pi.single j.1 u ∈ special M := by
  have he : IsPoly (fun x : ℝ => x) := IsPoly.linear LinearMap.id
  refine ⟨fun t => D.patch j t u v,?_,by simp [patch],fun t _ => h t⟩
  exact ((PMap.const _).add (PMap.smul he (PMap.const _))).add
    (PMap.smul (he.pow _) (PMap.const _))

theorem within (h : ∀ t, D.patch j t u v ∈ M t) (h' : ∀ t, D.patch j t u w ∈ M t) :
    Pi.single (D.dest j) (v-w) ∈ special M := by
  apply constant_in
  intro t ht
  have hx := (M t).sub_mem (h t) (h' t)
  simp only [patch,add_sub_add_left_eq_sub,← smul_sub] at hx
  have he := (M t).smul_mem ((t^2)⁻¹) hx
  rw [inv_smul_smul₀ (pow_ne_zero 2 ht)] at he
  exact (show (Pi.single (D.dest j) (v-w) : I → Grid A B) =
      Pi.single (D.dest j) v - Pi.single (D.dest j) w from
    map_sub (LinearMap.single ℝ (fun _ : I => Grid A B) _) _ _).symm ▸ he

theorem between (h : ∀ t, D.patch (P i) t u v ∈ M t) (h' : ∀ t, D.patch (Q i) t u w ∈ M t) :
    Pi.single (D.f i) u ∈ special M := by
  have hx : IsPoly (fun t : ℝ => t) := IsPoly.linear LinearMap.id
  let z : I → Grid A B := Pi.single (D.dest (Q i)) w - Pi.single (D.dest (P i)) v
  refine ⟨fun t => (Pi.single (D.f i) u : I → Grid A B) + t • z,
    (PMap.const _).add (PMap.smul hx (PMap.const z)),by simp,fun t ht => ?_⟩
  have hu := (M t).sub_mem (h' t) (h t)
  have he : D.patch (Q i) t u w - D.patch (P i) t u v =
      t • ((Pi.single (D.f i) u : I → Grid A B) + t • z) := by
    simp only [patch,mid,Q,P,ite_true,Bool.false_eq_true,ite_false,smul_zero,add_zero,z,
      smul_add,smul_sub,pow_two,mul_smul]
    abel
  rw [he] at hu
  have hv := (M t).smul_mem t⁻¹ hu
  rwa [inv_smul_smul₀ ht] at hv

end Data

end Duo

end RankCompetition.TR05.Jet
