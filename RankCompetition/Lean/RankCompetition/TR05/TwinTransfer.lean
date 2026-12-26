module

public import RankCompetition.TR05.TwinTriple

/-!
Linear-algebra comparison with free normalization slots. An
injective gauged map inside the larger range forces independence
of the original polar columns once the two input dimensions match.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

open Block Growth Mixed
variable {n : Fin 3 → ℕ} {k : ℕ}

section
variable {U V W X G : Type}
  [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [AddCommGroup W] [Module ℝ W] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]

theorem transfer (f : U →ₗ[ℝ] W × G) (g : V →ₗ[ℝ] X) (T : X →ₗ[ℝ] W)
    (hi : Function.Injective f)
    (hs : ∀ u, ∃ v, T (g v) = (f u).1)
    (hd : finrank ℝ V + finrank ℝ G = finrank ℝ U) :
    Function.Injective g := by
  let b : V × G →ₗ[ℝ] W × G := (T.comp g).prodMap (LinearMap.id : G →ₗ[ℝ] G)
  have h : f.range ≤ b.range := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨v,hv⟩ := hs u
    exact ⟨(v,(f u).2),Prod.ext hv rfl⟩
  have h₁ := Submodule.finrank_mono h
  rw [LinearMap.finrank_range_of_inj hi,← hd] at h₁
  have h₂ := b.finrank_range_add_finrank_ker
  rw [finrank_prod] at h₂
  have h₃ := LinearMap.ker_eq_bot.mp (show b.ker = ⊥ from
    Submodule.finrank_eq_zero.mp (by omega))
  intro v w he
  have hb : b (v,0) = b (w,0) := Prod.ext (congrArg T he) rfl
  exact congrArg Prod.fst (h₃ hb)
end

theorem count (p : Full n) (hn : ∀ i, 2 ≤ n i) (k : ℕ) :
    finrank ℝ (Fin k → Core p univ) + finrank ℝ (Fin k → Gauge) =
    finrank ℝ (Row n (Fin k)) := by
  have he : Fintype.card (Coord p univ) + 3 = n 0 + n 1 + n 2 := by
    rw [card_coord,Fin.sum_univ_three]
    have ha := hn 0
    have hb := hn 1
    have hc := hn 2
    omega
  simp [Row,ArrayData,Node,Coeff,Gauge,Core,TangentData,finrank_pi_fintype,finrank_prod]
  simp at he
  linear_combination 2*k*he

def sample : (Cell n univ → ℝ) →ₗ[ℝ] (Index n → ℝ) where
  toFun v q := v (atCell q)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

end RankCompetition.TR05.Twin
