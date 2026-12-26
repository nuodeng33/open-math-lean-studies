module

public import RankCompetition.TR05.FanSites

/-!
The projection conditions on a single group of coefficient rows
imply the local rank test, with no assumptions on the data used
by other groups.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {p : Full n}
  {e f : Coord p S} {q : Cell n S} {a : I → Cell n S}
  {P : (Cell n S → ℝ) →ₗ[ℝ] (B → ℝ)}
  {g : I → Coord p S → B} {H : Labels I} {U : Finset I}

theorem decode (hb : Balanced H U) (hg₀ : ∀ i, Function.Injective (g i))
    (hg : ∀ k, k ≠ e → g H.a k = g H.b k)
    (hp : P.ker ≤ zeros (chart p S) P)
    (hs : Separated H U (chart p S) a e f)
    (hc : Vertices.Pair (chart p S) e f q P (g H.b))
    (ht : ∀ i ∈ simple H U, Ordinary p (a i) P (g i)) :
    Decode (chart p S) H e U (config H (chart p S) a e f) P g := by
  refine ⟨hp,hs.independent,?_,?_,?_⟩
  · intro i hi
    rw [keep_simple,mem_insert,mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · rw [ray_a];exact hc.base
    · simpa [ray,H.ne.symm,config_a,config_b] using hc.kills
    rw [ray_ordinary H U _ _ _ _ hi]
    exact (ht _ hi).zero
  · intro i hi z b hn
    by_cases ha : i=H.a
    · subst i
      rw [move_apply,ite_eq_left rfl,config_b]
      exact hc.first_off hg _ hn
    by_cases he : i=H.b
    · subst i
      rw [move_apply,ite_eq_right H.ne.symm,ite_eq_left rfl,config_a,config_b]
      exact hc.second_off _ _ hn
    have hh := (simple_mem H U i).mpr ⟨he,ha,hi⟩
    simp only [move_apply,ha,he,ite_false,config]
    exact (ht _ hh).away _ b hn
  intro z hz hu i hi
  have hh (h : H.a ∈ U) : z H.a = 0 ∧ z H.b = 0 := by
    have h₁ := hu H.a h
    have h₂ := hu H.b (hb.mp h)
    simp only [move_apply,ite_true,H.ne.symm,ite_false,config_b,config_a] at h₁ h₂
    exact hc.recover _ _ hz h₁ h₂
  by_cases ha : i = H.a
  · subst i;exact (hh hi).1
  by_cases he : i = H.b
  · subst i;exact (hh (hb.mpr hi)).2
  refine (ht i ((simple_mem _ _ _).mpr ⟨he,ha,hi⟩)).recover (hg₀ i) _ ?_
  simpa only [move_apply,ha,he,ite_false,config] using hu i hi

end RankCompetition.TR05.Fan
