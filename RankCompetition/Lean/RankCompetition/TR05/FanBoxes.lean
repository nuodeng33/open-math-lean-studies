module

public import RankCompetition.TR05.FanCorners

/-!
A rectangular set containing exactly two surviving sites imposes
the desired relation by a single genuine rank-one value.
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

namespace Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} (p : Full n)

def toggle : (S → Bool) ≃ (S → Bool) where
  toFun f i := !(f i)
  invFun f i := !(f i)
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp

theorem exchange (a b : Cell n S) (f : S → Bool) :
    pick a b f = a ↔ pick a b (toggle f) = b := by
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro i
  cases h : f i <;> simp [pick,toggle,h,eq_comm]

def Box (a b q : Cell n S) : Prop := ∀ i, q i = a i ∨ q i = b i

theorem picked (a b : Cell n S) (f : S → Bool) : Box a b (pick a b f) := by
  intro i
  cases h : f i <;> simp [pick,h]

variable {W : Type} [AddCommGroup W] [Module ℝ W]

theorem box_sum (a b : Cell n S) (hn : a ≠ b) (F : Cell n S → W)
    (hs : ∀ q, Box a b q → q ≠ a → q ≠ b → F q = 0) :
    (∑ f : S → Bool, F (pick a b f)) = 0 ↔ F a + F b = 0 := by
  let t := univ.filter (fun f : S → Bool => pick a b f = a)
  let z (v : W) (f : S → Bool) := if pick a b f = a then v else 0
  have he (f : S → Bool) : F (pick a b f) = z (F a) f + z (F b) (toggle f) := by
    have hh : pick a b (toggle f) = a ↔ pick a b f = b := by
      rw [exchange]
      have eq : toggle (toggle f) = f := by ext i;simp [toggle]
      rw [eq]
    simp only [z,hh]
    by_cases ha : pick a b f = a
    · simp [ha,hn]
    by_cases hb : pick a b f = b
    · simp [hb,hn.symm]
    simp [ha,hb,hs _ (picked _ _ _) ha hb]
  rw [sum_congr rfl (fun i _ => he i),sum_add_distrib,
    Equiv.sum_comp toggle (z (F b))]
  have hc : 0 < t.card := card_pos.mpr ⟨fun _ => false,by simp [t];funext i;simp [pick]⟩
  have hh (v : W) : ∑ f, z v f = (t.card:ℝ) • v := by
    simp only [z,← sum_filter,sum_const,t,Nat.cast_smul_eq_nsmul]
  rw [hh,hh,← smul_add,smul_eq_zero,or_iff_right (by exact_mod_cast hc.ne')]

theorem box_value (T : (Cell n S → ℝ) →ₗ[ℝ] W) (a b : Cell n S) (hn : a ≠ b)
    (hs : ∀ q, Box a b q → q ≠ a → q ≠ b → T (point (chart p S) q) = 0) :
    T ((chart p S).val (mid p a b)) = 0 ↔
    T (point (chart p S) a) + T (point (chart p S) b) = 0 := by
  rw [← box_sum a b hn (fun q => T (point (chart p S) q)) hs,
    ← map_sum,average,map_smul,smul_eq_zero,or_iff_right (by positivity)]

end Vertices

end RankCompetition.TR05.Fan
