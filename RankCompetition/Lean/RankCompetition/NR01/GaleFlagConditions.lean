module

public import RankCompetition.NR01.GaleFlagRank

/-!
# Open conditions under a paired elementary move
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

variable {V W : Submodule ℝ E} {S : Finset (Fin 9)} {A B : E ≃ₗ[ℝ] E}

abbrev Property := (E ≃ₗ[ℝ] E) → (E ≃ₗ[ℝ] E) → Prop

def Stable (P : Property) : Prop :=
  ∀ A B, P A B → ∀ i j (h : i ≠ j), ∀ᶠ t : ℝ in 𝓝 0,
    P (A.trans (shear i j h t)) (B.trans (shear j i h.symm (-t)))

def Paired (A B : E ≃ₗ[ℝ] E) := ∀ x y, Slice.weight (A x) (B y) = Slice.weight x y

theorem paired_stable : Stable Paired := by
  intro A B h i j hij
  exact Eventually.of_forall fun t x y => (shear_pair hij t _ _).trans (h x y)

theorem Paired.flag (h : Paired A B) (hv : Perp V ≤ W) :
    Perp (V.map A.toLinearMap) ≤ W.map B.toLinearMap := by
  intro z hz
  obtain ⟨y,rfl⟩ := B.surjective z
  refine Submodule.mem_map.mpr ⟨y,hv ?_,rfl⟩
  intro x hx
  have he : Slice.weight (B y) (A x) = 0 :=
    hz _ (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  have comm (x y : E) : Slice.weight x y = Slice.weight y x := by
    rw [Slice.weight_apply,Slice.weight_apply]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [comm,h x y,comm] at he
  exact he

namespace Stable

variable {P Q : Property}

theorem both (hp : Stable P) (hq : Stable Q) : Stable (fun A B => P A B ∧ Q A B) := by
  intro A B h i j hij
  exact (hp A B h.1 i j hij).and (hq A B h.2 i j hij)

theorem swap (h : Stable P) : Stable (fun A B => P B A) := by
  intro A B hp i j hij
  have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℝ => -t) 0 by fun_prop).tendsto
  filter_upwards [ht.eventually (h B A hp j i hij.symm)] with t hh
  simpa only [neg_neg] using hh

theorem one (V : Submodule ℝ E) (S : Finset (Fin 9)) :
    Stable (fun A _ => Onto V A S) := fun _ _ h i j hij => Onto.stable h i j hij

theorem all {ι : Type*} [Finite ι] {R : ι → Property} (h : ∀ i, Stable (R i)) :
    Stable (fun A B => ∀ i, R i A B) := by
  intro A B hp i j hij
  rw [eventually_all]
  exact fun k => h k _ _ (hp k) i j hij

theorem allOn {ι : Type*} (T : Finset ι) {R : ι → Property} (h : ∀ i, Stable (R i)) :
    Stable (fun A B => ∀ i ∈ T, R i A B) := by
  intro A B hp i j hij
  rw [eventually_all_finset]
  exact fun k hk => h k _ _ (hp k hk) i j hij

end Stable


end RankCompetition.NR01.Gale.Flag
