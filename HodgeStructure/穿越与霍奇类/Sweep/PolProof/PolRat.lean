import PolThird
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-! Specialization to four polarized pairs and the genuine group Q/Z. -/
namespace PolRat
open PolFrame PolThird
abbrev QZ := ℚ ⧸ AddSubgroup.zmultiples (1:ℚ)

theorem divide {n : ℕ} (h : 0 < n) :
    Function.Surjective (fun x : QZ => n • x) := by
  let H := AddSubgroup.zmultiples (1 : ℚ)
  intro x
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective H x
  refine ⟨QuotientAddGroup.mk' H (a/n),?_⟩
  change n • (QuotientAddGroup.mk' H (a/n)) = QuotientAddGroup.mk' H a
  rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀]
  exact_mod_cast h.ne'

theorem except {d : Fin 4 → ℕ} (h : ∀ i j, i ≤ j → d i ∣ d j) :
    dividesExcept d := by
  intro j
  by_cases hz : j = 0
  · refine ⟨1,by omega,fun k hk => h 1 k (by omega)⟩
  · exact ⟨0,Ne.symm hz,fun k _ => h 0 k (by omega)⟩

theorem result {V : Type*} [AddCommGroup V] {d : Fin 4 → ℕ}
    {β : V →+ V →+ ℤ} (T : V →+ V →+ V →+ QZ)
    (h : tested T d β) (F : Frame d β)
    (hd : ∀ i j, i ≤ j → d i ∣ d j) (hp : ∀ i, 0 < d i) :
    ∃ w : Fin 4 → Bool → QZ, ∀ i j, i ≠ j → ∀ s, pair T F i j s = d i • w j s :=
  common T h F (except hd) (fun i => divide (hp i))

end PolRat
