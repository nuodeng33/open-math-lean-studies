import CollisionTriangle
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The rank result takes geometric specialization and monodromy facts
as explicit hypotheses. It does not assert them for any complex variety. -/

namespace Collision.Rank
open Collision.Orbit Collision.Triangle
variable {A B W W₁ W₂ G : Type*} [Fintype A] [Fintype B] [AddCommGroup W] [Module ℚ W]

noncomputable def evaluation (D : A → W) (E : B → W) :
    (A → ℚ) × (B → ℚ) →ₗ[ℚ] W where
  toFun x := (∑ i, x.1 i • D i) + (∑ j, x.2 j • E j)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' r x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,smul_add,Finset.smul_sum,mul_smul]

def difference (A B : Type*) : (A → ℚ) × (B → ℚ) :=
  (fun _ => 1, fun _ => -1)

theorem kernel_rank (D : A → W) (E : B → W)
    (hc : Fintype.card A = 189) (hd : Fintype.card B = 189)
    (ker : ∀ (a : A → ℚ) (b : B → ℚ), (∑ i, a i • D i) + (∑ j, b j • E j) = 0 ↔
                      ∃ q : ℚ, (∀ i, a i = q) ∧ (∀ j, b j = -q)) :
    Module.finrank ℚ (LinearMap.range (evaluation D E)) = 377 := by
  have hk : LinearMap.ker (evaluation D E) =
      Submodule.span ℚ ({difference A B} : Set ((A → ℚ) × (B → ℚ))) := by
    apply Submodule.ext
    rintro ⟨a,b⟩
    rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
    change (∑ i, a i • D i) + (∑ j, b j • E j) = 0 ↔ _
    rw [ker a b]
    constructor
    · rintro ⟨q,hq,hq'⟩
      refine ⟨q, Prod.ext (funext fun i => ?_) (funext fun j => ?_)⟩
      · change q * 1 = a i
        rw [mul_one,hq]
      · change q * (-1) = b j
        rw [mul_neg_one,hq']
    · rintro ⟨q,hq⟩
      refine ⟨q,fun i => ?_,fun j => ?_⟩
      · have h := congrArg (fun t : (A → ℚ) × (B → ℚ) => t.1 i) hq
        change q * 1 = a i at h
        exact h.symm.trans (mul_one q)
      · have h := congrArg (fun t : (A → ℚ) × (B → ℚ) => t.2 j) hq
        change q * (-1) = b j at h
        exact h.symm.trans (mul_neg_one q)
  have hne : difference A B ≠ 0 := by
    intro h
    have hpos : 0 < Fintype.card A := by rw [hc]; decide
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hpos
    exact one_ne_zero (congrArg (fun t : (A → ℚ) × (B → ℚ) => t.1 i) h)
  have ht := LinearMap.finrank_range_add_finrank_ker (evaluation D E)
  rw [hk,finrank_span_singleton hne,Module.finrank_prod,Module.finrank_pi,
    Module.finrank_pi,hc,hd] at ht
  exact Nat.add_right_cancel (show Module.finrank ℚ (LinearMap.range (evaluation D E))
                             + 1 = 377 + 1 from ht)

variable [Group G] [Fintype G] [MulAction G A] [MulAction G B]
  [AddCommGroup W₁] [Module ℚ W₁] [AddCommGroup W₂] [Module ℚ W₂]

theorem bicubic_rank (D : A → W) (E : B → W) (P : W) (hp : P ≠ 0)
    (hc : Fintype.card A = 189) (hd : Fintype.card B = 189)
    (sA : ∑ i, D i = -(27 • P)) (sB : ∑ j, E j = -(27 • P))
    (X Y Z Q : W₁) (ht : X + Y + Z = 0) (hq : Q ≠ 0)
    (specialA : (∀ i, 7 • D i = -P) → 7 • X = -Q ∧ 7 • Y = -Q ∧ 7 • Z = -Q)
    (X' Y' Z' Q' : W₂) (ht' : X' + Y' + Z' = 0) (hq' : Q' ≠ 0)
    (specialB : (∀ j, 7 • E j = -P) → 7 • X' = -Q' ∧ 7 • Y' = -Q' ∧ 7 • Z' = -Q')
    (twoA : ∀ j x y : A, x ≠ j → y ≠ j → ∃ g : G, g • j = j ∧ g • x = y)
    (twoB : ∀ j x y : B, x ≠ j → y ≠ j → ∃ g : G, g • j = j ∧ g • x = y)
    (cross : ∀ i j : A, ∀ x y : B, ∃ g : G, g • i = j ∧ g • x = y)
    (stable : ∀ (a : A → ℚ) (b : B → ℚ),
       (∑ i, a i • D i) + (∑ i, b i • E i) = 0 →
       ∀ g : G, (∑ i, a i • D (g • i)) + (∑ i, b i • E (g • i)) = 0) :
    Module.finrank ℚ (LinearMap.range (evaluation D E)) = 377 := by
  have nA := bicubic_nonconstant D P hc sA X Y Z Q ht hq specialA
  have nB := bicubic_nonconstant E P hd sB X' Y' Z' Q' ht' hq' specialB
  have trA (x y : A) : ∃ g : G, g • x = y := by
    obtain ⟨b,_,_⟩ := nB
    obtain ⟨g,h,_⟩ := cross x y b b
    exact ⟨g,h⟩
  have trB (x y : B) : ∃ g : G, g • x = y := by
    obtain ⟨a,_,_⟩ := nA
    obtain ⟨g,_,h⟩ := cross a a x y
    exact ⟨g,h⟩
  have hn : ∑ i, D i ≠ 0 := by
    intro e
    apply hp
    apply nat_cancel (by decide : 27 ≠ (0 : ℕ))
    rw [sA, neg_eq_zero] at e
    exact e.trans (smul_zero _).symm
  exact kernel_rank D E hc hd fun a b => kernel D E a b trA trB twoA twoB cross nA nB
    (sA.trans sB.symm) hn (stable a b)

end Collision.Rank
