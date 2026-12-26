module

public import RankCompetition.TR05.GroupChart

/-!
Two independent checks in the residual product. One uses a quadratic
row at the pivot. At each other point two different nonsingleton
monomials distinguish the residual point from its velocity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Chart

variable {K Q : Type*} (C : Chart K Q)

def main (x w : K → ℝ) : ℝ × (K → ℝ) × ℝ →ₗ[ℝ] (Q → ℝ) where
  toFun v := v.1 • C.val x + C.der x v.2.1 + v.2.2 • C.quad x w
  map_add' a b := by simp [add_smul]; abel
  map_smul' a b := by simp [smul_add,smul_smul]

def side (y x w : K → ℝ) : ℝ × (K → ℝ) × ℝ × ℝ →ₗ[ℝ] (Q → ℝ) where
  toFun v := v.1 • C.val y + C.der y v.2.1 +
    (v.2.2.1 • C.val x + v.2.2.2 • C.der x w)
  map_add' a b := by simp [add_smul]; abel
  map_smul' a b := by simp [smul_add,smul_smul]

theorem tangent_kernel (x z : K → ℝ) (a : ℝ) (he : a • C.val x + C.der x z = 0) :
    a = 0 ∧ z = 0 := by
  have ha := congrFun he C.pivot
  simp at ha
  exact ⟨ha, funext fun i => by simpa [ha] using congrFun he (C.site i)⟩

theorem high (q : Q) (hq : 2 ≤ (C.mask q).card) (z : K → ℝ) :
    C.val 0 q = 0 ∧ C.der 0 z q = 0 := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (C.mask q).card by omega)
  exact ⟨prod_eq_zero hi rfl,d_zero hq z⟩

theorem main_inj {q : Q} (hq : (C.mask q).card = 2) :
    Function.Injective (C.main 0 1) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨a,z,b⟩ he
  change a • C.val 0 + C.der 0 z + b • C.quad 0 1 = 0 at he
  obtain ⟨hv,hd⟩ := C.high q hq.ge z
  have hb : b = 0 := by
    have h := congrFun he q
    simp [hv,hd,quad,dd_one hq] at h
    exact h
  rw [hb,zero_smul,add_zero] at he
  obtain ⟨ha,hz⟩ := C.tangent_kernel _ _ _ he
  rw [ha,hz,hb]
  rfl

variable [Fintype K] [Fintype Q]

theorem two_high (h : Fintype.card K + 3 ≤ Fintype.card Q) :
    ∃ i j : Q, 2 ≤ (C.mask i).card ∧ 2 ≤ (C.mask j).card ∧ i ≠ j := by
  let s := insert C.pivot (univ.image C.site)
  have hs : s.card ≤ Fintype.card K + 1 := by
    refine (card_insert_le ..).trans (Nat.add_le_add_right ?_ _)
    exact card_image_le.trans (by simp)
  have hh {i} (hi : i ∈ sᶜ) : 2 ≤ (C.mask i).card := by
    have ho : i ∉ s := mem_compl.mp hi
    by_contra! ht
    rcases (show (C.mask i).card = 0 ∨ (C.mask i).card = 1 by omega) with h₀|h₁
    · have he := C.inj ((card_eq_zero.mp h₀).trans C.empty.symm)
      exact ho (mem_insert.mpr (Or.inl he))
    obtain ⟨k,hk⟩ := card_eq_one.mp h₁
    exact ho (mem_insert.mpr (Or.inr
      (mem_image.mpr ⟨k,mem_univ _,C.inj ((C.single k).trans hk.symm)⟩)))
  have h' : 1 < (sᶜ).card := by rw [card_compl]; omega
  obtain ⟨i,j,hi,hj,hij⟩ := one_lt_card_iff.mp h'
  exact ⟨i,j,hh hi,hh hj,hij⟩

theorem side_inj (h : Fintype.card K + 3 ≤ Fintype.card Q) :
    ∃ w, Function.Injective (C.side 0 1 w) := by
  obtain ⟨i,j,hi,hj,he⟩ := C.two_high h
  have ht : ∃ k, ¬ (k ∈ C.mask i ↔ k ∈ C.mask j) := by
    by_contra! hu
    exact he (C.inj (Finset.ext hu))
  obtain ⟨k,hk⟩ := ht
  refine ⟨Pi.single k 1,?_⟩
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨a,z,b,c⟩ heq
  change a • C.val 0 + C.der 0 z +
    (b • C.val 1 + c • C.der 1 (Pi.single k 1)) = 0 at heq
  have hc (q : Q) (hq : 2 ≤ (C.mask q).card) :
      b + c * (if k ∈ C.mask q then 1 else 0) = 0 := by
    obtain ⟨hv,hd⟩ := C.high q hq z
    have hz := congrFun heq q
    simp only [Pi.add_apply, Pi.smul_apply,Pi.zero_apply,smul_eq_mul,hv,hd,der_apply,
      d_read,mul_zero,add_zero,zero_add] at hz
    simpa [val,m] using hz
  obtain ⟨hb,hc'⟩ : b = 0 ∧ c = 0 := by
    have h₁ := hc i hi
    have h₂ := hc j hj
    by_cases hi' : k ∈ C.mask i <;> by_cases hj' : k ∈ C.mask j <;>
      simp [hi',hj'] at hk h₁ h₂ <;> constructor <;> linarith
  rw [hb,hc',zero_smul,zero_smul,zero_add,add_zero] at heq
  obtain ⟨ha,hz⟩ := C.tangent_kernel _ _ _ heq
  rw [ha,hz,hb,hc']
  rfl

end Chart
end RankCompetition.TR05.Group
