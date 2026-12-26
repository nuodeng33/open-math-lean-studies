module

public import TensorFrontiers.TR10.Cubic.Basic
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A valuation ring of bounded complex germs. The ultrafilter need not be chosen by any approximation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local


/-- A split residue map with valuation divisibility. -/
structure Place (R : Type) [CommRing R] where
  res : R →+* ℂ
  lift : ℂ →+* R
  section_id : ∀ z, res (lift z) = z
  unit : ∀ {x}, res x ≠ 0 → IsUnit x
  comparable : ∀ a b : R, a ∣ b ∨ b ∣ a

abbrev U := Ultrafilter.of (atTop : Filter ℕ)
abbrev F := (U : Filter ℕ)
abbrev K := Germ F ℂ

def bounded : Subring K where
  carrier := {x | ∃ z : ℂ, x.Tendsto (𝓝 z)}
  zero_mem' := ⟨0, (tendsto_const_nhds (x := (0 : ℂ)) (f := F)).germ_tendsto⟩
  one_mem' := ⟨1, (tendsto_const_nhds (x := (1 : ℂ)) (f := F)).germ_tendsto⟩
  add_mem' := by
    intro a b
    induction a, b using Germ.inductionOn₂ with
    | h a b =>
      rintro ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x + y, ((Germ.coe_tendsto.mp hx).add (Germ.coe_tendsto.mp hy)).germ_tendsto⟩
  mul_mem' := by
    intro a b
    induction a, b using Germ.inductionOn₂ with
    | h a b =>
      rintro ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x * y, ((Germ.coe_tendsto.mp hx).mul (Germ.coe_tendsto.mp hy)).germ_tendsto⟩
  neg_mem' := by
    intro a
    induction a using Germ.inductionOn with
    | h a =>
      rintro ⟨x,hx⟩
      exact ⟨-x,(Germ.coe_tendsto.mp hx).neg.germ_tendsto⟩

def lim (x : bounded) := Classical.choose x.property
theorem to_lim (x : bounded) : x.val.Tendsto (𝓝 (lim x)) :=
  Classical.choose_spec x.property

theorem res_unique {x : bounded} {z : ℂ} (h : x.val.Tendsto (𝓝 z)) : lim x = z := by
  have ha := to_lim x
  generalize x.val = a at h ha
  induction a using Germ.inductionOn with
  | h a => exact tendsto_nhds_unique (Germ.coe_tendsto.mp ha) (Germ.coe_tendsto.mp h)

def evalSeq (f : ℕ → ℂ) {z : ℂ} (hf : Tendsto f F (𝓝 z)) : bounded :=
  ⟨f,z,hf.germ_tendsto⟩

theorem lim_eval (f : ℕ → ℂ) {z : ℂ} (hf : Tendsto f F (𝓝 z)) :
    lim (evalSeq f hf) = z := res_unique hf.germ_tendsto

def constSeq : ℂ →+* bounded where
  toFun z := evalSeq (fun _ => z) tendsto_const_nhds
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def st : bounded →+* ℂ where
  toFun := lim
  map_zero' := lim_eval (fun _ => 0) tendsto_const_nhds
  map_one' := lim_eval (fun _ => 1) tendsto_const_nhds
  map_add' a b := by
    apply res_unique
    have h := to_lim a
    have g := to_lim b
    change (a.val + b.val).Tendsto _
    generalize a.val = x at h ⊢
    generalize b.val = y at g ⊢
    induction x, y using Germ.inductionOn₂ with
    | h x y => exact ((Germ.coe_tendsto.mp h).add (Germ.coe_tendsto.mp g)).germ_tendsto
  map_mul' a b := by
    apply res_unique
    have h := to_lim a
    have g := to_lim b
    change (a.val * b.val).Tendsto _
    generalize a.val = x at h ⊢
    generalize b.val = y at g ⊢
    induction x, y using Germ.inductionOn₂ with
    | h x y => exact ((Germ.coe_tendsto.mp h).mul (Germ.coe_tendsto.mp g)).germ_tendsto

theorem germ_unit {a : bounded} (h : st a ≠ 0) : IsUnit a := by
  have ha : a.val ≠ (0 : K) := by
    intro hz
    have he : a = 0 := Subtype.ext hz
    exact h (by rw [he,map_zero])
  have hinv : a.val⁻¹ ∈ bounded := by
    have ht : a.val.Tendsto (𝓝 (st a)) := to_lim a
    refine ⟨(st a)⁻¹,?_⟩
    generalize a.val = x at ht ⊢
    induction x using Germ.inductionOn with
    | h x => exact ((Germ.coe_tendsto.mp ht).inv₀ h).germ_tendsto
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,hinv⟩,Subtype.ext (mul_inv_cancel₀ ha)⟩

theorem bounded_ratio (a b : ℕ → ℂ) (h : ∀ᶠ n in F, ‖a n‖ ≤ ‖b n‖) :
    ((a / b : ℕ → ℂ) : K) ∈ bounded := by
  have hB : (Ultrafilter.map (a / b) U : Filter ℂ) ≤ 𝓟 (Metric.closedBall 0 1) := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    filter_upwards [h] with n hn
    simp only [Set.mem_preimage,Metric.mem_closedBall,dist_zero_right,Pi.div_apply,norm_div]
    by_cases hb : b n = 0
    · simp [hb]
    exact (div_le_iff₀ (norm_pos_iff.mpr hb)).mpr (by simpa using hn)
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds _ hB
  exact ⟨z,Germ.coe_tendsto.mpr hz⟩

theorem comparable (a b : bounded) : a ∣ b ∨ b ∣ a := by
  by_cases ha : a.val = 0
  · exact Or.inr (by rw [show a = 0 from Subtype.ext ha]; exact dvd_zero _)
  by_cases hb : b.val = 0
  · exact Or.inl (by rw [show b = 0 from Subtype.ext hb]; exact dvd_zero _)
  have hd : a.val / b.val ∈ bounded ∨ b.val / a.val ∈ bounded := by
    generalize a.val = x
    generalize b.val = y
    induction x, y using Germ.inductionOn₂ with
    | h x y =>
      rcases U.em (fun n => ‖x n‖ ≤ ‖y n‖) with h|h
      · exact Or.inl (bounded_ratio x y h)
      exact Or.inr (bounded_ratio y x (h.mono fun _ h => le_of_not_ge h))
  rcases hd with h|h
  · exact Or.inr ⟨⟨_,h⟩,Subtype.ext (mul_div_cancel₀ _ hb).symm⟩
  exact Or.inl ⟨⟨_,h⟩,Subtype.ext (mul_div_cancel₀ _ ha).symm⟩

def standardPart : Place bounded :=
  ⟨st,constSeq,fun z => lim_eval (fun _ => z) tendsto_const_nhds,germ_unit,comparable⟩

end TensorFrontiers.TR10.Cubic.Local
