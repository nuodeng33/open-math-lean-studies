module

public import LogRank.ForkPower
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Projection

/-! A linear projection onto representatives of the cosets of a flat noise law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open LogRank.Spread

variable {G : Type} [Fintype G] [AddCommGroup G]

private theorem flat_entropy (ht : Binary G) (v : Law G) (hv : R v v = 0) :
    log ((supp v).card : ℝ) = H v := by
  have hn : 0 < ((supp v).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (supp_ne v))
  rw [H_eq,← E_const v (log ((supp v).card : ℝ))]
  apply E_eq
  intro z hz
  have he := uniform_zero ht hv (mem_supp.mpr hz)
  have hs := congrArg Real.log he
  rw [log_mul hn.ne' hz.ne',log_one] at hs
  linarith only [hs]

private theorem quotient_entropy (ht : Binary G) (v : Law G) (hv : R v v = 0)
    {t : G} (ht' : t ∈ supp v) (proj : G → G)
    (hproj : ∀ x y, proj x = proj y ↔ x+y ∈ translate t (supp v))
    (p : Law G) : H (law p proj) = H (plus p v) - H v := by
  have he (x z : G) (hz : 0 < v.val z) :
      (plus p v).val (x+z) = (law p proj).val (proj x) * v.val z := by
    rw [plus_atom ht]
    change _ = (∑ y, if proj y = proj x then p.val y else 0) * _
    rw [Finset.sum_mul]
    apply sum_congr rfl
    intro y _
    have hi : v.val (y+(x+z)) = v.val (y+(x+t)) := by
      rw [← add_assoc,← add_assoc,add_comm (y+x) z,add_comm (y+x) t]
      have h := invariant ht hv hz (mem_supp.mp ht') (t+(y+x))
      rwa [cancel2 ht] at h
    have hm : proj y = proj x ↔ y+(x+z) ∈ supp v := by
      rw [hproj,in_translate ht,mem_supp,mem_supp,hi,add_assoc]
    by_cases h : proj y = proj x
    · have ha := uniform_zero ht hv (hm.mp h)
      have hb := uniform_zero ht hv (mem_supp.mpr hz)
      have hc : 0 < ((supp v).card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr (supp_ne v))
      rw [ite_eq_left h,mul_left_cancel₀ hc.ne' (ha.trans hb.symm)]
    rw [ite_eq_right h,value_zero (mt hm.mpr h),mul_zero,zero_mul]
  rw [eq_sub_iff_add_eq,H_eq,E_law,H_eq,H_eq,E_plus]
  conv_lhs => rhs; rw [← E_const p (E v _)]
  rw [← E_add]
  apply E_eq
  intro x hx
  rw [← E_const v (-log ((law p proj).val (proj x))),← E_add]
  apply E_eq
  intro z hz
  rw [he x z hz,log_mul (law_pos p proj hx).ne' hz.ne',neg_add]

variable [Module (ZMod 2) G]

/-- The entropy of the projected law is the entropy gain from adding flat noise. -/
theorem project (ht : Binary G) (v : Law G) (hv : R v v = 0) :
    ∃ proj : G →ₗ[ZMod 2] G, (∀ x, proj (proj x) = proj x) ∧
      Real.log (Fintype.card (LinearMap.ker proj) : ℝ) = H v ∧
      ∀ p : Law G, H (law p proj) = H (plus p v) - H v := by
  obtain ⟨t,ht'⟩ := supp_ne v
  let s := translate t (supp v)
  have hs : Flat s := translate_flat ht (flat_zero ht hv) t
  have hz : (0:G) ∈ s := (in_translate ht).mpr (by rwa [zero_add])
  let U : Submodule (ZMod 2) G :=
    { carrier := {x | x ∈ s}
      zero_mem' := hz
      add_mem' := fun {x y} hx hy => by
        change x + y ∈ s
        simpa only [zero_add] using hs.2 0 hz x hx y hy
      smul_mem' := fun a x hx => by
        rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) a with h|h
        · rw [h,zero_smul]; exact hz
        rw [h,one_smul]; exact hx }
  obtain ⟨V,hV⟩ := Submodule.exists_isCompl U
  let proj := V.projection U hV.symm
  have hk : ∀ x, proj x = 0 ↔ x ∈ s := fun x => Submodule.projection_apply_eq_zero_iff hV.symm
  refine ⟨proj,fun x => Submodule.projection_apply_of_mem_left hV.symm
    (Submodule.projection_apply_mem hV.symm x),?_,?_⟩
  · have hc : Fintype.card (LinearMap.ker proj) = s.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => (LinearMap.mem_ker.trans (hk x)))
    rw [hc,show s.card = (supp v).card from translate_size _ _,flat_entropy ht v hv]
  apply quotient_entropy ht v hv ht' proj
  intro x y
  change _ ↔ x+y ∈ s
  rw [← hk,map_add,flip_eq ht,add_zero]

end LogRank.Fork
