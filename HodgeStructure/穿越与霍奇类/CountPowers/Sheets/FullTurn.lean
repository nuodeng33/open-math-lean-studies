import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

namespace Sheets

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

def shift (d : ℕ) (T : Module.End K V) : Module.End K (Fin (d+1) → V) where
  toFun x i := if h : i.val+1 < d+1 then x ⟨i.val+1,h⟩ else T (x 0)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply]
    by_cases h : i.val+1 < d+1
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h];simp
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply]
    by_cases h : i.val+1 < d+1
    · simp only [dite_eq_left h]
    · simp only [dite_eq_right h];simp

theorem forward {T : Module.End K V} {x : Fin (d+1) → V} {a : K}
    (h : x ∈ (shift d T).eigenspace a) (i : Fin (d+1)) (hi : i.val+1 < d+1) :
    x ⟨i.val+1,hi⟩ = a • x i := by
  have e := congrFun (Module.End.mem_eigenspace_iff.mp h) i
  simpa only [shift,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hi,Pi.smul_apply] using e

theorem every {T : Module.End K V} {x : Fin (d+1) → V} {a : K}
    (h : x ∈ (shift d T).eigenspace a) (i : Fin (d+1)) :
    x i = a^i.val • x 0 := by
  obtain ⟨j,hj⟩ := i
  induction j with
  | zero => simp
  | succ j ih =>
    have ht : j < d+1 := by omega
    rw [forward h ⟨j,ht⟩ hj,ih ht]
    simp only [smul_smul,pow_succ']

theorem lap {T : Module.End K V} {x : Fin (d+1) → V} {a : K}
    (h : x ∈ (shift d T).eigenspace a) :
    x 0 ∈ T.eigenspace (a^(d+1)) := by
  have e := congrFun (Module.End.mem_eigenspace_iff.mp h) (Fin.last d)
  have hd : ¬(Fin.last d).val+1 < d+1 := by simp
  have hf : T (x 0) = a • x (Fin.last d) := by
    simpa only [shift,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right hd,Pi.smul_apply] using e
  rw [Module.End.mem_eigenspace_iff,hf,every h (Fin.last d),smul_smul,Fin.val_last,pow_succ']

theorem unfoldLap {T : Module.End K V} {v : V} {a : K}
    (h : v ∈ T.eigenspace (a^(d+1))) :
    (fun i : Fin (d+1) => a^i.val • v) ∈ (shift d T).eigenspace a := by
  rw [Module.End.mem_eigenspace_iff]
  funext i
  simp only [shift,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply]
  split
  · rw [pow_succ',smul_smul]
  · have hi : i.val = d := by omega
    rw [hi,Fin.val_zero,pow_zero,one_smul,Module.End.mem_eigenspace_iff.mp h,pow_succ',smul_smul]

def restrict (d : ℕ) (T : Module.End K V) (a : K) :
    (shift d T).eigenspace a ≃ₗ[K] T.eigenspace (a^(d+1)) where
  toFun x := ⟨x.val 0, lap x.property⟩
  invFun v := ⟨fun i => a^i.val • v.val,unfoldLap v.property⟩
  left_inv x := Subtype.ext (funext fun i => (every x.property i).symm)
  right_inv v := Subtype.ext (by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem multiplicity (d : ℕ) (T : Module.End K V) (a : K) :
    Module.finrank K ((shift d T).eigenspace a) =
    Module.finrank K (T.eigenspace (a^(d+1))) :=
  (restrict d T a).finrank_eq

theorem topZero {n : ℕ} {a : K} (ha : IsPrimitiveRoot a n) (hd : d+1<n) :
    (shift d (1 : Module.End K V)).eigenspace a = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h := Module.End.mem_eigenspace_iff.mp (lap hx)
  change x 0 = _ at h
  have h0 : x 0 = 0 := by
    by_contra hn
    have hv : a^(d+1) = 1 := smul_left_injective K hn (h.symm.trans (one_smul K (x 0)).symm)
    exact ha.pow_ne_one_of_pos_of_lt (by omega) hd hv
  funext i
  rw [every hx,h0,smul_zero,Pi.zero_apply]

end Sheets
