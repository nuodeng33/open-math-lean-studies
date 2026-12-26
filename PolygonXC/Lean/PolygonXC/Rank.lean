module

public import PolygonXC.Planar
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! A section of a rank-at-most-three nonnegative column cone admits planar coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace PolygonXC
open Module
variable {n m : ℕ}

private theorem parametrize {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (h : finrank ℝ V ≤ 2) :
    ∃ u v : V, ∀ w : V, ∃ x y : ℝ, w = x • u + y • v := by
  have hl : finrank ℝ V ≤ finrank ℝ (Fin 2 → ℝ) := by simpa using h
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hl
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨g ![1,0],g ![0,1],fun w => ⟨f w 0, f w 1,?_⟩⟩
  have e : f w = (f w 0) • (![1,0] : Fin 2 → ℝ) + (f w 1) • (![0,1] : Fin 2 → ℝ) := by
    funext i
    fin_cases i <;> simp
  have t := LinearMap.congr_fun hg w
  rw [LinearMap.comp_apply, e, map_add, map_smul, map_smul, LinearMap.id_apply] at t
  exact t.symm

theorem planar_of_rank {A : Matrix (Fin n) (Fin m) ℝ} (hn : ∀ i l, 0 ≤ A i l)
    (hr : A.rank ≤ 3) : Planar A := by
  classical
  let V := Submodule.span ℝ (Set.range A.col)
  have hd : finrank ℝ V ≤ 3 := (Matrix.finrank_span_range_col A).le.trans hr
  let z : Fin m → V := fun l => ⟨A.col l, Submodule.subset_span (Set.mem_range_self _)⟩
  let f : V →ₗ[ℝ] ℝ :=
    (∑ i : Fin n, (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)).comp V.subtype
  have val (l : Fin m) : f (z l) = ∑ i, A i l := by
    simp [f, z]
  have hp (l) : 0 ≤ f (z l) := by
    rw [val]
    exact Finset.sum_nonneg (fun i _ => hn i _)
  have hz (l) (he : f (z l) = 0) (i : Fin n) : A i l = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i l)).mp ((val l).symm.trans he)
      i (Finset.mem_univ _)
  by_cases hall : ∀ l, f (z l) = 0
  · refine ⟨0,0,0,fun _ => le_rfl, fun i => ⟨0,0,0,?_,?_⟩⟩
    · simp
    · intro l
      simp [hz l (hall l)]
  push Not at hall
  obtain ⟨l₀,hnz⟩ := hall
  have sur : Function.Surjective f := by
    intro t
    refine ⟨(t / f (z l₀)) • z l₀, ?_⟩
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hnz]
  have hk : finrank ℝ f.ker ≤ 2 := by
    have h := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,
      finrank_top,Module.finrank_self] at h
    omega
  obtain ⟨u,v,hu⟩ := parametrize (V := ↥f.ker) hk
  let g (l : Fin m) := if f (z l) = 0 then l₀ else l
  have hgp (l) : 0 < f (z (g l)) := by
    unfold g
    split
    · exact lt_of_le_of_ne (hp _) (Ne.symm hnz)
    · next h => exact lt_of_le_of_ne (hp _) (Ne.symm h)
  let w (l) := (f (z (g l)))⁻¹ • z (g l)
  have hw (l) : f (w l) = 1 := by
    unfold w
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (hgp l).ne']
  have hh (l) : w l - w l₀ ∈ f.ker := by
    rw [LinearMap.mem_ker, map_sub, hw, hw, sub_self]
  choose x y he using (fun l => hu ⟨_,hh l⟩)
  refine ⟨x, y, fun l => f (z l), hp, ?_⟩
  intro i
  have e (l : Fin m) :
      u.val.val i * x l + v.val.val i * y l + (w l₀).val i = (w l).val i := by
    have h := congrArg (fun a : f.ker => a.val.val i) (he l)
    change (w l).val i - (w l₀).val i = x l * u.val.val i + y l * v.val.val i at h
    linarith only [h]
  refine ⟨u.val.val i,v.val.val i,(w l₀).val i,?_,?_⟩
  · intro l
    rw [e]
    exact mul_nonneg (inv_nonneg.mpr (hgp l).le) (hn i (g l))
  · intro l
    rw [e]
    by_cases h : f (z l) = 0
    · simp only [hz l h,h,zero_mul]
    change A i l = f (z l) * ((f (z (g l)))⁻¹ * A i (g l))
    rw [show g l = l by simp [g,h], ← mul_assoc, mul_inv_cancel₀ h, one_mul]

end PolygonXC
