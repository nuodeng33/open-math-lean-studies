module

public import RankCompetition.NR01.ShadowAsymmetricSide

/-!
# The projected row counts without a global simplicity assumption
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable {V T : Submodule ℝ (Fin r → ℝ)} [NeZero n] {p : Pair n r} {i : Fin n}


def singular (W : Submodule ℝ (Fin r → ℝ)) (b : Fin r → ℝ) :=
  univ.filter fun x : Points W b => ¬ BasisSet W (active x.val)

theorem Side.rows (h : Side p.flip T) (hn : 3 ≤ n)
    (hd : finrank ℝ (normal p.flip T) = r+1-d)
    (hv : Fintype.card (Points (normal p.flip T) p.flip.base) = n)
    (F : Perimeter n r d) (he : ∀ i, F.U i = p.U i.rev) :
    ∃ Z : Finset (Fin n), Z.card ≤ (singular (normal p.flip T) p.flip.base).card ∧
      ∀ i ∉ Z, F.dual.ready i := by
  obtain ⟨f,hf⟩ := h.full_equiv hn hv
  let g := fun i : Fin n => f i.rev
  have hi : Function.Injective g := by
    intro i j e
    exact (Fin.rev_rev i).symm.trans ((congrArg Fin.rev (f.injective e)).trans (Fin.rev_rev j))
  have heq (i : Fin n) : (g i).val = F.U i := (hf _).trans (he i).symm
  let Z := univ.filter fun i => g i ∈ singular (normal p.flip T) p.flip.base
  have hsub : Z.image g ⊆ singular (normal p.flip T) p.flip.base := by
    intro x hx
    obtain ⟨i,hZ,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hZ).2
  refine ⟨Z,by rw [← card_image_of_injective Z hi]; exact card_le_card hsub,?_⟩
  intro i hZ
  have hb : BasisSet (normal p.flip T) (active (g i).val) := by
    by_contra he'
    exact hZ (mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,he'⟩⟩)
  refine ⟨?_,?_⟩
  · change (active (F.U i)).card = _
    rw [← heq,hb.card,hd]
  intro s hs
  change s ∈ active (F.U i) at hs
  rw [← heq] at hs
  obtain ⟨y,hy⟩ := one_pivot (h.no_ray hn) hb hs
  obtain ⟨j,hj⟩ := f.surjective y
  have hgj : g j.rev = y := by rw [show g j.rev = f j.rev.rev from rfl,Fin.rev_rev,hj]
  refine ⟨j.rev,?_⟩
  change s ∉ active (F.U j.rev) ∧ (active (F.U i)).erase s ⊆ active (F.U j.rev)
  rw [← heq,← heq,hgj]
  exact hy

open Real
open scoped Matrix

theorem Side.wide (h : Side p V) (hcover : PairCover (normal p V) p.base)
    (F : Perimeter n r d) (he : ∀ i, F.U i = p.U i.rev) : F.PairWide := by
  intro e
  by_contra! hle
  obtain ⟨v,hv⟩ := hcover _ (Nat.le_of_lt_succ hle)
  have h0 : F.massRow e ⬝ᵥ v.val ≤ 0 := by
    apply sum_nonpos
    intro s _
    by_cases hs : 0 < F.massRow e s
    · rw [mem_active.mp (hv (mem_filter.mpr ⟨mem_univ _,hs⟩)),mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hs) (v.property.1.2 _)
  obtain ⟨hmem,hm,_⟩ := (h.feasible F.size _).mp v.property.1
  have ht := trace_hull F.size e (z := p.image v.val) (h.hi hmem)
  change Gon.mass n (p.image v.val) = 1 at hm
  rw [hm,mul_one] at ht
  have hh : F.massRow e ⬝ᵥ v.val = 2*cos (theta n)*(1-cos (2*theta n)) := by
    simp only [dotProduct,Perimeter.massRow,he,sub_mul,add_mul,mul_assoc,sum_sub_distrib,
      sum_add_distrib,← mul_sum]
    simpa only [p.image_apply,mul_assoc] using ht
  rw [hh] at h0
  exact (trace_pos F.size).not_ge h0

end RankCompetition.NR01.Odd.Cubic
