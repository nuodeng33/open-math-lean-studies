module

public import RankCompetition.NR01.ShadowDimension
public import RankCompetition.NR01.OddLarge

/-!
# Applying the dimension bound to complementary lifts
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

theorem regular_of_points {H : Fin n → Fin r → ℝ} (e : Fin n ≃ Points W b)
    (he : ∀ i, (e i).val = H i) (hd : finrank ℝ W = d)
    (hs : ∀ x : Points W b, BasisSet W (active x.val)) (hW : NoRay W) :
    Regular H d := by
  obtain ⟨D,hD⟩ := directions_of_basis hs
  refine ⟨fun i => by rw [← he i,(hs _).card,hd],?_⟩
  intro i s hi
  rw [← he] at hi
  obtain ⟨y,_,_,_,hy,hk,_⟩ := hD.pivot hW (e i) hi
  obtain ⟨j,rfl⟩ := e.surjective y
  refine ⟨j,?_,?_⟩
  · simp only [← he]
    exact ⟨hy,fun _ h => hk _ (mem_erase.mp h).2 (mem_erase.mp h).1⟩
  intro x hx
  simp only [← he] at hx
  exact e.injective (same_ray hi hx.1 hy (fun _ h hn => hx.2 (mem_erase.mpr ⟨hn,h⟩)) hk)

theorem reverse_regular {H : Fin n → Fin r → ℝ} (h : Regular H d) :
    Regular (fun i : Fin n => H i.rev) d := by
  refine ⟨fun _ => h.1 _,?_⟩
  intro i s hs
  obtain ⟨j,hj,hu⟩ := h.2 _ _ hs
  refine ⟨j.rev,?_,?_⟩
  · simpa only [Fin.rev_rev] using hj
  intro k hk
  have e : k.rev = j := hu k.rev hk
  exact (Fin.rev_rev k).symm.trans (congrArg Fin.rev e)

variable [NeZero n]

theorem regular_of_full (p : Pair n r) (hn : 3 ≤ n)
    (hsub : W ≤ p.bigDir) (hf : ∀ i, Feasible W p.base (p.H i))
    (hd : finrank ℝ W = d) (hs : ∀ x : Points W p.base, BasisSet W (active x.val))
    (hsize : Fintype.card (Points W p.base) = n) :
    Regular p.H d := by
  have hr : NoRay W := fun z hz hp => p.big_no_ray hn z (hsub hz) hp
  have hproj (i : Fin n) (v : Points W p.base) (hv : active (p.H i) ⊆ active v.val) :
      p.project v.val = root i := by
    obtain ⟨hm,hh⟩ := (p.big_normalized hn _).mp (hsub v.property.1.1)
    refine Gon.exposed hn i hm hh ?_
    intro j hj
    have h0 : p.image (p.H i) j = 0 := by rw [p.image_H,hj]
    rw [p.image_apply]
    refine sum_eq_zero fun k _ => ?_
    rcases mul_eq_zero.mp (p.image_vanish (p.h_nn i) h0 k) with h|h
    · rw [h,zero_mul]
    rw [mem_active.mp (hv (mem_active.mpr h)),mul_zero]
  choose f hf' using fun i => vertex_above (hf i)
  have hbij : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_,by rw [Fintype.card_fin,hsize]⟩
    intro i j e
    exact root_inj n ((hproj i _ (hf' i)).symm.trans
      ((congrArg (fun v : Points W p.base => p.project v.val) e).trans (hproj j _ (hf' j))))
  apply regular_of_points (Equiv.ofBijective f hbij) _ hd hs hr
  intro i
  symm
  apply vertex_of_unique hr (hf i) (f i) (hf' i)
  intro z hz
  obtain ⟨j,rfl⟩ := hbij.2 z
  exact congrArg f (root_inj n ((hproj j _ (hf' j)).symm.trans (hproj i _ hz)))

theorem full_dimension (p : Pair n r) (hn : 3 ≤ n)
    (hc : Nat.Coprime 3 n) (hsize : 2*(d+1) < n) (hd : 1 ≤ d) (hu : d ≤ r)
    (ha : Regular p.H d) (hb : Regular p.U (r+1-d)) : 2*d ≤ r+1 := by
  let F : Joint n r d := {
    size := hn
    dim := hu
    pos := hd
    H := p.H
    U := fun i => p.U i.rev
    nonneg := p.h_nn
    row_nonneg := fun i => p.u_nn i.rev
    prod := fun i j => by rw [p.prod,← Gon.rev_entry,Fin.rev_rev]
    cols := ha
    rows := reverse_regular hb
  }
  exact F.dimension_bound hc hsize

end RankCompetition.NR01.Odd.Cubic
