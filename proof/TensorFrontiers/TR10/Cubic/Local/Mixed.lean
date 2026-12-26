module

public import TensorFrontiers.TR10.Cubic.Local.Restricted

/-! A mixed cubic entry determines the product of three independent scales. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
  {σ : Place R} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

open scoped Matrix
variable [DecidableEq ι] [DecidableEq κ]
  {i : ι} {A : κ → ℂ} {s : Run σ T p c} {C : Chart p c i A}
variable {j k : ι} {B D : κ → ℂ} {J : Chart p c j B} {K' : Chart p c k D}
  {X : Center s C} {Y : Center s J} {Z : Center s K'}

structure Apart (C : Chart p c i A) (J : Chart p c j B) : Prop where
  left : Far C J
  right : Far J C

/-- Removing the three stars leaves the indicated coefficient of the
ordinary degeneration. -/
theorem away_sum (hij : Apart C J) (hik : Apart C K') (hjk : Apart J K')
    (a : Active X) (b : Active Y) (d : Active Z) :
    σ.res (∑ t ∈ (C.S ∪ J.S ∪ K'.S)ᶜ, s.w t * a.u t * b.u t * d.u t) = form c A B D := by
  let W := C.S ∪ J.S ∪ K'.S
  have hz : (∑ t ∈ W, c t * A t * B t * D t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    simp only [W,Finset.mem_union] at ht
    rcases ht with (h|h)|h
    · simp [hij.left.vanish _ h]
    · simp [hjk.left.vanish _ h]
    simp [hik.right.vanish _ h]
  rw [map_sum,form,← Finset.sum_add_sum_compl W,hz,zero_add]
  apply Finset.sum_congr rfl
  intro t ht
  simp only [Finset.mem_compl,Finset.mem_union,not_or] at ht
  rw [map_mul,map_mul,map_mul,s.redw,a.residue _ ht.1.1,b.residue _ ht.1.2,d.residue _ ht.2]

theorem compare_lead [IsDomain R] {ε d x y : R} (hε : ε ≠ 0)
    (hx : σ.res x ≠ 0) (hy : σ.res y = σ.res x)
    (h : ∀ t : R, t ∣ ε → t ∣ d → Tiny σ t (ε * x - d * y)) :
    ∃ u, σ.res u = 1 ∧ d = ε * u := by
  have he : ε ∣ d := by
    by_contra hn
    have hs := (h _ ((σ.comparable _ _).resolve_left hn) dvd_rfl)
    have hd := ((Tiny.of_not_dvd σ hn).mul x).sub hs
    rw [sub_sub_cancel] at hd
    have hdn : d ≠ 0 := by rintro rfl;exact hn (dvd_zero _)
    exact hx (hy.symm.trans (hd.cancel hdn))
  obtain ⟨u,rfl⟩ := he
  have hh := h ε dvd_rfl (dvd_mul_right _ _)
  rw [mul_assoc,← mul_sub] at hh
  have hr := hh.cancel hε
  rw [map_sub,map_mul,hy,sub_eq_zero] at hr
  exact ⟨u,mul_right_cancel₀ hx (hr.symm.trans (one_mul _).symm),rfl⟩

theorem mixed_product [IsDomain R] (M : Neighbors s C) (N : Neighbors s J) (L : Neighbors s K')
    (hij : Apart C J) (hik : Apart C K') (hjk : Apart J K')
    (a : Active X) (b : Active Y) (d : Active Z)
    (ht : T i j k = form c A B D) (hn : T i j k ≠ 0) :
    ∃ u, σ.res u = 1 ∧ a.d * b.d * d.d = s.ε * u := by
  obtain ⟨r,hr,hrr⟩ := at_eval X.row Y.row Z.row
  refine compare_lead s.nz (hrr.symm ▸ hn : σ.res r ≠ 0)
    ((away_sum hij hik hjk a b d).trans (ht.symm.trans hrr.symm)) ?_
  intro θ he hs
  have h1 := star_negligible M hij.left hik.left a b d he hs
  have h2 := star_negligible N hjk.left hij.right b d a he (by convert hs using 1; ring)
  have h3 := star_negligible L hik.right hjk.right d a b he (by convert hs using 1; ring)
  have h2' : starForm J.S (s.w * Y.f) Z.f X.f =
      starForm J.S (s.w * X.f) Y.f Z.f := by
    apply Finset.sum_congr rfl
    intro t _
    simp only [Pi.mul_apply]
    ring
  have h3' : starForm K'.S (s.w * Z.f) X.f Y.f =
      starForm K'.S (s.w * X.f) Y.f Z.f := by
    apply Finset.sum_congr rfl
    intro t _
    simp only [Pi.mul_apply]
    ring
  rw [h2'] at h2
  rw [h3'] at h3
  let W := C.S ∪ J.S ∪ K'.S
  have hu : Tiny σ θ (starForm W (s.w * X.f) Y.f Z.f) := by
    unfold W starForm
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨hik.left.disj,hjk.left.disj⟩),Finset.sum_union hij.left.disj]
    exact (h1.add h2).add h3
  have hrest : (∑ t ∈ Wᶜ, s.w t * X.f t * Y.f t * Z.f t) =
      a.d * b.d * d.d * ∑ t ∈ Wᶜ, s.w t * a.u t * b.u t * d.u t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht'
    simp only [W, Finset.mem_compl,Finset.mem_union,not_or] at ht'
    rw [a.outside _ ht'.1.1,b.outside _ ht'.1.2,d.outside _ ht'.2]
    ring
  rw [← hr,form,← Finset.sum_add_sum_compl W, hrest, add_sub_cancel_right]
  exact hu

end TensorFrontiers.TR10.Cubic.Local
