import FuseAlong

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {Q : QuadraticForm ℝ V} {f g : V →ₗ[ℝ] ℝ} {x : V}
variable {I : Type*} [Fintype I] [Nontrivial I] {E : I → I → Prop} {w : I → ℝ}
variable {s t : I → V →ₗ[ℝ] ℝ} {P : V → Prop}

open Filter Topology

omit [Nontrivial I] in
theorem persistent {i j : I} (ha : along (pathModel E w s t Q) x)
    (he : across E (fun k => s k x) i j) :
    neighborhood (fun y => pathModel E w s t Q y ∧ across E (fun k => s k y) i j) x := by
  apply both_signs
  refine ⟨⟨ha.1,he⟩,fun y => ?_⟩
  have hs : 0 < (-s j) x := by simpa using (neg_pos.mpr he.2.1)
  filter_upwards [ha.2 y,nearby_positive (f := s i) he.1 y,nearby_positive hs y]
    with a h hp hn
  exact ⟨h,hp,by rw [LinearMap.neg_apply] at hn; exact neg_pos.mp hn,he.2.2⟩

theorem through {i j : I} (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hq : ∀ y, 0 ≤ Q y) (ha : along (pathModel E w s t Q) x)
    (he : across E (fun k => s k x) i j) :
    ∀ y, 4 * Q y = (s i-s j) y * (t i-t j) y := by
  have hh (y : V) (h : pathModel E w s t Q y ∧ across E (fun k => s k y) i j) :
      4 * Q y = (s i-s j) y * (t i-t j) y :=
    (path_equal (s := fun k => s k y) (t := fun k => t k y) hw h1
      h.1.1 (hq y) h.1.2.1 h.1.2.2 h.2).1.symm
  have hu := persistent ha he
  apply globalize (hh x hu.1)
  intro y
  obtain ⟨a,h,hp,hm⟩ := hu.2 y
  exact ⟨a,h,hh _ hp,hh _ hm⟩

theorem long_path (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hq : ∀ y, 0 ≤ Q y) (ha : along (pathModel E w s t Q) x)
    (hx : 0 < Q x) :
    ∃ i j, across E (fun k => s k x) i j ∧
    (∀ y, 4*Q y = (s i-s j) y * (t i-t j) y) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ y, Q y = c*((s i-s j) y)^2 := by
  obtain ⟨i,j,he⟩ := find_crossing (s := fun k => s k x) (t := fun k => t k x)
      hw ha.1.1 (hx.trans_le ha.1.2.2)
  have hh := through hw h1 hq ha he
  have hu : (s i-s j) x ≠ 0 := (sub_pos.mpr (he.2.1.trans he.1)).ne'
  obtain ⟨c,hc,h⟩ := one_square hq hh hu
  refine ⟨i,j,he,hh,c,hc.lt_of_ne ?_,h⟩
  intro he'
  rw [h,←he',zero_mul] at hx
  exact (lt_irrefl _) hx

end
end ExactEdges
