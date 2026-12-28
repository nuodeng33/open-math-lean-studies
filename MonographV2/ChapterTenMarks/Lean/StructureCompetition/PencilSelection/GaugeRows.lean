module

public import StructureCompetition.PencilSelection.ElevenRows

/-!
# Observable coordinates of the two exceptional products

ONE-DIRECTION-SHARED.md §2. The quartic square belongs to the lowest
product table. Its product with the octic belongs to the next table.
These restrictions hold before any limit is taken.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {D : Data} {r : Observers} {f : ℝ[X]}

theorem Scans.low_zero (h : Scans P D r) (i : Channel) (hf : f ∈ D.e*D.e)
    (hx : i ≠ .rx) (hy : i ≠ .ry) (hz : i ≠ .rz) : r i f = 0 := by
  rw [← h.low] at hf
  change f ∈ augment (augment (augment D.u (X^3)) (D.fourth P*X)) (D.fourth P*D.axis) at hf
  obtain ⟨g,hg,a,rfl⟩ := mem_augment.mp hf
  obtain ⟨w,hw,b,rfl⟩ := mem_augment.mp hg
  obtain ⟨v,hv,c,rfl⟩ := mem_augment.mp hw
  obtain ⟨_,_,_,_,_,_,_,_,h₁,h₂,h₃⟩ := h.cols i
  simp [h.old i (u_v D hv),h₁,h₂,h₃,light,hx,hy,hz]

theorem Scans.mid_zero (h : Scans P D r) (i : Channel) (hf : f ∈ D.u*D.u)
    (hp : i ≠ .rp) (hi : i ≠ .ri) (hj : i ≠ .rj)
    (hx : i ≠ .rx) (hy : i ≠ .ry) (hz : i ≠ .rz) : r i f = 0 := by
  rw [← h.mid] at hf
  change f ∈ augment (augment (augment (D.lowTable P D.v).space
    (D.h*X)) (D.h*D.axis)) (D.h*D.h) at hf
  obtain ⟨f₁,h₁,_,rfl⟩ := mem_augment.mp hf
  obtain ⟨f₂,h₂,_,rfl⟩ := mem_augment.mp h₁
  obtain ⟨f₃,h₃,_,rfl⟩ := mem_augment.mp h₂
  obtain ⟨f₄,h₄,_,rfl⟩ := mem_augment.mp h₃
  obtain ⟨f₅,h₅,_,rfl⟩ := mem_augment.mp h₄
  obtain ⟨f₆,h₆,_,rfl⟩ := mem_augment.mp h₅
  obtain ⟨_,_,_,_,_,hb,hc,hd,he,hf,hg⟩ := h.cols i
  simp [h.old i h₆,hb,hc,hd,he,hf,hg,light,hp,hi,hj,hx,hy,hz]

theorem Scans.fourth_square (h : Scans P D r) (i : Channel) :
    let w := observingGauge P D r
    r i (D.fourth P*D.fourth P) =
      light i .rx*w.k₁+light i .ry*w.k₂+light i .rz*w.k₃ := by
  have he := mul_mem_mul (D.fourth_mem P) (D.fourth_mem P)
  by_cases hx : i = .rx
  · subst i;simp [light,observingGauge]
  by_cases hy : i = .ry
  · subst i;simp [light,observingGauge]
  by_cases hz : i = .rz
  · subst i;simp [light,observingGauge]
  simp [light,hx,hy,hz,h.low_zero i he hx hy hz]

theorem Scans.cross (h : Scans P D r) (i : Channel) :
    let w := observingGauge P D r
    r i (D.h*D.fourth P) = light i .rp*w.w₀+light i .ri*w.w₁+light i .rj*w.w₂+
      light i .rx*w.w₃+light i .ry*w.w₄+light i .rz*w.w₅ := by
  have he := mul_mem_mul (D_H D) (e_u D (D.fourth_mem P))
  by_cases hp : i = .rp
  · subst i;simp [light,observingGauge]
  by_cases hi : i = .ri
  · subst i;simp [light,observingGauge]
  by_cases hj : i = .rj
  · subst i;simp [light,observingGauge]
  by_cases hx : i = .rx
  · subst i;simp [light,observingGauge]
  by_cases hy : i = .ry
  · subst i;simp [light,observingGauge]
  by_cases hz : i = .rz
  · subst i;simp [light,observingGauge]
  simp [light,hp,hi,hj,hx,hy,hz,h.mid_zero i he hp hi hj hx hy hz]

end
end StructureCompetition.PencilSelection
