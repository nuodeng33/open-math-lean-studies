module

public import StructureCompetition.PencilSelection.Delete

/-!
# The unrestricted sixth gate cannot supply the missing direction

THREE-SHARED.md §2 and ONE-DIRECTION-SHARED.md §4. Each operand may
use the entire fifth readout space. All projections below are only
a device for the proof and cost no implicit operations in a program.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

variable {D : Data} {a p : ℝ[X]} {π : PolyEnd} {V4 V5 V6 : ℕ → Reg}

theorem Removes.keeps_old (h : Removes D a π) (ha : a ∈ D.v*D.v)
    {f : ℝ[X]} (hf : f ∈ augment D.v a) : π f = f :=
  h.keeps f (augment_le (within_square (e_v D (D_one D))) ha hf)

theorem Removes.reduces (h : Removes D a π) (ha : a ∈ D.v*D.v)
    {f : ℝ[X]} (hf : f ∈ augment D.v a) : ∃ c : ℝ, π (a*f) = C c * a := by
  obtain ⟨x,hx,b,rfl⟩ := mem_augment.mp hf
  obtain ⟨r,u,v,w,z,c,rfl⟩ := combo_exists hx
  refine ⟨c,?_⟩
  rw [show a*(combo D r u v w z + C c+b • a) =
      r • (a*D.t) + u • (a*D.h) + v • (a*D.q) + w • (a*X^2) +
        z • (a*X) + c • a + b • (a*a) by simp only [combo,smul_eq_C_mul]; ring]
  simp only [map_add,map_smul,h.top,h.octic,h.quartic,h.square,h.linear,h.sq,h.keeps _ ha,
    smul_zero,zero_add,add_zero,← smul_eq_C_mul]

theorem Removes.project_product (h : Removes D a π) (ha : a ∈ D.v*D.v)
    (hp : oneProduct (augment D.v a) p) :
    ∃ c : ℝ, oneProduct D.v (π p-C c*a) := by
  obtain ⟨x,hx,y,hy,hp⟩ := hp
  obtain ⟨u,hu,b,rfl⟩ := mem_augment.mp hx
  obtain ⟨v,hv,d,rfl⟩ := mem_augment.mp hy
  obtain ⟨f,hf,r,he⟩ := mem_augment.mp hp
  let Z := augment D.v a
  have hw : b • v + d • u + (b*d) • a ∈ Z := Z.add_mem
    (Z.add_mem (Z.smul_mem b (old_mem hv)) (Z.smul_mem d (old_mem hu)))
      (Z.smul_mem _ (new_mem _ _))
  obtain ⟨k,hk⟩ := h.reduces ha hw
  have hm := h.keeps_old ha hp
  rw [map_sub,← he,show (u+b • a)*(v+d • a) =
      u*v + a*(b • v+d • u+(b*d) • a) by simp only [smul_eq_C_mul,map_mul]; ring,
    map_add,h.keeps _ (mul_mem_mul hu hv),hk,smul_eq_C_mul] at hm
  refine ⟨r+k,u,hu,v,hv,?_⟩
  rw [map_add,add_mul,show π p - (C r*a+C k*a)-u*v = f by
    rw [sub_eq_iff_eq_add.mp hm]; ring]
  exact hf

theorem sixth_impossible (hn : NormalPrefix P V4)
    (h5 : ∀ᶠ n in atTop, Program (V4 n) 1 (V5 n))
    (h6 : ∀ᶠ n in atTop, Program (V5 n) 1 (V6 n))
    (ha : Approaches V5 A) (hg : Approaches V6 G) : False := by
  obtain ⟨B,p,h,_,he⟩ := choose_fifth hn h5 ha
  obtain ⟨q,hq,hm⟩ := hg
  obtain ⟨π,hπ,ht⟩ := h.delete hq
  obtain ⟨n,he,hπ,ha,h6,hq,hno⟩ :=
    (he.and (hπ.and (h.square.and (h6.and (hm.and (h.no_second ht)))))).exists
  rw [he] at h6
  obtain ⟨c,hc⟩ := hπ.project_product ha (gate_product h6 hq)
  exact hno c hc

end
end StructureCompetition.PencilSelection
