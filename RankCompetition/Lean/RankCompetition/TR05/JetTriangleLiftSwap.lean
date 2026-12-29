module

public import RankCompetition.TR05.JetTriangleLiftLocal
public import RankCompetition.TR05.JetTriangleLiftWalk

/-!
The initial triple may be chosen after the sizes of all axes are known.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Triangle.Lift
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane
/-- Re-evaluate the triple after exchanging the coefficient axis with the fourth axis. -/
theorem exchange (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S) (hi : i ∉ S)
    (h₀ : n i ≤ n B.x) (h₁ : n B.x ≤ n B.y)
    (h : useAxis (n B.x) (n B.y) (n i) (n B.z) t k = true) :
    ExistsAt p (insert i S) t (n B.z*k) := by
  have xy : B.x.val ≠ B.y.val := fun e => B.xy (Subtype.ext e)
  have xz : B.x.val ≠ B.z.val := fun e => B.xz (Subtype.ext e)
  have yz : B.y.val ≠ B.z.val := fun e => B.yz (Subtype.ext e)
  have ix : i ≠ B.x.val := fun e => hi (e.symm ▸ B.x.property)
  have iy : i ≠ B.y.val := fun e => hi (e.symm ▸ B.y.property)
  have iz : i ≠ B.z.val := fun e => hi (e.symm ▸ B.z.property)
  let L : Finset (Fin d) := {B.x.val,B.y.val,i}
  let E : Three L := ⟨⟨B.x.val,by simp [L]⟩,⟨B.y.val,by simp [L]⟩,⟨i,by simp [L]⟩,
    fun e => xy (congrArg (fun j : ↥L => j.val) e),fun e => ix.symm (congrArg (fun j : ↥L => j.val) e),
    fun e => iy.symm (congrArg (fun j : ↥L => j.val) e),by
      ext j
      simp only [mem_univ,mem_insert,mem_singleton,Subtype.ext_iff,true_iff]
      simpa only [L,mem_insert,mem_singleton] using j.property⟩
  have hS : S = {B.x.val,B.y.val,B.z.val} := by
    ext j
    simp only [mem_insert,mem_singleton]
    constructor
    · intro hj
      have ht := mem_univ (⟨j,hj⟩ : S)
      simpa only [B.all,mem_insert,mem_singleton,Subtype.ext_iff] using ht
    rintro (rfl|rfl|rfl)
    · exact B.x.property
    · exact B.y.property
    exact B.z.property
  have ht : insert i S = insert B.z.val L := by
    apply (congrArg (insert i) hS).trans
    ext j; simp [L];tauto
  have hz : B.z.val ∉ L := by simp [L,xz.symm,yz.symm,iz.symm]
  simp only [useAxis,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [ht]
  obtain ⟨he,hf⟩ := index_eq hn E
  refine Twin.grow (local_frame p hn E h₀ h₁ h.2) hz (by have := hn B.z;omega) h.1.1 ?_
  rw [he,hf]
  exact h.1.2

theorem swap_ok (p : Full n) (hn : ∀ j, 2 ≤ n j) (B : Three S)
    (hi : i ∉ S) (h₀ : n i ≤ n B.z) (ha : n B.z ≤ n B.x) (hb : n B.x ≤ n B.y)
    (h : swap (n B.x) (n B.y) (n B.z) (n i) t = true) :
    ∃ k, ExistsAt p (insert i S) t k := by
  simp only [swap,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · exact ⟨_,exchange p hn B hi (h₀.trans ha) hb h⟩
  · exact ⟨_,exchange p hn B hi (h₀.trans ha) hb h⟩
  let E := MaxAxis.flip12 (MaxAxis.flip23 (MaxAxis.flip12 B))
  exact ⟨_,exchange p hn E hi h₀ (ha.trans hb) h⟩

end Triangle.Lift

end RankCompetition.TR05.Jet
