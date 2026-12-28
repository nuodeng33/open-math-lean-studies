module

public import StructureCompetition.RealProjection.Interval

/-! Transferring a compatible endpoint and approaching it from within the required sign cell. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

variable {R : Type*} [CommRing R]
variable {x y w : R →+* ℝ} {a b c : ℝ} {q p : R[X]} {B D : Finset R[X]}

namespace Match

theorem refl (B : Finset R[X]) (x : R →+* ℝ) (a : ℝ) : Match B x a x a :=
  fun _ _ => SameSign.refl _

theorem symm (h : Match B x a y b) : Match B y b x a := fun q hq => (h q hq).symm

theorem trans (h : Match B x a y b) (g : Match B y b w c) : Match B x a w c :=
  fun q hq => (h q hq).trans (g q hq)

theorem mono (h : Match B x a y b) (hd : D ⊆ B) : Match D x a y b :=
  fun q hq => h q (hd hq)

theorem weak (h : Match B x a x b) : Weak B x a b := fun q hq => (h q hq).compatible

theorem transfer {d : ℝ} (ha : Match B x a y b) (hc : Match B x c y d) (h : Weak B x a c) :
    Weak B y b d := fun q hq => (Compatible.transfer (ha q hq) (hc q hq)).mp (h q hq)

end Match

theorem weak_closed (B : Finset R[X]) (x : R →+* ℝ) (a : ℝ) :
    IsClosed {t | Weak B x a t} := by
  simp only [Weak,Set.ofPred_forall]
  exact isClosed_iInter fun q => isClosed_iInter fun _ =>
    (Compatible.closed _).preimage (q.map x).differentiable.continuous

lemma value_continuous (x : R →+* ℝ) (p : R[X]) : Continuous (fun t => value x t p) :=
  (p.map x).differentiable.continuous

theorem Full.member_segment (h : Full B) (h1 : Match B x a y b)
    (h2 : Match B x a y c) {t : ℝ} (ht : t ∈ uIcc b c) : Match B x a y t := by
  by_cases eb : t = b
  · exact eb.symm ▸ h1
  by_cases ec : t = c
  · exact ec.symm ▸ h2
  have hi : t ∈ uIoo b c := by
    rcases mem_uIcc.mp ht with h|h
    · exact mem_uIoo_of_lt (lt_of_le_of_ne h.1 (Ne.symm eb)) (lt_of_le_of_ne h.2 ec)
    rw [uIoo_comm]
    exact mem_uIoo_of_lt (lt_of_le_of_ne h.1 (Ne.symm ec)) (lt_of_le_of_ne h.2 eb)
  exact h1.trans (h.segment (h1.symm.trans h2).weak hi)

theorem Full.approach (h : Full B) (ha : Match B x a y b) (hc : Weak B y b c)
    {V : Set ℝ} (ho : IsOpen V) (hv : c ∈ V) : ∃ t ∈ V, Match B x a y t := by
  by_cases he : b = c
  · exact ⟨b,he.symm ▸ hv,ha⟩
  have ht : c ∈ closure (uIoo b c) := by rw [closure_uIoo he]; exact right_mem_uIcc
  obtain ⟨t,ht',hm⟩ := _root_.mem_closure_iff.mp ht _ ho hv
  exact ⟨t,ht',ha.trans (h.segment hc hm)⟩

theorem Full.cross (h : Full B) (h1 : Match B x a y b) (h2 : Match B x a y c)
    (hb : value y b p ≤ 0) (hc : 0 ≤ value y c p) :
    ∃ t, Match B x a y t ∧ value y t p = 0 := by
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc (a := b) (b := c) (value_continuous y p).continuousOn
    (mem_uIcc.mpr (Or.inl ⟨hb,hc⟩))
  exact ⟨t,h.member_segment h1 h2 ht,he⟩

end

end StructureCompetition.RealProjection
