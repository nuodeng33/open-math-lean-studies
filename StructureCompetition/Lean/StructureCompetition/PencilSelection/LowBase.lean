module

public import StructureCompetition.PencilSelection.GateCheck

/-!
# The actual low space of a recognized history

SEVEN-FLAG.md §1 and PAIR-OBSTRUCTION.md §5. Both products use four
operands from the same fourth space. This is preserved by a common
translation, and the two degrees 24 and 20 certify independence.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure LowBase (U W : Reg) : Prop where
  program : Program initial 4 U
  cap : bounded U 12
  witness : ∃ p ∈ U, p.natDegree = 12
  roots : ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U, W = pairSpan U (a*b) (c*d)

variable {U V W : Reg} {f g z : ℝ[X]}

theorem GateHistory.low (h : GateHistory flagSix W) : ∃ U, LowBase U W := by
  cases h with
  | @push _ _ c d _ _ _ h₅ hc hd ec ed _ _ _ =>
    cases h₅ with
    | @push _ S a b _ _ _ h₄ ha hb ea eb _ _ _ =>
      have hh : bounded S 12 := h₄.cap (by decide)
      have ht : (a*b).natDegree = 24 := by rw [ha.monic.natDegree_mul hb.monic,ea,eb]
      have hm : 12 < (a*b).natDegree := by rw [ht];decide
      exact ⟨S,h₄.program,hh,h₄.realize (by decide),a,ha.mem,b,hb.mem,
        c,(high_augment hh hm hc.mem).resolve_right (by omega),d,(high_augment hh hm hd.mem).resolve_right (by omega),rfl⟩

theorem LowBase.translate (h : LowBase U W) (t : ℝ) :
    LowBase (U.map (taylor t)) (W.map (taylor t)) := by
  obtain ⟨p,hp,h₁⟩ := h.witness
  obtain ⟨a,ha,b,hb,c,hc,d,hd,he⟩ := h.roots
  refine ⟨h.program.translate _,?_,?_,?_⟩
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := Submodule.mem_map.mp hq
    exact (natDegree_taylor ..).trans_le (h.cap _ hr)
  · exact ⟨_,Submodule.mem_map_of_mem hp,(natDegree_taylor ..).trans h₁⟩
  refine ⟨_,Submodule.mem_map_of_mem ha,_,Submodule.mem_map_of_mem hb,
    _,Submodule.mem_map_of_mem hc,_,Submodule.mem_map_of_mem hd,?_⟩
  simp only [he,pairSpan,augment,Submodule.map_sup,Submodule.map_span,Set.image_singleton,
    taylor_mul]

theorem LowBase.change (h : LowBase U W) (hf : f ∈ W) (hg : g ∈ W) (hs : StandardPair f g) :
    W = pairSpan U f g := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := h.roots
  exact (pair_change (bounded_mono h.cap (by decide)) hf hg (hs.minor.trans_ne one_ne_zero)).2

theorem LowBase.ordinary (h : LowBase U W) (hf : f ∈ W) (hg : g ∈ W)
    (hs : StandardPair f g) (hz : f.coeff 23 = 0) :
    OrdinaryPair f g ∧ recoveredSpace f g = U := by
  obtain ⟨p,hp,hd⟩ := h.witness
  obtain ⟨S⟩ := fast_four h.program (by intro ht;have := ht _ hp;omega)
  have ht : S.T.height = 12 := by
    have hu : S.T.height ≤ 12 := h.cap S.T.gen (Eq.mpr (congrArg (fun Y : Reg => S.T.gen ∈ Y) S.T.last) (new_mem _ _))
    have hl := S.T.bound _ hp
    omega
  obtain ⟨a,ha,b,hb,c,hc,d,hd',rfl⟩ := h.roots
  have hi := (pair_change (bounded_mono h.cap (by decide)) hf hg (hs.minor.trans_ne one_ne_zero)).1
  let A : SixPair U := ⟨S,a,b,c,d,ha,hb,old_mem hc,old_mem hd',hi,
    natDegree_mul_le.trans (Nat.add_le_add (h.cap _ ha) (h.cap _ hb)),
    natDegree_mul_le.trans (Nat.add_le_add (h.cap _ hc) (h.cap _ hd'))⟩
  have hx : A.direct := ⟨hc,hd'⟩
  exact ⟨⟨U,A,hf,hg,ht,hx⟩,A.recovery ht hx hf hg hs hz⟩

end
end StructureCompetition.PencilSelection
