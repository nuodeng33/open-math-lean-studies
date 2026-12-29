import AxisProbes

noncomputable section
namespace Axis
variable {ι I P : Type} [Fintype ι]

theorem cancell (a b x y : Bool) (h : diff a x = diff b y) :
    diff x y = diff a b := by
  cases a <;> cases b <;> cases x <;> cases y <;> first | rfl | contradiction

theorem realizeEdge (e : Edge I) : ∃ s : I → Bool, bitHit s e := by
  classical
  refine ⟨fun i => if i=e.dst then e.minus else false,?_⟩
  simp [bitHit,e.distinct,diff]

def col (T : Option P → I → Bool) (i : I) (p : P) :=
  diff (T none i) (T (some p) i)

theorem cols {T : Option P → I → Bool} (h : signsCover Unit T) :
    Function.Injective (col T) := by
  intro i j he
  by_contra hij
  let e : Edge I := ⟨i,j,hij,!(diff (T none i) (T none j))⟩
  obtain ⟨s,hs⟩ := realizeEdge e
  obtain ⟨p,hp⟩ := h (fun _ => e) ⟨s,fun _ => hs⟩
  have hq : diff (T p i) (T p j) = diff (T none i) (T none j) := by
    cases p with
    | none => rfl
    | some p => exact cancell _ _ _ _ (congrFun he p)
  have b : diff (T none i) (T none j) = !(diff (T none i) (T none j)) :=
    hq.symm.trans (hp ())
  generalize diff (T none i) (T none j) = z at b
  cases z <;> contradiction

theorem binaryBound [Fintype I] [Fintype P] {T : Option P → I → Bool}
    (h : signsCover Unit T) : Fintype.card I ≤ 2^Fintype.card P := by
  classical
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ (cols h)

def label (code : I ↪ (P → Bool)) : Option P → I → Bool
  | none, _ => false
  | some p, i => code i p

theorem labelWorks (code : I ↪ (P → Bool)) : signsCover Unit (label code) := by
  intro E _
  have ne := (E ()).distinct
  cases hc : (E ()).minus with
  | false =>
    refine ⟨none,?_⟩
    rintro ⟨⟩
    exact hc.symm
  | true =>
    have h : ∃ p, code (E ()).src p ≠ code (E ()).dst p := by
      by_contra! t
      exact ne (code.injective (funext t))
    obtain ⟨p,hp⟩ := h
    refine ⟨some p,?_⟩
    rintro ⟨⟩
    exact ((test _ _).mpr hp).trans hc.symm

theorem oneComponent [Fintype I] [Fintype P] {v : Ball ι} (hv : Active v) :
    (∃ T : Option P → I → Ball ι, detects Unit T) ↔
       Fintype.card I ≤ 2^Fintype.card P := by
  classical
  rw [probes hv]
  refine ⟨fun ⟨_,h⟩ => binaryBound h,fun h => ?_⟩
  obtain ⟨c⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card I ≤ Fintype.card (P → Bool) by simpa [Fintype.card_fun] using h)
  exact ⟨_,labelWorks c⟩

end Axis
