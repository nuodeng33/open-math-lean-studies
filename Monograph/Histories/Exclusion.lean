module

public import Histories.Swap
public import Histories.Wires

/-! A single relation on all excluded labelled outputs, including values also produced by a principal chart. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Rank32
noncomputable section


variable {h : History} {k : ℕ} {P Q : Poly → Prop}

theorem Covered.union (hP : Covered k P) (hQ : Covered k Q) :
    Covered k (fun p => P p ∨ Q p) := by
  obtain ⟨s,fs,hs⟩ := hP
  obtain ⟨t,ft,ht⟩ := hQ
  refine ⟨s∪t,fs.union ft,?_⟩
  rintro p (hp|hp)
  · obtain ⟨F,hF,u,hu⟩ := hs p hp
    exact ⟨F,.inl hF,u,hu⟩
  · obtain ⟨F,hF,u,hu⟩ := ht p hp
    exact ⟨F,.inr hF,u,hu⟩

def Skipped (p : Poly) : Prop :=
  ∃ h, h ∈ catalogue ∧ h ∉ mainLabels ∧ Tagged h p

def Extra (p : Poly) : Prop := ∃ h, Delay h ∧ Tagged h p

/-- Label first, then take the union of outputs. No condition says that
the same polynomial cannot be obtained by a different history. -/
def Excluded (p : Poly) : Prop :=
  ∃ h : History, h.length ≤ 6 ∧ h ∉ mainLabels ∧ Tagged h p

theorem skipped_cover : Covered 32 Skipped := by
  let S := {h : History | h∈catalogue ∧ h∉mainLabels}
  have finite : S.Finite := catalogue.finite_toSet.subset fun _ hx => hx.1
  let := finite.to_subtype
  refine Covered.cases (fun i : S => Tagged i.val)
    (fun i => (strict_excluded i.property.1 i.property.2).1) ?_
  rintro p ⟨h,hc,he,hp⟩
  exact ⟨⟨h,hc,he⟩,hp⟩

theorem extra_cover : Covered 32 Extra := by
  let I := Fin 6 × Fin 33 × Fin 33
  let A (t : I) (p : Poly) := 0 < t.2.1.val ∧ t.2.1.val+t.2.2.val ≤ 2^t.1.val ∧
    Reaches (inputs ℝ) (delayed t.1 t.2.1 t.2.2) p
  apply Covered.cases A
  · intro t
    by_cases ht : 0<t.2.1.val ∧ t.2.1.val+t.2.2.val ≤ 2^t.1.val
    · have le : delayPrice t.1 ≤ 32 := by unfold delayPrice; split_ifs <;> decide
      exact ((delay_bound (by omega : t.1.val ≤ 5) ht.1 ht.2).weaken le).mono
        (fun _ hp => hp.2.2)
    · exact Covered.empty fun _ hp => ht ⟨hp.1,hp.2.1⟩
  · rintro p ⟨_,⟨j,a,b,hj,ha,_,hs,rfl⟩,hp⟩
    have hh : 2^j ≤ (32:ℕ) := Nat.pow_le_pow_right (by decide : 0<2) hj
    exact ⟨(⟨j,by omega⟩,⟨a,by omega⟩,⟨b,by omega⟩),ha,hs,hp.1⟩

theorem excluded_cover : Covered 32 Excluded := by
  apply (skipped_cover.union ((five_bound.weaken (by decide : 25≤32)).union extra_cover)).mono
  rintro p ⟨h,len,out,hp⟩
  rcases alternatives hp len with hc|five|delay
  · exact .inl ⟨h,hc,out,hp⟩
  · exact .inr (.inl five)
  · exact .inr (.inr ⟨h,delay,hp⟩)

theorem excluded_obstruction :
    ∃ q : MvPolynomial (Fin 33) ℝ, q ≠ 0 ∧
      ∀ v ∈ closure (outputs Excluded), MvPolynomial.eval v q = 0 :=
  excluded_cover.obstruction (by decide)

theorem excluded_no_interior : interior (closure (outputs Excluded)) = ∅ :=
  excluded_cover.no_interior (by decide)

/-- The same polynomial vanishes for every actual excluded program. -/
theorem labelled_obstruction :
    ∃ q : MvPolynomial (Fin 33) ℝ, q ≠ 0 ∧
      ∀ (h : History), h.length ≤ 6 → h ∉ mainLabels →
        ∀ v ∈ closure (image h), MvPolynomial.eval v q = 0 := by
  obtain ⟨q,nz,hq⟩ := excluded_obstruction
  refine ⟨q,nz,fun h len skip v hv => hq v (closure_mono ?_ hv)⟩
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,⟨h,len,skip,hp⟩,rfl⟩

theorem excluded_history (len : h.length ≤ 6) (skip : h ∉ mainLabels) :
    Covered 32 (Tagged h) ∧ interior (closure (image h)) = ∅ := by
  have hc : Covered 32 (Tagged h) := excluded_cover.mono (fun _ hp => ⟨h,len,skip,hp⟩)
  exact ⟨hc,hc.no_interior (by decide)⟩

theorem mainLabels_iff : h ∈ mainLabels ↔ ∃ s, h=labels s := by
  constructor
  · simp only [mainLabels,List.mem_cons,List.not_mem_nil,or_false]
    rintro (rfl|rfl|rfl)
    · exact ⟨.square16,rfl⟩
    · exact ⟨.product20,rfl⟩
    · exact ⟨.product24,rfl⟩
  · rintro ⟨s,rfl⟩
    cases s <;> decide

theorem history_classification (len : h.length ≤ 6) :
    ((interior (image h)).Nonempty ↔ h ∈ mainLabels) ∧
    ((interior (closure (image h))).Nonempty ↔ h ∈ mainLabels) := by
  have pos : h ∈ mainLabels → (interior (image h)).Nonempty := by
    intro mem
    obtain ⟨s,rfl⟩ := mainLabels_iff.mp mem
    exact labelled_interior s
  have neg : (interior (closure (image h))).Nonempty → h ∈ mainLabels := by
    intro nonempty
    by_contra skip
    exact nonempty.ne_empty (excluded_history len skip).2
  have lift : (interior (image h)).Nonempty → (interior (closure (image h))).Nonempty :=
    fun ne => ne.mono (interior_mono subset_closure)
  exact ⟨⟨neg ∘ lift,pos⟩,⟨neg,lift ∘ pos⟩⟩

end
end MultiplicationBudget.Histories
