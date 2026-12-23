module

public import StructureCompetition.IsolatedGaps.Literal

/-! Recovering the exact fold constraint in the two-product source quantifier. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Set
open scoped Polynomial
noncomputable section

def allow (l : Level) (c : ℝ) (k : Option Side) (x : Space l) :=
  Off (rows l) (make x.2) ∧
    match k with
    | none => True
    | some σ => threshold σ x.1 ≤ radius l σ c (make x.2)

variable {l : Level} {c : ℝ} {V : Reg} {Y : ℝ[X]}

theorem basic_iff : Basic l c V ↔
    ∃ k x, allow l c k x ∧ V = candidate l k x := by
  constructor
  · rintro (⟨Q,z,g,hy,rfl⟩|⟨σ,b,s,hb,rfl⟩)
    · let P := zeroSlice l z g
      let b := reduced P l Q z 0
      have hb : Bare l b := hy.bare P
      have he : b.coeff (l.degree-5) = g := hy.reduced_fifth P
      have hm : Q ∈ augment (old P l) (header l z 0+b) := (readout_iff hy hb).mpr rfl
      have hu := hb.1
      have hh := l.degree_pos
      have hi : make (coordinates (l.degree-3) b) = b := make_inv (by omega)
      refine ⟨none,(z,coordinates (l.degree-3) b),?_⟩
      simp only [allow,candidate,state,hi,third,chart,he]
      exact ⟨⟨hb.2,trivial⟩,augment_eq ((monic_member hy.top (head_add _ _ _ hb.1).top).mp hm)⟩
    have hu := hb.1
    have hh := l.degree_pos
    have hi : make (coordinates (l.degree-3) b) = b := make_inv (by omega)
    refine ⟨some σ,(fold l σ c b s,coordinates (l.degree-3) b),?_⟩
    simp only [allow,candidate,hi]
    exact ⟨⟨hb.2,(fold_exists ..).mp ⟨s,rfl⟩⟩,rfl⟩
  rintro ⟨k,x,⟨ho,ha⟩,rfl⟩
  have hb : Bare l (make x.2) := ⟨(make_height _).trans (by omega),ho⟩
  cases k with
  | none => exact Or.inl ⟨_,_,_,head_add l x.1 0 hb.1,rfl⟩
  | some σ =>
    obtain ⟨s,hs⟩ := (fold_exists l σ c (make x.2) x.1).mpr ha
    exact Or.inr ⟨σ,_,s,hb,by rw [family,hs];rfl⟩

lemma allow_semi (l : Level) (c : ℝ) (k : Option Side) : Semi (allow l c k) := by
  apply (off_rows (rows l) (make_rows_snd l)).and
  cases k with
  | none => exact Semi.const True
  | some σ =>
    have ht : IsPoly (fun x : Space l => threshold σ x.1) :=
      (IsPoly.const 1).sub ((IsPoly.const _).mul (PMap.fst.scalar.sub (.const 3)))
    exact ht.le (Rows.radius_poly l σ (.const c) (make_rows_snd l))

end

end StructureCompetition.IsolatedGaps
