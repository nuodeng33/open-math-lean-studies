module

public import StructureCompetition.IsolatedGaps.Quantify

/-! Affine saturation of any exact-degree semialgebraic family in the full coefficient chart. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Set
open scoped Polynomial
noncomputable section

abbrev VectorAt (d : ℕ) := Fin (d+1) → ℝ

def saturate (d : ℕ) (P : ℝ[X] → Prop) : Set (VectorAt d) :=
  {x | ∃ p : ℝ[X], P p ∧ p.natDegree = d ∧ p.coeff d ≠ 0 ∧
    ∃ a b : ℝ, a ≠ 0 ∧ x = coordinates (d+1) (p.comp (affine a b))}

abbrev AffData (d : ℕ) := VectorAt d × ℝ × ℝ

def transformed (d : ℕ) (y : AffData d) :=
  (make y.1).comp (affine y.2.1 y.2.2)

lemma transformed_rows (d : ℕ) : Rows (transformed d) := by
  have ha : IsPoly (fun x : AffData d => x.2.1) := (PMap.fst.comp PMap.snd).scalar
  have hb : IsPoly (fun x : AffData d => x.2.2) := (PMap.snd.comp PMap.snd).scalar
  have he : Rows (fun x : AffData d => affine x.2.1 x.2.2) :=
    ((Rows.fixed X).scale ha).add (Rows.scalar hb)
  exact comp_rows (make_rows.pull PMap.fst) (make_short.pull Prod.fst) he

lemma saturate_iff (d : ℕ) (P : ℝ[X] → Prop) (x : VectorAt d) :
    x ∈ saturate d P ↔ ∃ y : AffData d, P (make y.1) ∧
      (make y.1).coeff d ≠ 0 ∧ y.2.1 ≠ 0 ∧ ∀ i, x i = (transformed d y).coeff i.val := by
  constructor
  · rintro ⟨p,hp,hd,ht,a,b,ha,rfl⟩
    refine ⟨(coordinates (d+1) p,a,b),?_⟩
    have he := make_inv (Nat.lt_succ_of_le hd.le)
    simp only [he,transformed]
    exact ⟨hp,ht,ha,fun _ => rfl⟩
  rintro ⟨y,hp,ht,ha,h⟩
  have hd : (make y.1).natDegree = d := by
    have hh := make_height y.1
    exact le_antisymm (by omega) (le_natDegree_of_ne_zero ht)
  exact ⟨make y.1,hp,hd,ht,y.2.1,y.2.2,ha,funext h⟩

theorem semi_saturate (d : ℕ) {P : ℝ[X] → Prop}
    (hp : Semi (fun x : VectorAt d => P (make x))) :
    Semi (fun x => x ∈ saturate d P) := by
  let T := VectorAt d × AffData d
  have hy : PMap (fun x : T => x.2.1) := PMap.fst.comp PMap.snd
  have ha : IsPoly (fun x : T => x.2.2.1) :=
    (PMap.fst.comp (PMap.snd.comp PMap.snd)).scalar
  have hh : Rows (fun x : T => transformed d x.2) := (transformed_rows d).pull PMap.snd
  have ht : IsPoly (fun x : T => (make x.2.1).coeff d) := (make_rows d).comp hy
  have he : Semi (fun x : T => ∀ i, x.1 i = (transformed d x.2).coeff i.val) :=
    Semi.all_finite fun i => ((PMap.proj i).comp PMap.fst).scalar.eq (hh i.val)
  exact ((hp.preimage hy).and (ht.zero.neg.and (ha.zero.neg.and he))).exists_vector.congr
    fun x => (saturate_iff d P x).symm

theorem semi_after (l : Level) (n d : ℕ) :
    Semi (fun x => x ∈ saturate d (After l n)) :=
  semi_saturate d (after_semi l n make_rows make_short)

end

end StructureCompetition.IsolatedGaps
