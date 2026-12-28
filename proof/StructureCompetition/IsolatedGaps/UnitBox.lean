module

public import StructureCompetition.IsolatedGaps.Active

/-! A uniform positive bound for the pair of projections on the active unit sphere. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection SemiGeometry Set
open scoped Polynomial
noncomputable section

abbrev BoxSpace (l : Level) := ℝ × ℝ × (Fin (l.degree-3) → ℝ)

def unitBox (l : Level) : Set (BoxSpace l) :=
  Icc (2,-1,fun _ => -1) (4,1,fun _ => 1) ∩
    {x | Off baseRows (make x.2.2) ∧ normSq l (make x.2.2) = 1}

def score (l : Level) (x : BoxSpace l) := pairSq l x.1 x.2.1 (make x.2.2)

lemma box_rows (l : Level) : Rows (fun x : BoxSpace l => make x.2.2) :=
  fun j => (make_rows j).comp (PMap.snd.comp PMap.snd)

theorem compact_box (l : Level) : IsCompact (unitBox l) := by
  apply isCompact_Icc.inter_right
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · change IsClosed {x : BoxSpace l | ∀ j ∈ baseRows, (make x.2.2).coeff j = 0}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (poly_continuous (box_rows l j)) continuous_const
  exact isClosed_eq (poly_continuous (Rows.square_sum l (box_rows l))) continuous_const

theorem score_continuous (l : Level) : Continuous (score l) := by
  have h (a : ℝ) : Rows (fun x : BoxSpace l => strip (normal l x.1 x.2.1 a) l (make x.2.2)) := by
    have hz : IsPoly (fun x : BoxSpace l => x.1) := PMap.fst.scalar
    have hg : IsPoly (fun x : BoxSpace l => x.2.1) := (PMap.fst.comp PMap.snd).scalar
    obtain ⟨hh,hl⟩ := prefix_rows l a hz hg
    exact rows_strip (P := fun x : BoxSpace l => normal l x.1 x.2.1 a) l hh hl (box_rows l)
  exact poly_continuous ((Rows.square_sum l (h 1)).add (Rows.square_sum l (h 2)))

theorem unit_bound (l : Level) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Icc (2:ℝ) 4, ∀ g ∈ Icc (-1:ℝ) 1, ∀ p : ℝ[X],
      p.natDegree ≤ l.degree-4 → Off baseRows p → normSq l p = 1 → δ ≤ pairSq l z g p := by
  have h₀ (x : BoxSpace l) (hx : x ∈ unitBox l) : 0 < score l x := by
    refine pairSq_pos _ _ ((make_height x.2.2).trans (by omega)) hx.2.1 ?_
    intro he
    have hh := hx.2.2
    rw [he,normSq_zero] at hh
    exact zero_ne_one hh
  obtain ⟨δ,hδ,h⟩ := (compact_box l).exists_forall_le' (score_continuous l).continuousOn h₀
  refine ⟨δ,hδ,?_⟩
  intro z hz g hg p hd hp hn
  have hh := l.degree_pos
  have hv : make (coordinates (l.degree-3) p) = p := make_inv (by omega)
  have ha (i : Fin (l.degree-3)) : -1 ≤ p.coeff i ∧ p.coeff i ≤ 1 := by
    have hi := (normSq_row l p i.isLt).trans_eq hn
    constructor <;> nlinarith
  have hm : (z,g,coordinates (l.degree-3) p) ∈ unitBox l := by
    refine ⟨⟨⟨hz.1,hg.1,fun i => (ha i).1⟩,hz.2,hg.2,fun i => (ha i).2⟩,?_⟩
    simp only [mem_ofPred_eq,hv,hp,hn,and_self]
  simpa only [score,hv] using h _ hm

end

end StructureCompetition.IsolatedGaps
