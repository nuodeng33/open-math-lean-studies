module

public import RankCompetition.NR01.TransferThirtySides

/-! A hypothetical width-nine factorization at order thirty
fills both simple slices. Every original factor row and
column must equal its projected representative. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

structure System where
  X : Side
  Y : Side
  matrix : ∀ i j, ∑ l, X.val i l * Y.val j l = value (i+j)

def Side.shift (A : Side) (t : Site) : Side where
  val i := A.val (i+t)
  nn i := A.nn (i+t)
  card i := A.card (i+t)
  inj := fun _ _ he => add_right_cancel (A.inj he)
  pivot := by
    intro i l hl
    obtain ⟨j,hj,hh⟩ := A.pivot (i+t) l hl
    refine ⟨j-t,by simpa using hj,fun k hk => ?_⟩
    exact eq_sub_iff_add_eq.mpr (hh (k+t) hk)

def System.swap (F : System) : System where
  X := F.Y
  Y := F.X
  matrix i j := by
    rw [add_comm,← F.matrix]
    exact sum_congr rfl fun _ _ => mul_comm _ _

def System.slide (F : System) (t : Site) : System where
  X := F.X.shift t
  Y := F.Y.shift (-t)
  matrix i j := by
    change ∑ l, F.X.val (i+t) l * F.Y.val (j + -t) l = _
    rw [F.matrix,show i+t+(j + -t) = i+j by abel]

theorem all_points (p : Pair 30 9) (hs : Slice.FullNine p.dir p.base) :
    ∃ e : Fin 30 ≃ Slice.Points p.dir p.base, ∀ j, (e j).val = p.H j := by
  obtain ⟨f,hf⟩ := p.representatives (by decide)
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨f.injective,by rw [Fintype.card_fin,hs.size]⟩
  have hu (j : Fin 30) (z : Slice.Points p.dir p.base)
      (hz : Slice.active (p.H j) ⊆ Slice.active z.val) : z = f j := by
    obtain ⟨i,rfl⟩ := bij.2 z
    exact congrArg f (Gon.root_inj _ ((hf i).symm.trans
      (p.project_rep (by decide) (f i).property.1 hz)))
  refine ⟨Equiv.ofBijective f bij, fun j => ?_⟩
  obtain ⟨y,hy⟩ := Slice.vertex_above (p.H_feasible (by decide) j)
  have h := hu j y hy
  rw [h] at hy
  exact (Slice.vertex_of_unique (p.no_ray (by decide))
    (p.H_feasible (by decide) j) (f j) hy (hu j)).symm

theorem make_side (p : Pair 30 9) : ∃ A : Side, A.val = p.H := by
  have hs := p.nine_full (by decide)
  obtain ⟨e,he⟩ := all_points p hs
  let F : Slice.NineSlice p.dir p.base := ⟨hs,p.no_ray (by decide),Fintype.card_fin 9,
    fun x => Classical.choice (hs.stars (p.no_ray (by decide)) x)⟩
  let f := fun i => (e i).val
  have hi : Function.Injective (fun i => live (f i)) := by
    intro i j h
    have hh : Slice.active (e i).val = Slice.active (e j).val := compl_injective h
    exact e.injective (Subtype.ext ((e i).property.unique (e j).property.1.1 fun _ h => hh ▸ h))
  have hp (i l) (hl : l ∉ live (f i)) :
      ∃! j, l ∈ live (f j) ∧ live (f j) ⊆ insert l (live (f i)) := by
    have hl' : l ∈ Slice.active (e i).val := not_not.mp (fun h => hl (mem_compl.mpr h))
    obtain ⟨j,hj⟩ := e.surjective (F.next (e i) l)
    refine ⟨j,⟨mem_compl.mpr (by unfold f;rw [hj];exact F.omits hl'),?_⟩,?_⟩
    · intro m hm
      by_cases h : m = l
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem (mem_compl.mpr fun h' => (mem_compl.mp hm)
        (by unfold f;rw [hj];exact F.keeps hl' h' h))
    intro k hk
    apply e.injective
    rw [hj]
    symm
    apply F.unique hl' (mem_compl.mp hk.1)
    intro m hm hne
    by_contra h
    exact (mem_compl.mp ((mem_insert.mp (hk.2 (mem_compl.mpr h))).resolve_left hne)) hm
  refine ⟨⟨f,fun i => (e i).property.1.2,?_,hi,hp⟩,funext he⟩
  intro i
  rw [live,card_compl,Fintype.card_fin]
  change 9 - (Slice.active (e i).val).card = 4
  rw [hs.card]

theorem realize (h : Factors (slack 30) 9) : Nonempty System := by
  obtain ⟨p⟩ := Pair.of_factors (by decide) h
  obtain ⟨A,hA⟩ := make_side p
  obtain ⟨B,hB⟩ := make_side p.flip
  refine ⟨⟨A,B.shift (-1),fun i j => ?_⟩⟩
  change ∑ l, A.val i l * B.val (j + -1) l = _
  rw [hA,hB,value_add i j,Gon.symm,← sub_eq_add_neg]
  exact (sum_congr rfl fun _ _ => mul_comm _ _).trans (p.prod (j-1) i)

end RankCompetition.NR01.Odd.Thirty
