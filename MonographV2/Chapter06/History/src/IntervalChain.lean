import QuarticCompetition
/-! The actual interval graph argument of QUARTIC-COMPETITION §3 after a finite
closed-interval decomposition is given. Left/right ends are unbounded sets,
not artificial finite truncations. -/
namespace MF25.ChapterSix.Quartic
open Set
noncomputable section
variable {ι : Type*}
def chain (I : ι → Set ℝ) (i j : ι) :=
  Relation.ReflTransGen (fun a b => (I a ∩ I b).Nonempty) i j
def tailPath (I : ι → Set ℝ) := ∃ i j, ¬BddBelow (I i) ∧ ¬BddAbove (I j) ∧ chain I i j
private theorem left_or_right {I : Set ℝ} (hI : I.OrdConnected) {x:ℝ} (hx : x∉I) :
    I ⊆ Iio x ∨ I ⊆ Ioi x := by
  by_cases h : I ⊆ Iio x
  · exact Or.inl h
  · obtain ⟨b,hb,hbx⟩ := Set.not_subset.mp h
    have hxb : x≤b := le_of_not_gt hbx
    right;intro a ha
    by_contra ea
    exact hx (hI.out ha hb ⟨le_of_not_gt ea,hxb⟩)
private theorem exists_below {I : ι → Set ℝ} [Finite ι] (hc : (⋃ i,I i)=univ) :
    ∃ i, ¬BddBelow (I i) := by
  by_contra! hh
  have h := (finite_univ.bddBelow_biUnion (S:=I)).2 (fun i _=>hh i)
  rw [biUnion_univ,hc] at h
  exact not_bddBelow_univ h
private theorem exists_above {I : ι → Set ℝ} [Finite ι] (hc : (⋃ i,I i)=univ) :
    ∃ i, ¬BddAbove (I i) := by
  by_contra! hh
  have h := (finite_univ.bddAbove_biUnion (S:=I)).2 (fun i _=>hh i)
  rw [biUnion_univ,hc] at h
  exact not_bddAbove_univ h
theorem finite_interval_chain [Finite ι] (I : ι → Set ℝ) (hc : ∀i, IsClosed (I i))
    (hv : ∀i, (I i).OrdConnected) : (⋃i,I i)=univ ↔ tailPath I := by
  constructor
  · intro cover
    obtain ⟨i,hi⟩ := exists_below cover
    obtain ⟨j,hj⟩ := exists_above cover
    refine ⟨i,j,hi,hj,?_⟩
    by_contra fail
    let S := {k | chain I i k}
    let U := ⋃k∈S, I k
    let V := ⋃k∈Sᶜ, I k
    have split : U ∪ V = univ := (iSup_split I (·∈S)).symm.trans cover
    have hn (k : ι) (h : ¬BddBelow (I k)) : (I k).Nonempty := by
      obtain ⟨y,hy,_⟩ := not_bddBelow_iff.mp h 0;exact ⟨y,hy⟩
    obtain ⟨a,ha⟩ := hn i hi
    obtain ⟨b,hb,_⟩ := not_bddAbove_iff.mp hj 0
    have hu : IsClosed U := (Set.toFinite S).isClosed_biUnion (fun k _=>hc k)
    have hv' : IsClosed V := (Set.toFinite Sᶜ).isClosed_biUnion (fun k _=>hc k)
    have hu' : a∈U := mem_iUnion₂_of_mem (show i∈S from Relation.ReflTransGen.refl) ha
    have hv'' : b∈V := mem_iUnion₂_of_mem (show j∈Sᶜ from fail) hb
    obtain ⟨w,_,hw₁,hw₂⟩ := isPreconnected_closed_iff.mp (isPreconnected_univ : IsPreconnected (univ : Set ℝ)) U V hu hv' split.ge
      ⟨a,mem_univ a,hu'⟩ ⟨b,mem_univ b,hv''⟩
    obtain ⟨k,hk,hwk⟩ := mem_iUnion₂.mp hw₁
    obtain ⟨m,hm,hwm⟩ := mem_iUnion₂.mp hw₂
    exact hm (hk.tail ⟨w,hwk,hwm⟩)
  · rintro ⟨i,j,hi,hj,path⟩
    apply eq_univ_of_forall;intro x
    by_contra miss
    have hx k : x∉I k := fun h=>miss (mem_iUnion_of_mem k h)
    have left : I i ⊆ Iio x := (left_or_right (hv i) (hx i)).resolve_right (fun h=>hi ⟨x,fun _ hy=>(h hy).le⟩)
    have step {a b : ι} (edge : (I a ∩ I b).Nonempty) (ha:I a⊆Iio x) : I b⊆Iio x := by
      obtain ⟨y,hya,hyb⟩ := edge
      exact (left_or_right (hv b) (hx b)).resolve_right (fun h=>(not_lt_of_ge (show y≤x from (ha hya).le)) (show x<y from h hyb))
    have last : I j⊆Iio x := by
      clear hj
      induction path with
      | refl => exact left
      | tail _ edge ih => exact step edge ih
    exact hj ⟨x, fun _ hy=>(last hy).le⟩
/-- With both exterior tails present, failure of coverage gives two nonempty
families with a strict positive gap between their true upper/lower extremal ends.
Every original interval lies entirely on its assigned side. -/
theorem finite_interval_gap [Finite ι] (I : ι → Set ℝ) (hc : ∀i, IsClosed (I i))
    (hv : ∀i, (I i).OrdConnected) (lo : ∃ i, ¬BddBelow (I i)) (hi : ∃ i, ¬BddAbove (I i))
    (miss : ¬tailPath I) :
    ∃ S : Set ι, (⋃i∈S,I i).Nonempty ∧ (⋃i∈Sᶜ,I i).Nonempty ∧
      BddAbove (⋃i∈S,I i) ∧ BddBelow (⋃i∈Sᶜ,I i) ∧
      sSup (⋃i∈S,I i) < sInf (⋃i∈Sᶜ,I i) := by
  have hu := mt (finite_interval_chain I hc hv).mp miss
  obtain ⟨x,hx⟩ := (Set.ne_univ_iff_exists_notMem _).mp hu
  let S := {i | I i ⊆ Iio x}
  let L := ⋃i∈S,I i
  let R := ⋃i∈Sᶜ,I i
  have avoid i : x∉I i := fun he=>hx (mem_iUnion_of_mem i he)
  have rhs {i : ι} (he:i∈Sᶜ) : I i ⊆ Ioi x := (left_or_right (hv i) (avoid i)).resolve_left he
  have hl : L⊆Iio x := by intro y hy; obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp hy; exact hi hy
  have hr : R⊆Ioi x := by intro y hy; obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp hy; exact rhs hi hy
  obtain ⟨a,ha⟩ := lo;obtain ⟨b,hb⟩ := hi
  have haS : a∈S := (left_or_right (hv a) (avoid a)).resolve_right (fun h=>ha ⟨x,fun _ hy=>(h hy).le⟩)
  have hbS : b∈Sᶜ := fun he=>hb ⟨x,fun _ hy=>(he hy).le⟩
  obtain ⟨y,hy,_⟩ := not_bddBelow_iff.mp ha 0
  obtain ⟨z,hz,_⟩ := not_bddAbove_iff.mp hb 0
  have ln : L.Nonempty := ⟨y,mem_iUnion₂_of_mem haS hy⟩
  have rn : R.Nonempty := ⟨z,mem_iUnion₂_of_mem hbS hz⟩
  have lb : BddAbove L := ⟨x,fun _ h=>(hl h).le⟩
  have rb : BddBelow R := ⟨x,fun _ h=>(hr h).le⟩
  have lcl : IsClosed L := (Set.toFinite S).isClosed_biUnion (fun i _=>hc i)
  have rcl : IsClosed R := (Set.toFinite Sᶜ).isClosed_biUnion (fun i _=>hc i)
  exact ⟨S,ln,rn,lb,rb,lt_trans (hl (lcl.csSup_mem ln lb)) (hr (rcl.csInf_mem rn rb))⟩
#print axioms finite_interval_chain
#print axioms finite_interval_gap
end
end MF25.ChapterSix.Quartic
