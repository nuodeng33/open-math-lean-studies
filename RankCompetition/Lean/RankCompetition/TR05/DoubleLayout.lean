module

public import RankCompetition.TR05.BandSearch
public import RankCompetition.TR05.Slots

/-!
Match the abstract list of sizes with the concrete subset of factors.
The angular coordinates are permuted, and every requested cell has
exactly the prescribed mask.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Doubles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Confluence
variable {d h k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {p : Full n}

open RankCompetition.TR05.Confluence.Band.Search

theorem enumerate {l : List ℕ} (h : FitsList n S l) :
    ∃ z : List (Fin d), z.Nodup ∧ (∀ i ∈ z, i ∈ S) ∧ z.map n = l := by
  induction l generalizing S with
  | nil => exact ⟨[],by simp⟩
  | cons a l ih =>
    obtain ⟨i,hi,hni,he⟩ := h.remove (List.mem_cons_self ..)
    rw [List.erase_cons_head] at he
    obtain ⟨z,hz,hv,hl⟩ := ih he
    refine ⟨i::z,List.nodup_cons.mpr ⟨fun hm => (mem_erase.mp (hv i hm)).1 rfl,hz⟩,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi
      exact (mem_erase.mp (hv j hj)).2
    rw [List.map_cons,hni,hl]

theorem ordering {l : List ℕ} (h : FitsList n S l) :
    ∃ e : Fin l.length ≃ ↥S, ∀ i, n (e i) = l.get i := by
  obtain ⟨z,hz,hv,rfl⟩ := enumerate h
  let g (i : Fin (z.map n).length) : S :=
    ⟨z.get (Fin.cast (List.length_map ..) i),hv _ (List.get_mem ..)⟩
  have hi : Function.Injective g := by
    intro i j he
    have he' : z.get (Fin.cast (List.length_map ..) i) =
        z.get (Fin.cast (List.length_map ..) j) := congrArg Subtype.val he
    have hh := (List.Nodup.get_inj_iff hz).mp he'
    have hv' := congrArg Fin.val hh
    exact Fin.ext hv'
  have hc : Function.Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hi,by rw [Fintype.card_fin,Fintype.card_coe,h.card]⟩
  refine ⟨Equiv.ofBijective g hc,?_⟩
  intro i
  change n (z.get (Fin.cast (List.length_map ..) i)) = _
  simp

theorem enumerate_coords (l : List ℕ) (o : FitsList n S l)
    (p : Full n) {π : Fin h → Fin l.length} (hb : balanced l.get π = true) :
    ∃ e : Fin h ≃ Coord p S, ∀ u v, (e u).1 = (e v).1 → π u = π v := by
  obtain ⟨g,hg⟩ := ordering o
  let f (j : Fin h) : S := g (π j)
  have he (i : S) :
      Fintype.card {j // f j = i} = Fintype.card {j : Fin (n i) // j ≠ p i} := by
    obtain ⟨i,rfl⟩ := g.surjective i
    simp only [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin,hg]
    have hl := List.all_eq_true.mp hb i (List.mem_finRange _)
    rw [beq_iff_eq] at hl
    rw [Fintype.card_subtype,← List.toFinset_finRange h,
      List.filter_toFinset,List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    simpa only [f,g.injective.eq_iff] using hl
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun i => Fintype.equivOfCardEq (he i)),
      fun _ _ h => g.injective h⟩

theorem realize_row {a : ℕ} {π : Fin h → Fin a}
    {e : Fin h ≃ Coord p S} (he : ∀ u v, (e u).1 = (e v).1 → π u = π v)
    {s : List (Fin h)} (hs : (s.map π).Nodup) :
    ∃ q, mask p S q = s.toFinset.map e.toEmbedding := by
  apply cell
  intro u hu v hv he'
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
  exact congrArg e (List.inj_on_of_nodup_map hs (List.mem_toFinset.mp hi)
    (List.mem_toFinset.mp hj) (he i j he'))

end RankCompetition.TR05.Radix.Doubles
