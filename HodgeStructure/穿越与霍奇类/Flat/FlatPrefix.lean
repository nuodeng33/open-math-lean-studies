import FlatRepair

/-! All requests can be repaired using a single continuation of a prescribed prefix. -/
open PowerSeries Finset SpectralMenu
open scoped Classical PowerSeries.WithPiTopology
noncomputable section
namespace FlatMotion

variable {M N L e u : ℕ}
abbrev Run (e : ℕ) := {p : Germ // Starts p e}

def slower (he : 0 < e) (a : ℂ) : Run e := by
  let p : Germ := ⟨(X^e,C a * X^e), by simp [zero_pow he.ne'],
    by simp [zero_pow he.ne'], Or.inl (pow_ne_zero e X_ne_zero)⟩
  refine ⟨p, ?_, Or.inl ?_⟩
  · intro m hm
    change coeff m (X^e : R) = 0 ∧ coeff m (C a * X^e) = 0
    simp [coeff_C_mul, coeff_X_pow, hm.ne]
  · change coeff e (X^e : R) ≠ 0
    simp [coeff_X_pow]

variable (F : Fin M → Finset (Fin N)) (b : ℕ)

/-- One choice of continuation works for all the conditions that pass. -/
theorem simultaneous (hu : 0 < u) (p : Run e) :
    ∃ q : Germ, agrees p.val q (e+u) ∧ ∀ i, deeper F b p.val e u i ↔ fixed F b q i := by
  let A := univ.filter (deeper F b p.val e u)
  obtain ⟨q,hq,h⟩ := (repair F b p.property hu A).mp
    (fun i hi => (mem_filter.mp hi).2)
  refine ⟨q,hq,fun i => ⟨fun hi => h i (mem_filter.mpr ⟨mem_univ _,hi⟩),?_⟩⟩
  intro hi
  have h' : ∀ d ∈ ({i} : Finset (Fin N)), test F b q d = 0 := by
    intro d hd
    rw [mem_singleton.mp hd]
    exact hi
  exact (repair F b p.property hu {i}).mpr ⟨q,hq,h'⟩ i (mem_singleton_self _)

variable (A : Fin L → Finset (Fin N))

def holds (u : ℕ) (p : Run e) (j : Fin L) : Prop :=
  ∀ i ∈ A j, deeper F b p.val e u i

theorem test_cont (i : Fin N) : Continuous (fun p : Germ => test F b p i) := by
  unfold test eqn
  exact (continuous_finsetProd _ (fun j _ => continuous_subtypeVal.snd.sub
    (continuous_const.mul continuous_subtypeVal.fst))).pow _

theorem holds_closed (u : ℕ) (j : Fin L) : IsClosed {p : Run e | holds F b A u p j} := by
  have h : {p : Run e | holds F b A u p j} =
      ⋂ i, ⋂ (_ : i ∈ A j), ⋂ m, ⋂ (_ : m < (b+1)*((muls F i).card*e+u)),
      {p : Run e | coeff m (test F b p.val i) = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, holds, deeper, nat_le_order_iff]
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_iInter fun m => isClosed_iInter fun _ =>
      isClosed_eq ((PowerSeries.WithPiTopology.continuous_coeff ℂ m).comp
        ((test_cont F b i).comp continuous_subtypeVal)) continuous_const

theorem same_menu (hM : 0 < M) (he : 0 < e) (hu : 0 < u) (j : ℕ) :
    Covers (holds (e := e) F b A u) j ↔ Covers (meets F b A) j := by
  constructor
  · rintro ⟨T,ht,hc,h⟩
    choose g hg using simultaneous (e := e) F b hu
    refine ⟨T.image g, ht.image _, card_image_le.trans hc, fun d => ?_⟩
    obtain ⟨p,hp,hh⟩ := h d
    exact ⟨g p,mem_image_of_mem _ hp, fun i hi => ((hg p).2 i).mp (hh i hi)⟩
  · rw [menu F b A hM]
    rintro ⟨T,ht,hc,h⟩
    let k := fun j : Fin M => slower he (slope j)
    refine ⟨T.image k,ht.image _,card_image_le.trans hc,fun d => ?_⟩
    obtain ⟨j,hj,hh⟩ := h d
    refine ⟨k j,mem_image_of_mem _ hj,fun i hi => ?_⟩
    have hv : fixed F b (k j).val i :=
      (fixed_iff _ _ _ _).mpr ⟨j,hh hi,sub_self _⟩
    unfold deeper
    rw [show test F b (k j).val i = 0 from hv,order_zero]
    exact le_top

end FlatMotion
end