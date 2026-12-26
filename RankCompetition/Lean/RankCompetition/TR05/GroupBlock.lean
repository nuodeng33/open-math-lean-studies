module

public import RankCompetition.TR05.GroupChart

/-!
A collection of modes, its free affine coordinates and its monomial
tensor chart. Index types retain the individual multilinear factors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Block

variable {d : ℕ} {n : Fin d → ℕ}

abbrev Full (n : Fin d → ℕ) := ∀ i, Fin (n i)
abbrev Cell (n : Fin d → ℕ) (S : Finset (Fin d)) := ∀ i : S, Fin (n i)
abbrev Coord (p : Full n) (S : Finset (Fin d)) :=
  Σ i : S, {j : Fin (n i) // j ≠ p i}

variable (p : Full n) (S : Finset (Fin d))

def mask (q : Cell n S) : Finset (Coord p S) :=
  univ.filter fun i => q i.1 = i.2.val

@[simp] theorem mem_mask (q : Cell n S) (i : Coord p S) :
    i ∈ mask p S q ↔ q i.1 = i.2.val := by simp [mask]

def origin : Cell n S := fun i => p i
def single (a : Coord p S) : Cell n S := Function.update (origin p S) a.1 a.2.val

theorem changed {q z : Cell n S} (he : mask p S q = mask p S z)
    (i : S) (hi : q i ≠ p i) : q i = z i := by
  let u : Coord p S := ⟨i,q i,hi⟩
  have e : u ∈ mask p S q := (mem_mask ..).mpr rfl
  rw [he] at e
  exact ((mem_mask ..).mp e).symm

theorem inj : Function.Injective (mask p S) := by
  intro q z he
  ext i : 1
  by_cases h : q i = p i
  · by_cases h' : z i = p i
    · exact h.trans h'.symm
    exact (changed _ _ he.symm i h').symm
  exact changed _ _ he i h

theorem mask_single (a : Coord p S) : mask p S (single p S a) = {a} := by
  obtain ⟨i,t⟩ := a
  ext ⟨j,u⟩
  rw [mem_mask,mem_singleton]
  by_cases e : i = j
  · subst j
    simp [single,Subtype.ext_iff,eq_comm]
  · simp [single,origin,Ne.symm e,u.property.symm]

def chart : Chart (Coord p S) (Cell n S) where
  mask := mask p S
  inj := inj p S
  pivot := origin p S
  empty := by
    ext ⟨i,j⟩
    simp [origin,j.property.symm]
  site := single p S
  single := mask_single p S

theorem has_coord (hn : ∀ i, 2 ≤ n i) (hs : S.Nonempty) :
    Nonempty (Coord p S) := by
  obtain ⟨i,hi⟩ := hs
  obtain ⟨j,_,hj⟩ := exists_mem_ne
    (show 1 < (univ : Finset (Fin (n i))).card by simpa using (show 1 < n i from hn i)) (p i)
  exact ⟨⟨⟨i,hi⟩,j,hj⟩⟩

def moved (q : Cell n S) : Finset S := univ.filter fun i => q i ≠ p i

theorem bij (q : Cell n S) :
    Set.BijOn (fun i : Coord p S => i.1) (mask p S q) (moved p S q) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_mask ..).mp hi]; exact i.2.property⟩
  · rintro ⟨i,v⟩ hi ⟨j,w⟩ hj e
    change i = j at e
    subst j
    have h : v.val = w.val := ((mem_mask ..).mp hi).symm.trans ((mem_mask ..).mp hj)
    rw [Subtype.ext h]
  · intro i hi
    refine ⟨⟨i,q i,(mem_filter.mp hi).2⟩,?_,rfl⟩
    exact (mem_mask ..).mpr rfl

theorem quadratic (hn : ∀ i, 2 ≤ n i) (hs : 2 ≤ S.card) :
    ∃ q, ((chart p S).mask q).card = 2 := by
  obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff.mp
    (show 1 < Fintype.card S by simpa using (show 1 < S.card from hs))
  have choose_other (k : S) : ∃ t : Fin (n k), t ≠ p k := by
    obtain ⟨t,_,h⟩ := exists_mem_ne
      (show 1 < (univ : Finset (Fin (n k))).card by simpa using (show 1 < n k from hn k)) (p k)
    exact ⟨t,h⟩
  choose z hz using choose_other
  let q : Cell n S := fun k => if k=i ∨ k=j then z k else p k
  have e : moved p S q = {i,j} := by
    ext k
    simp [moved,q,hz]; tauto
  refine ⟨q,?_⟩
  change (mask p S q).card = 2
  obtain ⟨h₁,h₂,h₃⟩ := bij p S q
  rw [card_nbij _ h₁ h₂ h₃,e,card_pair hij]

theorem val_eq (x : Coord p S → ℝ) (q : Cell n S) :
    (chart p S).val x q =
      ∏ i : S, if h : q i = p i then (1:ℝ) else x ⟨i,q i,h⟩ := by
  let g (i : S) := if h : q i = p i then (1:ℝ) else x ⟨i,q i,h⟩
  have he : ∏ i ∈ moved p S q, g i = ∏ i, g i := by
    apply prod_subset (subset_univ _)
    intro i _ hi
    have h : q i = p i := by simpa [moved] using hi
    simp [g,h]
  change (∏ i ∈ mask p S q, x i) = ∏ i, g i
  rw [← he]
  obtain ⟨h₁,h₂,h₃⟩ := bij p S q
  refine prod_nbij _ (fun i hi => h₁ hi) h₂ h₃ ?_
  · rintro ⟨i,v⟩ hi
    have he : q i = v.val := (mem_mask ..).mp hi
    simp [g,he,v.property]

theorem card_cell (n : Fin d → ℕ) :
    Fintype.card (Cell n S) = ∏ i ∈ S, n i := by
  simp only [Cell,Fintype.card_pi,Fintype.card_fin]
  exact prod_subtype S (fun _ => Iff.rfl) n |>.symm

theorem card_coord :
    Fintype.card (Coord p S) = ∑ i ∈ S, (n i - 1) := by
  unfold Coord
  rw [Fintype.card_sigma]
  simp only [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
  exact (sum_subtype S (fun _ => Iff.rfl) (fun i => n i - 1)).symm

end Block
end RankCompetition.TR05.Group
