module

public import TensorFrontiers.Exact.Remainder

/-! An explicit recurrence for sign guards. The union over legal
pivots removes all ordering choices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.RealProjection Polynomial Set Filter Topology
open scoped Polynomial Classical

namespace TensorFrontiers.Exact

variable {R : Type*} [CommRing R]

def next (S : Finset R[X]) (p : R[X]) := pad (reduced p (S.erase p))

def sweep (d : ℕ) (lower : Finset R[X] → Finset R) : ℕ → Finset R[X] → Finset R
  | 0, S => lower S
  | k+1, S =>
    if layer S d = ∅ then lower S
    else heads S ∪ (layer S d).biUnion (fun p => sweep d lower k (next S p))

def layers : ℕ → Finset R[X] → Finset R
  | 0, S => S.image (fun p => p.coeff 0)
  | d+1, S => sweep (d+1) (layers d) (layer S (d+1)).card S

def projectOut (B : Finset R[X]) : Finset R := layers (B.sup natDegree) (pad B)

variable {S : Finset R[X]} {p : R[X]} {d k : ℕ}

theorem next_bound (hb : Below S p.natDegree) (hp : 0 < p.natDegree) :
    Below (next S p) p.natDegree ∧
    layer (next S p) p.natDegree ⊆ layer (S.erase p) p.natDegree := by
  have h₀ : Below (S.erase p) p.natDegree :=
    fun _ h => hb _ (Finset.mem_erase.mp h).2
  have h₁ : Below (reduced p (S.erase p)) p.natDegree := by
    intro u hu
    exact (reduced_mem hp h₀ hu).elim (h₀ u) LT.lt.le
  refine ⟨h₁.pad, (pad_layer h₁ hp).trans ?_⟩
  intro u hu
  obtain ⟨h, e⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨(reduced_mem hp h₀ h).resolve_right (not_lt.mpr e.ge), e⟩

theorem next_drop (hb : Below S p.natDegree) (hs : p ∈ S) (hp : 0 < p.natDegree) :
    (layer (next S p) p.natDegree).card < (layer S p.natDegree).card := by
  have ht := (next_bound hb hp).2
  apply Finset.card_lt_card
  refine ⟨ht.trans (Finset.filter_subset_filter _ (Finset.erase_subset _ _)),fun c => ?_⟩
  have hx := ht (c (Finset.mem_filter.mpr ⟨hs,rfl⟩))
  exact Finset.notMem_erase _ _ (Finset.mem_filter.mp hx).1

theorem Guards.mono {A A' : Finset R} {B B' : Finset R[X]} (h : Guards A B)
    (ha : A ⊆ A') (hb : B' ⊆ B) : Guards A' B' := by
  intro x y he a
  obtain ⟨b, h'⟩ := h x y (he.mono ha) a
  exact ⟨b, h'.mono hb⟩

theorem below_of_empty (hb : Below S (d+1)) (he : layer S (d+1) = ∅) :
    Below S d := by
  intro p hp
  refine Nat.le_of_lt_succ ((hb _ hp).lt_of_ne ?_)
  intro h
  have ht : p ∈ layer S (d+1) := Finset.mem_filter.mpr ⟨hp,h⟩
  rw [he] at ht
  exact Finset.notMem_empty p ht

theorem sweep_spec {lower : Finset R[X] → Finset R}
    (hl : ∀ T, Full T → Below T d → Guards (lower T) T)
    (hf : Full S) (hb : Below S (d+1)) (hk : (layer S (d+1)).card ≤ k) :
    Guards (sweep (d+1) lower k S) S := by
  induction k generalizing S with
  | zero =>
    exact hl S hf (below_of_empty hb (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)))
  | succ k ih =>
    rw [sweep]
    split
    · exact hl S hf (below_of_empty hb (by assumption))
    rename_i he
    obtain ⟨p, htop⟩ := Finset.ne_empty_iff_nonempty.mp he
    obtain ⟨hp, hdeg⟩ := Finset.mem_filter.mp htop
    have high : Below S p.natDegree := hdeg.symm ▸ hb
    have pos : 0 < p.natDegree := hdeg.symm ▸ Nat.succ_pos _
    have h₁ := (next_bound high pos).1
    have h₂ := next_drop high hp pos
    rw [hdeg] at h₁ h₂
    have hn := ih (S := next S p) (pad_full _) h₁ (by omega)
    have hder : derivative p ∈ S.erase p := Finset.mem_erase.mpr
      ⟨fun eq => (natDegree_derivative_lt pos.ne').ne (congrArg natDegree eq), hf p hp⟩
    have hstep := restore pos (full_erase hf high pos) hder
      (hn.mono (Finset.Subset.refl _) (subset_pad _))
    rw [Finset.insert_erase hp] at hstep
    apply hstep.mono _ (Finset.Subset.refl _)
    intro u hu
    rcases Finset.mem_union.mp hu with h | h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, htop, h⟩)
    exact Finset.mem_union_left _ h

theorem layers_spec (hf : Full S) (hb : Below S d) : Guards (layers d S) S := by
  induction d generalizing S with
  | zero =>
    intro x y hh a
    refine ⟨a, fun q hq => ?_⟩
    have hq' := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hb q hq))
    rw [value, value, hq', Polynomial.map_C, Polynomial.map_C, eval_C, eval_C]
    exact hh _ (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  | succ d ih =>
    rw [layers]
    exact sweep_spec (fun _ => ih) hf hb le_rfl

theorem projectOut_spec (B : Finset R[X]) : Guards (projectOut B) B := by
  have hb : Below B (B.sup natDegree) := fun q hq => Finset.le_sup hq
  exact (layers_spec (pad_full B) hb.pad).mono (Finset.Subset.refl _) (subset_pad _)

end TensorFrontiers.Exact
