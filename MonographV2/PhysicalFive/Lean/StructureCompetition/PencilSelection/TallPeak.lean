module

public import StructureCompetition.PencilSelection.GateCleaning

/-!
# The first occurrence of a doubled top degree

SEVEN-FLAG.md §1. If all degrees in the final space are at
most a or equal to 2a, consider the earliest product outside
the lower strip. At that actual gate both inputs have degree a.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def TwoLevels (V : Reg) (a : ℕ) : Prop :=
  ∀ p ∈ V, p.natDegree ≤ a ∨ p.natDegree = 2*a

def Tall (D : Finset ℕ) (a : ℕ) : Prop :=
  2*a ∈ D ∧ ∀ i ∈ D, i ≤ a ∨ i = 2*a

variable {U V : Reg} {D : Finset ℕ} {e : ℕ → ℝ[X]} {p q : ℝ[X]} {a n : ℕ}

theorem GateRows.two_levels (h : GateRows V D e) (ht : Tall D a) : TwoLevels V a := by
  intro p hp
  by_cases hn : p=0
  · exact Or.inl (by simp [hn])
  exact ht.2 _ (h.shape p hp hn)

theorem TwoLevels.lower (h : TwoLevels V a) (hp : p ∈ V)
    (hd : p.natDegree < 2*a) : p.natDegree ≤ a := (h p hp).resolve_right hd.ne

theorem first_peak (hv : Program initial n V) (ha : 0 < a) (h : TwoLevels V a)
    (hn : ¬bounded V a) :
    ∃ U : Reg, ∃ k, Program initial k U ∧ U ≤ V ∧ PencilSelection.bounded U a ∧
      ∃ p ∈ U, ∃ q ∈ U, p.natDegree = a ∧ q.natDegree = a ∧ p*q ∈ V := by
  induction hv with
  | start => exact (hn (bounded_mono bounded_initial ha)).elim
  | @gate k S p q ht hp hq ih =>
    by_cases hb : bounded S a
    · have hd := (h (p*q) (new_mem _ _)).resolve_left
        (fun he => hn (bounded_augment hb he))
      have hs := product_natDegree (p := p) (q := q) (by omega)
      have h₁ := hb _ hp
      have h₂ := hb _ hq
      exact ⟨S,k,ht,le_sup_left,hb,p,hp,q,hq,by omega,by omega,new_mem _ _⟩
    obtain ⟨W,j,hW,hi,hb',x,hx,y,hy,h₁,h₂,hm⟩ :=
      ih (fun z hz => h z (old_mem hz)) hb
    exact ⟨W,j,hW,hi.trans le_sup_left,hb',x,hx,y,hy,h₁,h₂,old_mem hm⟩

theorem peak_witness (hv : Program initial n V) (ha : 0 < a) (h : TwoLevels V a)
    (hn : ¬bounded V a) :
    ∃ U : Reg, ∃ k, Program initial k U ∧ U ≤ V ∧ PencilSelection.bounded U a ∧
      ∃ p ∈ U, ∃ q ∈ U, p.Monic ∧ q.Monic ∧ p.natDegree = a ∧ q.natDegree = a ∧
        p*q ∈ V := by
  obtain ⟨U,k,hk,hi,hb,p,hp,q,hq,hd,he,hm⟩ := first_peak hv ha h hn
  obtain ⟨h₁,h₂⟩ := monicAt_row hd ha
  obtain ⟨h₃,h₄⟩ := monicAt_row he ha
  refine ⟨U,k,hk,hi,hb,monicAt a p,mul_C_mem _ hp,monicAt a q,mul_C_mem _ hq,
    h₁,h₃,h₂,h₄,?_⟩
  rw [← monicAt_split hd he]
  exact mul_C_mem _ hm

theorem GateRows.peak (h : GateRows V D e) (hv : Program initial n V)
    (ht : Tall D a) (ha : 0 < a) :
    ∃ U : Reg, ∃ k, Program initial k U ∧ U ≤ V ∧ PencilSelection.bounded U a ∧
      ∃ p ∈ U, ∃ q ∈ U, p.Monic ∧ q.Monic ∧ p.natDegree = a ∧ q.natDegree = a ∧
        p*q ∈ V := by
  apply peak_witness hv ha (h.two_levels ht)
  intro hn
  have hd := hn _ (h.stored _ ht.1)
  rw [h.degree ht.1] at hd
  omega

end
end StructureCompetition.PencilSelection
