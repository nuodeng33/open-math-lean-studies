module

public import LogRank.TubeRank
public import LogRank.EnergyBasis
public import LogRank.StripLibrary
public import LogRank.RealMenuRows
public import LogRank.StableSelection

/-!
A global low-rank approximation on just a family of spanning columns,
with a uniform Euclidean rather than entrywise error. The rank estimate
is exact and measured against every original column.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank
open Finset

variable {X Y : Type} {r b q : ℕ}

def tubeBound (r q b : ℕ) :=
  256*b*(q*(height r+4)/3)+16*b*(r/(256*b)+1)

theorem tube_extract [Fintype X] (M L : Matrix X (Fin r) ℝ)
    (hm : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hb : 0 < b) (hr : L.rank ≤ q)
    (he : ∀ x, ∑ i, (M x i - L x i)^2 ≤ (b:ℝ)) :
    ∃ U : Finset X, Fintype.card X ≤ 2^(256*b)*U.card ∧
      (M.submatrix (Subtype.val : ↥U → X) id).rank ≤ tubeBound r q b := by
  apply tube_partition (p := q*(height r+4)/3) M (M-L) hb he
  intro U J hj
  let u := (Subtype.val : ↥U → X)
  let j := (Subtype.val : ↥J → Fin r)
  have hY : Fintype.card ↥J ≤ r := by
    rw [Fintype.card_coe]
    exact J.card_le_univ.trans_eq (Fintype.card_fin _)
  have hl := (L.rank_submatrix_le u j).trans hr
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 3), mul_comm]
  apply small_tube_rank hY (fun x i => hm (u x) (j i)) hl
  intro x
  have hk := hj x.val x.property
  rw [← Finset.sum_attach J] at hk
  exact hk

/-- A spanning list of r columns and a rank-q fit on those
coordinates. Repetitions are permitted. -/
def EuclideanFit (f : X → Y → Bool) (r q b : ℕ) : Prop :=
  ∃ (c : Fin r → Y) (L : Matrix X (Fin r) ℝ),
    Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) =
      Submodule.span ℝ (Set.range (bitMatrix f).col) ∧
    L.rank ≤ q ∧ ∀ x, ∑ i, (bitMatrix f x (c i) - L x i)^2 ≤ (b:ℝ)

theorem EuclideanFit.restrict {Z : Type} {f : X → Y → Bool} (hf : EuclideanFit f r q b)
    (l : Z → X) : EuclideanFit (fun z => f (l z)) r q b := by
  obtain ⟨c,L,hc,hl,he⟩ := hf
  refine ⟨c,L.submatrix l id,?_,(L.rank_submatrix_le l id).trans hl,fun z => he (l z)⟩
  have h := congrArg (Submodule.map (LinearMap.funLeft ℝ ℝ l)) hc
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_span, ← Set.range_comp] at h
  exact h

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

omit [Fintype Y] in
theorem EuclideanFit.extract (hf : EuclideanFit f r q b) (hb : 0 < b) :
    ∃ U : Finset X, Fintype.card X ≤ 2^(256*b)*U.card ∧
      Thin f (tubeBound r q b) U := by
  obtain ⟨c,L,hc,hl,he⟩ := hf
  obtain ⟨U,hu,hr⟩ := tube_extract ((bitMatrix f).submatrix id c) L
    (fun x j => RealMenu.binary f x (c j)) hb hl he
  refine ⟨U,hu,?_⟩
  change ((bitMatrix f).submatrix (Subtype.val : ↥U → X) id).rank ≤ _
  rw [Energy.basis_rank (bitMatrix f) c hc]
  exact hr

omit [Fintype X] in
theorem EuclideanFit.extracts (hf : EuclideanFit f r q b) (hb : 0 < b) :
    Extracts (Thin f (tubeBound r q b)) (2^(256*b)) := by
  intro S
  obtain ⟨U,hu,hr⟩ := (hf.restrict (Subtype.val : ↥S → X)).extract hb
  refine ⟨ambient U,?_,?_,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_ambient.mp hx
    exact a.property
  · simpa only [stable_ambient_card,Fintype.card_coe] using hu
  · let l (x : ↥(ambient U)) : ↥U :=
      ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
    have e (x : ↥(ambient U)) : (l x).val.val = x.val :=
      (mem_ambient.mp x.property).choose_spec.2
    have h := rank_pullInputs (strip (fun z : ↥S => f z.val) U) l id
    simp only [strip,id_eq,e] at h
    exact h.trans hr

theorem EuclideanFit.library (hf : EuclideanFit f r q b) (hb : 0 < b) :
    Library (Thin f (tubeBound r q b)) univ (2^(256*b)*((bitMatrix f).rank+1)) :=
  (hf.extracts hb).thin_library (Nat.two_pow_pos _)

end LogRank
