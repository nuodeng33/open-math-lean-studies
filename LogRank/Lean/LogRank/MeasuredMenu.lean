module

public import LogRank.MeasuredEquations

/-!
Rank savings from the dimension of the measured powers on a subset.
Spanning coordinates and measured directions are always taken on
the original domain. Their ranks may fall on the subset.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open ProductGrowth Matrix Finset Sparse Measurement

variable {X Y : Type} [Fintype X] {f : X → Y → Bool} {U P : Space X} {r g k n : ℕ}

omit [Fintype X] in
theorem Library.merge {I : Type} [Fintype I] {P : Finset X → Prop} {S : Finset X}
    (T : I → Finset X) (hc : ∀ x ∈ S, ∃ i, x ∈ T i)
    (hl : ∀ i, Library P (T i) k) : Library P S (Fintype.card I * k) := by
  classical
  choose A hn hp ha using hl
  refine ⟨univ.biUnion A,(card_biUnion_le_card_mul _ _ _ (fun i _ => hn i)).trans
    (by rw [card_univ]),?_,?_⟩
  · intro s hs
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hs
    exact hp i s hi
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  obtain ⟨s,hs,hx⟩ := ha i x hi
  exact ⟨s,mem_biUnion.mpr ⟨i,mem_univ _,hs⟩,hx⟩

theorem measured_menu (hg : 0 < g) (c : Fin r → Y)
    (hc : Submodule.span ℝ (Set.range ((bitMatrix f).col ∘ c)) = columns f)
    (hU : U ≤ columns f) (hu : U ≤ P) (h₁ : 1 ≤ P)
    (hsave : r+g ≤ g*dim U) (S : Finset X)
    (hk : dim ((pull (Subtype.val : ↥S → X) P)^(kernelPower r g k * (r*2))) < 2^k) :
    Library (Thin f (retain (2*g) r)) S ((dim U+1)*2^k) := by
  classical
  obtain ⟨A,hA,ha⟩ := measurements c hc hU
  let v := fun x => rowCode f c x ᵥ* A
  let T := fun p => S.filter (fun x => chart p (v x))
  have hT (x) (hx : x ∈ S) : ∃ p, x ∈ T p := by
    obtain ⟨p,hp⟩ := chart_exists (v x)
    exact ⟨p,mem_filter.mpr ⟨hx,hp⟩⟩
  have hlib (p : Option (Fin (Module.finrank ℝ U))) :
      Library (Thin f (retain (2*g) r)) (T p) (2^k) := by
    let l : ↥(T p) → X := Subtype.val
    let j : ↥(T p) → ↥S := fun t => ⟨t.val,(mem_filter.mp t.property).1⟩
    let B (z : ↥(T p)) := equations A p (v z.val)
    have hz (z : ↥(T p)) : chart p (v z.val) := (mem_filter.mp z.property).2
    have hh : 1 ≤ pull l P := (pull_one l).ge.trans (pull_le h₁)
    have he : dim ((pull l P)^(kernelPower r g k * (r*2))) < 2^k := by
      have hx : pull l P = pull j (pull (Subtype.val : ↥S → X) P) :=
        (pull_comp (Subtype.val : ↥S → X) j P).symm
      rw [hx,← pull_pow]
      exact (dim_pull _ _).trans_lt hk
    apply power_kernel_menu hg c hc B hh _ he _ _ (fun x hx =>
      ⟨⟨x,hx⟩,equations_hit A (hz ⟨x,hx⟩)⟩)
    · intro i b
      exact ⟨_,equations_mem A p (fun i => hu (ha i)) h₁ i b,rfl⟩
    intro z
    have hb : r+g ≤ g*((B z).rank+1) :=
      hsave.trans (Nat.mul_le_mul_left g (hA.trans (equations_rank A (hz z))))
    rw [Nat.mul_succ] at hb
    omega
  have hm := Library.merge T hT hlib
  rw [Fintype.card_option,Fintype.card_fin] at hm
  exact hm

end LogRank
