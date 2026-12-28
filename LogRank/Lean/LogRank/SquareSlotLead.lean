module

public import LogRank.SquareSlotPlacement

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I : Type} [Fintype I] {s : ℕ}

def place (U : Tape I s → ℝ) (e : Fin s ⊕ Fin s ≃ Fin (s+s)) (x : Tape I (s+s)) :=
  splitProduct U (x ∘ e)

theorem place_pair {U : Tape I s → ℝ} (hU : Invariant U)
    (e g : Fin s ⊕ Fin s ≃ Fin (s+s)) :
    0 ≤ place U e ⬝ᵥ place U g := by
  refine (split_positive hU (g.trans e.symm)).trans_eq ?_
  symm
  rw [dotProduct]
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl I)) _ _ fun x => ?_
  change splitProduct U (x ∘ e) * splitProduct U (x ∘ g) =
    splitProduct U (x ∘ e) * splitProduct U ((x ∘ e) ∘ (g.trans e.symm))
  have h : (x ∘ e) ∘ (g.trans e.symm) = x ∘ g := by
    ext j
    simp
  rw [h]

theorem place_en (U : Tape I s → ℝ) (e : Fin s ⊕ Fin s ≃ Fin (s+s)) :
    en (place U e) = (en U)^2 := by
  rw [← en_vec_equiv (blend (I := I) e)]
  have h : (fun q => place U e (blend e q)) = Moment.tens U U := by
    funext q
    have hl : blend e q ∘ e ∘ Sum.inl = q.1 := funext fun i => blend_left e q.1 q.2 i
    have hr : blend e q ∘ e ∘ Sum.inr = q.2 := funext fun i => blend_right e q.1 q.2 i
    change U (blend e q ∘ e ∘ Sum.inl) * U (blend e q ∘ e ∘ Sum.inr) = _
    rw [hl,hr]
    rfl
  rw [h,en_pair,sq]

variable {Z : Type} [Fintype Z] {d : ℕ}

def top (s : ℕ) := (univ : Finset (Pattern (s+s))).filter fun p => p.l = s ∧ p.r = s

theorem Pattern.exists_len (a b : ℕ) : ∃ p : Pattern (a+b), p.l = a ∧ p.r = b := by
  induction b with
  | zero =>
    induction a with
    | zero => exact ⟨.nil,rfl,rfl⟩
    | succ a ih =>
      obtain ⟨p,hl,hr⟩ := ih
      exact ⟨p.left,congrArg Nat.succ hl,hr⟩
  | succ b ih =>
    obtain ⟨p,hl,hr⟩ := ih
    exact ⟨p.right,hl,congrArg Nat.succ hr⟩

theorem raw_top (H : Op Z d) (f : Key Z d → ℝ)
    {p : Pattern (s+s)} (hp : p ∈ top s) :
    ∃ e : Fin s ⊕ Fin s ≃ Fin (s+s), raw H p f f = place (read H f s) e := by
  obtain ⟨hl,hr⟩ := (mem_filter.mp hp).2
  have ht := p.unshared (by rw [hl,hr]) H
  rw [hl,hr] at ht
  obtain ⟨e,he⟩ := ht
  exact ⟨e,funext (he f f)⟩

/-- The balanced assignments give a sum of pairwise nonnegative pairings.
The contribution of even one assignment gives a uniform lower estimate. -/
theorem lead_lower (H : Op Z d) (f : Key Z d → ℝ) (s : ℕ) :
    en (read H f s)^2 ≤ en (fun y => ∑ p ∈ top s, raw H p f f y) := by
  let u := read H f s
  let z := fun y => ∑ p ∈ top s, raw H p f f y
  obtain ⟨p,hp⟩ := Pattern.exists_len s s
  have hpt : p ∈ top s := mem_filter.mpr ⟨mem_univ _,hp⟩
  obtain ⟨e,he⟩ := raw_top H f hpt
  have hq (q) (hq : q ∈ top s) : 0 ≤ place u e ⬝ᵥ raw H q f f := by
    obtain ⟨g,hg⟩ := raw_top H f hq
    rw [hg]
    exact place_pair (read_inv H f s) _ _
  have hc : en (place u e) ≤ place u e ⬝ᵥ z := by
    have hv := single_le_sum hq hpt
    rw [he] at hv
    refine hv.trans_eq ?_
    simp only [z,dotProduct,mul_sum]
    rw [sum_comm]
  have ha := en_nn (place u e-z)
  rw [en_sub] at ha
  change en u ^ 2 ≤ en z
  rw [← place_en u e]
  linarith

end LogRank.Square
