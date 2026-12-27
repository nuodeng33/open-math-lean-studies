module

public import LogRank.GridSampling

/-! The two-color maximizing problem without the stability penalty.
Either it produces a sparse patch or both colors pass the sampling test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

theorem dense_of_best (hR : 0 < R)
    (h : Optimum f b (floorRate R) (16*n) 0 0 univ univ)
    (he : 2*floorRate R ≤ rate f b univ univ) (c : Bool) :
    DenseErrors f c (2*R) n := by
  intro A B ha hb hsmall
  have hh := h.err A B c ha hb
  have hm : 0 < floorRate R := by unfold floorRate; positivity
  have hs : rate f c A B ≤ floorRate R := by
    unfold floorRate
    push_cast at hsmall
    rw [show 4*(R:ℝ) = 2*(2*(R:ℝ)) by ring]
    exact hsmall
  rw [max_eq_left hs] at hh
  have ht : vol A B * (2:ℝ)^(16*n) ≤ vol (univ : Finset X) (univ : Finset Y) := by
    apply le_of_mul_le_mul_right _ (pow_pos hm (16*n))
    apply le_trans _ hh
    rw [mul_assoc,← mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (he.trans (le_max_right _ _)) _) (vol_pos ha hb).le
  have hpow : (scale n)⁻¹^4 = ((2:ℝ)^(16*n))⁻¹ := by
    rw [scale,inv_pow,← pow_mul,show 4*n*4 = 16*n by ring]
  unfold vol at ht
  rw [card_univ,card_univ] at ht
  rw [frac,frac,hpow,div_mul_div_comm,div_le_iff₀ (by positivity),inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  exact ht

def Ramsey (f : X → Y → Bool) (R n : ℕ) : Prop :=
  ∀ (l : Fin (2^n) → X) (r : Fin (2^n) → Y),
    HasSquare (fun i j => f (l i) (r j)) (side (2*R) n)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem Ramsey.pull {I J : Type} (h : Ramsey f R n) (l : I → X) (r : J → Y) :
    Ramsey (fun i j => f (l i) (r j)) R n :=
  fun u v => h (l ∘ u) (r ∘ v)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem Ramsey.swap (h : Ramsey f R n) : Ramsey (Function.swap f) R n := by
  intro l r
  obtain ⟨b,u,v,he⟩ := h r l
  exact ⟨b,v,u,fun i j => he j i⟩

def price (R n : ℕ) := (2+height R)*(16*n)

theorem Ramsey.patch (e : Ramsey f R n) (hR : 0 < R) (hn : 0 < n)
    (hf : (bitMatrix f).rank ≤ R) : SignTest.Patch f R (price R n) := by
  have hε : 0 < floorRate R := by unfold floorRate; positivity
  obtain ⟨S,T,b,hs,ht,hm⟩ := maximize f hε (16*n) 0 0
  let _ := hs.to_subtype
  let _ := ht.to_subtype
  have ha := hm.large hs ht hR hf
  refine ⟨S,T,b,by simpa [loss,price] using ha,?_⟩
  have he : rate f b S T ≤ 2*floorRate R := by
    by_contra! h
    rw [← full_rate] at h
    obtain ⟨l,r,hu⟩ := sample (dense_of_best hR hm.inner h.le) (by omega) hn
    exact hu (e.pull (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y) l r)
  have hx := to_sparse hR hs ht he
  rw [SparsePhase.SparseAt,SparsePhase.count_inside,Fintype.card_coe,Fintype.card_coe] at hx
  exact (Nat.mul_le_mul_right _ (by omega : R ≤ 2*R)).trans hx

end LogRank.Grid
