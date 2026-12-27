module

public import LogRank.Patch
public import LogRank.StripLibrary
public import LogRank.CriterionHalf

/-!
A second route to the same communication problem. At a fixed rank cap
it suffices to control the complexity on a product of two low-degree
polynomial supports in each nonempty subtable. No lower bound on their
sizes is assumed.
-/

@[expose] public section
set_option autoImplicit false

namespace LogRank

variable {X Y : Type} {d s k h R : ℕ}

def PatchRule (R d s k : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), (bitMatrix f).rank ≤ R → Patch f d s k

theorem PatchRule.library [Fintype X] [Fintype Y] (hp : PatchRule R d s k)
    {f : X → Y → Bool} (hr : (bitMatrix f).rank ≤ R) :
    StripLibrary f (((bitMatrix f).rank+s)/2) (k * (R+1)^d) := by
  have hb (S : Finset X) (T : Finset Y) (hs : S.Nonempty) (ht : T.Nonempty) :
      Patch (block f S T) d s k := by
    let _ := hs.to_subtype
    let _ := ht.to_subtype
    exact hp _ _ _ ((rank_pullInputs f (Subtype.val : ↥S → X) (Subtype.val : ↥T → Y)).trans hr)
  have bounds {U V : Type} [Fintype U] [Fintype V] (g : U → V → Bool)
      (hg : (bitMatrix g).rank ≤ R) :
      k * (features g d).rank ≤ k * (R+1)^d :=
    Nat.mul_le_mul_left k ((features_rank g d).trans
      (Nat.pow_le_pow_left (Nat.succ_le_succ hg) _))
  rcases detectable_of_patches hb with hl | hr'
  · exact Or.inl (hl.full.mono (bounds f hr))
  · exact Or.inr (hr'.full.mono (bounds (Function.swap f) ((swap_rank f).trans_le hr)))

theorem PatchRule.direction [Fintype X] [Fintype Y] (hp : PatchRule R d s (2^h))
    {f : X → Y → Bool} (hr : (bitMatrix f).rank ≤ R) :
    Direction f (((bitMatrix f).rank+s)/2) (2 ^ (h + height R * d)) := by
  apply StripLibrary.direction _ (Nat.two_pow_pos _)
  apply (hp.library hr).mono le_rfl
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lt_two_height R) _)

theorem PatchRule.half (hp : PatchRule R d 1 (2^h)) :
    HalfRule R (h + height R * d) :=
  fun _ _ _ _ _ hr => hp.direction hr

def PolyPatch : Prop :=
  ∃ A p : ℕ, ∀ R, PatchRule R (A * height R ^ p) 1 (2 ^ (A * height R ^ p))

theorem Tiles.mono {f : X → Y → Bool} {U V} {k' : ℕ} (ht : Tiles f U V s k)
    (hk : k ≤ k') : Tiles f U V s k' := by
  obtain ⟨I, inst, hi, h⟩ := ht
  exact ⟨I, inst, hi.trans hk, h⟩

theorem Patch.mono [Fintype X] [Fintype Y] {f : X → Y → Bool} {k' : ℕ}
    (ht : Patch f d s k) (hk : k ≤ k') : Patch f d s k' := by
  obtain ⟨U, V, hu, hv, he⟩ := ht
  exact ⟨U, V, hu, hv, he.mono hk⟩

theorem claim_iff_patch : Claim ↔ PolyPatch := by
  constructor
  · intro hc
    obtain ⟨A, p, h⟩ := claim_iff_covers.mp hc
    refine ⟨A+1, p, fun R X Y _ _ _ _ f hf => ?_⟩
    apply (patch_of_covers (h X Y f false) (h X Y f true) _).mono
    rw [← mul_two, ← pow_succ, Nat.add_mul, one_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (height_mono hf) p))
        (one_le_pow₀ (height_pos R)))
  · rintro ⟨A, p, h⟩
    apply PolyHalf.claim
    refine ⟨A+A, p+1, fun R X Y _ _ f hf => ?_⟩
    apply ((h R).half _ _ f hf).mono le_rfl
    apply Nat.pow_le_pow_right (by decide)
    have h1 : 1 ≤ height R := height_pos R
    calc
      _ ≤ A * height R ^ p * height R + height R * (A * height R ^ p) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ h1) le_rfl
      _ = _ := by ring

/-- A stronger sufficient condition involving no covering numbers at
all. The nonzero sets may be as small as singletons. -/
def SinglePatch : Prop :=
  ∃ A p : ℕ, ∀ R, PatchRule R (A * height R ^ p) 1 1

theorem SinglePatch.claim (h : SinglePatch) : Claim := by
  obtain ⟨A,p,h⟩ := h
  apply claim_iff_patch.mpr
  exact ⟨A,p,fun R X Y _ _ _ _ f hf => (h R X Y f hf).mono (Nat.two_pow_pos _)⟩

end LogRank
