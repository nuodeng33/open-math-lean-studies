module

public import LogRank.Tubes
public import LogRank.LocalApprox
public import LogRank.SparseStable

/-!
The local approximation can be made only on spanning coordinates.
The test allows a large Euclidean error if the dimension is small.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y Z : Type} {f : X → Y → Bool} {b q r h a d : ℕ}

theorem tubeBound_half (hb : 0 < b)
    (h : 256*b*(q*(height r+4)+1) ≤ r) :
    tubeBound r q b ≤ r/2 := by
  have hi := Nat.mul_div_le r (256*b)
  have hj := Nat.mul_le_mul_left (256*b) (Nat.mul_div_le (q*(height r+4)) 3)
  rw [mul_add, mul_one] at h
  rw [show 256*b*(3*(q*(height r+4)/3)) =
    3*(256*b*(q*(height r+4)/3)) by ring] at hj
  have hc : 16 * (16*b*(r/(256*b))) ≤ r := by
    convert hi using 1
    ring
  unfold tubeBound
  rw [mul_add (16*b),mul_one]
  omega

variable [Fintype X] [Fintype Y]

/-- A direct cover by real row spaces of dimension at most half the list length.
For a basis, the list length equals the original rank. -/
theorem EuclideanFit.half_library (hf : EuclideanFit f r q b) (hb : 0 < b)
    (hc : 256*b*(q*(height r+4)+1) ≤ r) :
    Library (Thin f (r/2)) Finset.univ (2^(256*b)*((bitMatrix f).rank+1)) :=
  (hf.library hb).weaken (fun _ ht => ht.mono (tubeBound_half hb hc)) le_rfl

theorem EuclideanFit.menu (hf : EuclideanFit f r q b) (hb : 0 < b)
    (hc : 256*b*(q*(height r+4)+1) ≤ r) :
    realMenuError f (r/2) (2^(256*b)*((bitMatrix f).rank+1)) = 0 :=
  (realMenu_zero_iff _ _ (by positivity)).mpr (hf.half_library hb hc)

/-- The ambient r may exceed the rank of a subtable. -/
def LocalTube (f : X → Y → Bool) (D : ℕ) : Prop :=
  let R := (bitMatrix f).rank
  ∃ (S : Finset X) (T : Finset Y) (e q b : ℕ),
    Fintype.card X * Fintype.card Y ≤ S.card*T.card*2^D ∧
    0 < b ∧ b ≤ D ∧ e ≤ R ∧ tubeBound e q b ≤ (R+1)/2 ∧
    EuclideanFit (block f S T) e q b

theorem LocalTube.drop (hf : LocalTube f h) :
    ∃ (A : Finset X) (B : Finset Y),
      Fintype.card X * Fintype.card Y ≤ A.card*B.card*2^(257*h) ∧
      (bitMatrix (block f A B)).rank ≤ ((bitMatrix f).rank+1)/2 := by
  obtain ⟨S,T,e,q,b,hm,hb,hbh,_,hr,ht⟩ := hf
  obtain ⟨A,hA,hh⟩ := ht.extract hb
  rw [Fintype.card_coe] at hA
  refine ⟨ambient A, T, ?_, ?_⟩
  · rw [stable_ambient_card]
    calc
      _ ≤ S.card*T.card*2^h := hm
      _ ≤ 2^(256*b)*A.card*T.card*2^h :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)
      _ = A.card*T.card*2^(256*b+h) := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  · let l (x : ↥(ambient A)) : ↥A :=
      ⟨(mem_ambient.mp x.property).choose,(mem_ambient.mp x.property).choose_spec.1⟩
    have he (x : ↥(ambient A)) : (l x).val.val = x.val :=
      (mem_ambient.mp x.property).choose_spec.2
    have hsub := rank_pullInputs (strip (block f S T) A) l id
    simp only [strip,block,id_eq,he] at hsub
    exact hsub.trans (hh.mono hr)

theorem Stable.no_tube (hs : Stable f d a) (hr : 2 ≤ (bitMatrix f).rank)
    (ha : 4*(257*h+1) ≤ a) : ¬ LocalTube f h := by
  intro h'
  obtain ⟨S,T,hm,ht⟩ := h'.drop
  have hd := hs.no_dense_shrink hr ha S T hm
  unfold shrink at hd
  omega

def PolyTube : Prop :=
  ∃ C p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool), 32 ≤ (bitMatrix f).rank →
      LocalTube f (C * height (bitMatrix f).rank ^ p)

omit [Fintype X] in
theorem low_rank_fit (hf : (bitMatrix f).rank ≤ 1) :
    EuclideanFit f (bitMatrix f).rank 0 1 := by
  obtain ⟨c,_,hc⟩ := code_columns (bitMatrix f)
  refine ⟨c,0,hc,by simp, fun x => ?_⟩
  apply (Finset.sum_le_card_nsmul _ _ 1 ?_).trans
  · simpa using (show ((bitMatrix f).rank:ℝ) ≤ 1 by exact_mod_cast hf)
  intro i _
  cases h : f x (c i) <;> simp [h]

theorem claim_iff_tube : Claim ↔ PolyTube := by
  constructor
  · intro h
    obtain ⟨A,p,hc⟩ := claim_iff_covers.mp h
    refine ⟨A+1,p,fun X Y _ _ _ _ f hr => ?_⟩
    obtain ⟨S,_,T,_,_,_,hm,c,hh⟩ := large_block_of_two_covers
      (Nat.add_pos_left (Nat.two_pow_pos _) _)
      (hc X Y f false) (hc X Y f true) Finset.univ Finset.univ
    rw [Finset.card_univ,Finset.card_univ,← mul_two,← pow_succ,mul_comm _ (S.card*T.card)] at hm
    have hs : (bitMatrix (block f S T)).rank ≤ 1 :=
      (bit_block_rank (f := f) (b := c) (Subtype.val : ↥S → X)
        (Subtype.val : ↥T → Y) (fun x y => hh _ x.property _ y.property)).trans
        (by cases c <;> decide)
    have hp : 1 ≤ height (bitMatrix f).rank ^ p := one_le_pow₀ (height_pos _)
    refine ⟨S,T,_,0,1,hm.trans ?_,Nat.zero_lt_one,?_,hs.trans (by omega),?_,low_rank_fit hs⟩
    · apply Nat.mul_le_mul_left
      rw [add_mul, one_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    · exact Nat.mul_pos (Nat.succ_pos _) hp
    · simp only [tubeBound, zero_mul,Nat.zero_div,mul_zero,zero_add]
      omega
  · rintro ⟨A,p,ha⟩
    apply (claim_iff_stable 0).mpr
    refine ⟨4*(257*A+10),p,fun R X Y _ _ f hr hs => ?_⟩
    let _ := hs.left
    let _ := hs.right
    have hx := Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hr) p)
    have hy : 1 ≤ height R ^ p := one_le_pow₀ (height_pos _)
    have hcost : 4*(257*(A*height (bitMatrix f).rank ^ p)+10) ≤
        4*(257*A+10)*height R^p := by
      rw [mul_assoc 4,add_mul,mul_assoc 257]
      omega
    by_cases hn : 32 ≤ (bitMatrix f).rank
    · exact False.elim (hs.no_tube (by omega) (by omega) (ha X Y f hn))
    · exact Sparse.low_rank hs (by omega)

end LogRank
