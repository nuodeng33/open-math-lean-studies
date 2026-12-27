module

public import FixedXC.Peeling
public import FixedXC.RankReduction
public import FixedXC.ThinRank

/-! Sublinear nonnegative rank in every fixed ordinary rank.
The finite threshold is intentionally explicit. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC
variable {r n s k : ℕ} {J : Type}

def sampleSize (r s : ℕ) := side r s * (side r s + 2) * stride r

lemma sample_pos (r s : ℕ) : 0 < sampleSize r s :=
  Nat.mul_pos (Nat.mul_pos (side_pos _ _) (by omega)) (stride_pos _)

theorem rapid_piece (hr : 0 < r) (M : Fin n → J → ℝ) (hm : ∀ i j, 0 ≤ M i j)
    {m : ℕ} (e : Fin (sampleSize r s) ↪ Fin m) (f : Fin m ↪ Fin n)
    (A : Fin m → Row r) (h : Rapid 2 A) (he : StrictMono e)
    (hc : ∀ j, ∃ c : Row r, ∀ i, M (f i) j = eval (A i) c) : Piece M s := by
  let t := side r s
  let B := Bands.consecutive t t
  let u := sparse (t*(t+2)) r
  let a := A ∘ e
  have ha : Rapid 2 a := ⟨fun i => h.1 _, fun i j hij => h.2 _ _ (he hij)⟩
  let g := f ∘ e ∘ u
  have hi : Function.Injective g := f.injective.comp (e.injective.comp (sparse_inj _ _))
  obtain ⟨masks⟩ := Masks.words (side r s) r (r+1) (mult r s) (Nat.succ_pos _) le_rfl
  have hfactor (j) : ∃ c : Row r, ∀ i, (M ∘ g) i j = eval ((a ∘ u) i) c := by
    obtain ⟨c,hc'⟩ := hc j
    exact ⟨c,fun _ => hc' _⟩
  have hw := compress_width B masks ha.amplify hr (many_pos r s) (jump_gt r)
    (jump_large r) (jump_square r) (M ∘ g) (fun i => hm _) hfactor
  refine pieceFrom (g ∘ (fun x : Grid t t => B.atRow x.1 x.2)) (hi.comp B.inj) ?_ ?_ hw
  · simpa [Grid] using Nat.mul_pos (side_pos r s) (side_pos r s)
  · simpa [Grid,t,many] using budget_le r s

def request (r s : ℕ) := ∑ k : Fin (r+1), sampleSize k.val s

theorem sample_le (hk : k ≤ r) (s : ℕ) : sampleSize k s ≤ request r s := by
  unfold request
  let l : Fin (r+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have he := Finset.single_le_sum (f := fun a : Fin (r+1) => sampleSize a.val s)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  exact he

theorem piece_of_rank (hn : pooledBound r (request r s) ≤ n)
    (M : Fin n → J → ℝ) (hM : Model M r) : Piece M s := by
  obtain ⟨hm,P,hP⟩ := hM
  obtain ⟨f,k,hk,A,hA,ht⟩ := thin_rank (request r s) n hn P
  have fac (j) : ∃ c : Row k, ∀ i, M (f i) j = eval (A i) c := by
    obtain ⟨w,hw⟩ := hP j
    obtain ⟨c,hc⟩ := ht w
    exact ⟨c,fun i => (hw (f i)).trans (hc i)⟩
  have le := sample_le hk s
  by_cases hp : 0 < k
  · let e := Fin.castLEOrderEmb le
    exact rapid_piece hp M hm e.toEmbedding f.toEmbedding A hA e.strictMono fac
  · have hz := Nat.eq_zero_of_not_pos hp
    subst k
    refine ⟨_,0,f.toEmbedding,(sample_pos _ _).trans_le le, by simp,fun _ _ => 0,
      fun _ _ => le_rfl,fun j => ?_⟩
    obtain ⟨c,hc⟩ := fac j
    exact ⟨fun _ => 0,fun _ => le_rfl,fun i => by simp [hc,eval]⟩

def threshold (r s : ℕ) := 2*s * pooledBound r (request r (2*s))

theorem fixed_rank (r s : ℕ) : Uniform r s (threshold r s) :=
  uniform_of_piece (fun _ hn _ M => piece_of_rank hn M)

theorem economy (r : ℕ) : Economy r := by
  intro s
  refine ⟨threshold r s,fun n hn J P M hM hP => ?_⟩
  exact fixed_rank r s n hn J M ⟨hM,P,hP⟩

end FixedXC
