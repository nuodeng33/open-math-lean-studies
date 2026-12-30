module

public import LogRank.FlipsNet

/-! The family of all possible missed points has polynomial trace
growth on arbitrary finite subsets. Its exponent is quadratic in dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype Y]

def restricted (S : Finset Y) (z : Label Y) : Label Y := (S ∩ z.1,S ∩ z.2)

def smaller (W : Submodule ℝ (Y → ℝ)) (S : Finset Y) : ℕ → Finset (Label Y)
  | 0 => {stamp 0}
  | n+1 => image₂ join (traces W S ×ˢ traces W S) (smaller W S n)

theorem restrict_mem {a : Label Y} (ha : a ∈ pool W n) :
    restricted S a ∈ smaller W S n := by
  induction n generalizing a with
  | zero =>
    have he : a = stamp 0 := by simpa [pool] using ha
    simp [he,smaller,stamp,region,restricted]
  | succ n ih =>
    rw [pool] at ha
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_image₂.mp ha
    have h (T : Finset Y) (ht : T ∈ traces W univ) : S ∩ T ∈ traces W S := by
      obtain ⟨v,hv,rfl⟩ := (mem_filter.mp ht).2
      rw [univ_inter]
      exact trace_mem hv S
    have he : restricted S (join b c) = join (restricted S b) (restricted S c) := by
      simp only [restricted,join,inter_union_distrib_left]
    rw [he,smaller]
    exact mem_image₂.mpr ⟨_,mem_product.mpr ⟨h _ (mem_product.mp hb).1,
      h _ (mem_product.mp hb).2⟩,_,ih hc,rfl⟩

theorem smaller_count (hw : finrank ℝ W ≤ k) (S : Finset Y) (n : ℕ) :
    (smaller W S n).card ≤ (S.card+1)^(k*2*n) := by
  induction n with
  | zero => simp [smaller]
  | succ n ih =>
    rw [smaller,mul_add,mul_one,pow_add,mul_comm (_^(k*2*n)),show k*2 = k+k by omega,
      pow_add _ k k]
    apply (card_image₂_le ..).trans
    rw [card_product]
    have h := trace_bound hw S
    exact Nat.mul_le_mul (Nat.mul_le_mul h h) (by simpa only [mul_two] using ih)

def gaps (W : Submodule ℝ (Y → ℝ)) (k : ℕ)
    (p : ↥(traces W univ) × ↥(pool W k)) := p.1.val \ lower p.2.val

def power (k : ℕ) := k + k*2*k

theorem gap_count (hw : finrank ℝ W ≤ k) (S : Finset Y) :
    (Flips.cut S (gaps W k)).card ≤ (S.card+1)^power k := by
  let F (p : Finset Y × Label Y) := p.1 \ lower p.2
  refine le_trans ?_ ((card_image_le (s := traces W S ×ˢ smaller W S k) (f := F)).trans
    (show (traces W S ×ˢ smaller W S k).card ≤ (S.card+1)^power k by
      rw [card_product,power,pow_add]
      exact Nat.mul_le_mul (trace_bound hw S) (smaller_count hw S k)))
  apply card_le_card
  intro A h
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp h
  have hx : S ∩ x.val ∈ traces W S := by
    obtain ⟨v,hv,hv'⟩ := (mem_filter.mp x.property).2
    rw [← hv',univ_inter]
    exact trace_mem hv S
  refine mem_image.mpr ⟨(S ∩ x.val,restricted S y.val),
    mem_product.mpr ⟨hx,restrict_mem y.property⟩,?_⟩
  ext j
  simp only [F,restricted,lower,gaps,mem_sdiff,mem_inter]
  tauto

end LogRank.Bracket
