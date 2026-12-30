module

public import LogRank.RefineIterate
public import LogRank.RefineStart
public import LogRank.RefineEnd
public import LogRank.RefineCount

/-! Extract an exact monochromatic rectangle on a clipped subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 74000

theorem alphabet (h : Parameters k s B) (hc : C ≤ B^50)
    (hd : d ≤ (B^17)^C) : d ≤ 2^(B^200) := by
  have hb := h.lo
  have hB : 2 ≤ B^50 := hb.trans (Nat.le_self_pow (by decide) _)
  have hh : d ≤ (B^50)^C := hd.trans (Nat.pow_le_pow_left
    (Nat.pow_le_pow_right (by omega) (by decide)) _)
  apply (width_to_cap hB hc hh).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) (by decide))

theorem after_clip [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (h : Parameters k s B) (hf : (commMatrix f).rank ≤ r)
    (hr : r+1 ≤ B^(2878*k)) (hp : Price (Paths.signed f) (2*√((r:ℝ)+1))) :
    ∃ (T : Finset X) (U : Finset Y) (c : Bool),
      Fintype.card X ≤ 2^(B^71800+1)*T.card ∧
      Fintype.card Y ≤ 2^(B^17493+3)*U.card ∧
      ∀ x ∈ T, ∀ y ∈ U, f x y = c := by
  obtain ⟨d,z,hz⟩ := start h hf hr hp
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans (h.budget hr))
  obtain ⟨V,inst,u,z',P,hC,_,hu,hW,_,hen,hrep⟩ := iterate h hs le_rfl h.length hz
  rw [Nat.zero_add] at hen
  have hl := h.length
  have hb : 2 ≤ B^17 := h.lo.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨T,c,hX,hY⟩ := terminal h.small (d := lastLength (45*k) k) (by omega)
    h.count (h.width hr) hC (alphabet h h.letters (hW.card hb hu))
    (fun x => (active_rows_en z' x).trans ((hen x).trans h.last))
    (fun x y hy => active_represents (hrep x y hy).represents)
  have ht : (commMatrix (Function.swap f)).rank ≤ r := by
    change (commMatrix f).transpose.rank ≤ r
    rwa [Matrix.rank_transpose]
  obtain ⟨U,hU,he⟩ := Asym.clean ht T c
  refine ⟨U,_,c,?_,hY,fun x hx y hy => he y hy x hx⟩
  rw [pow_succ,mul_assoc]
  exact hX.trans (Nat.mul_le_mul_left _ hU)

end LogRank.Refine
