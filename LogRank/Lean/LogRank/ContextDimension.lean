module

public import LogRank.ContextCompression

/-! The all-first pattern supplies one common gate, even though
different vertices may have different gates. Shrink each selected
test to a trigger of this gate before using the orbit bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts

open Finset Orbit Address Profile
variable {X I Q K : Type} [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {H : K → Finset I} {F : X → Finset I → Bool} {g : X → X → Bool}
    {m n d r t s R : ℕ}

variable [Fintype X] [Fintype I] [Fintype Q]

theorem common_gate (he : ∀ x, F x ∅ = true)
    (hr : ∀ x, (bitMatrix (full (F x) a)).rank ≤ R)
    (c : Fin t → Pair a H) (v : Cube t → X)
    (h : ∀ z i, side F (c i) (v z) (z i)) :
    t ≤ height R ^ 2 := by
  let x := v (base t)
  have hx (i : Fin t) : F x (H (c i).key) = false := (h (base t) i).2 rfl
  choose S hs hu using fun i => has_trigger (hx i)
  let l (i : Fin t) : Cut a (F x) :=
    ⟨S i,(c i).side,hu i,fun j hj => (c i).apart j (hs i hj)⟩
  have hl : Free l := ⟨v,fun z i j hj => (h z i).1 j (hs i hj)⟩
  exact (hl.bound (he x)).trans (Nat.pow_le_pow_left (height_mono (hr x)) _)

theorem dimension (he : ∀ x, F x ∅ = true)
    (hr : ∀ x, (bitMatrix (full (F x) a)).rank ≤ R)
    (c : Fin m → Pair a H) (D : Finset (Fin m))
    (h : Shattered (fun x i b => side F (c i) x b) univ D) :
    D.card ≤ height R ^ 2 := by
  let l := D.orderEmbOfFin rfl
  choose v hv using fun z : Cube D.card => h (Function.extend l z (fun _ => false))
  apply common_gate he hr (fun i => c (l i)) v
  intro z i
  have hh := (hv z).2 _ (D.orderEmbOfFin_mem rfl i)
  rw [l.injective.extend_apply] at hh
  exact hh

omit [DecidableEq I] [DecidableEq Q] [Fintype I] [Fintype Q] [Fintype X] in
theorem no_witness {x y : X} {c : Fin m → Pair a H} (hc : ListCovers a F H c)
    (h : Compatible (fun z i b => side F (c i) z b) x y) : ¬ Witness a F H x y := by
  intro hw
  obtain ⟨i,hx,hy⟩ := hc _ _ hw
  exact Bool.false_ne_true (h i _ _ hx hy)

def codeBits (M R : ℕ) := height (M+1)*(height (M+1)*height R^2+1)

theorem Describes.clusters [Fintype K] (e : Describes g a F H)
    (hr : ∀ x, (bitMatrix (full (F x) a)).rank ≤ R)
    (hd : (bitMatrix (failures F H)).rank ≤ d)
    (hs : (bitMatrix (matchesAt a H)).rank ≤ s) :
    Clusters g (2^codeBits (d*s^2) R) := by
  obtain ⟨m,hm,c,hc⟩ := compress a e.1 H
  obtain ⟨p,hp⟩ := color_vc (coherent e.1 c) (dimension e.1 hr c)
  have hh : m ≤ d*s^2 := hm.trans (Nat.mul_le_mul hd (Nat.pow_le_pow_left hs _))
  have hu := height_mono (Nat.add_le_add_right hh 1)
  have ht : (m+1)^(height (m+1)*height R^2+1) ≤ 2^codeBits (d*s^2) R := by
    apply (Nat.pow_le_pow_left (lt_two_height _).le _).trans
    rw [← pow_mul,codeBits]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul hu (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu) _))
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le
    (α := Code m (height (m+1)*height R^2+1)) (β := Fin (2^codeBits (d*s^2) R))
    (by rw [code_size,Fintype.card_fin]; exact ht)
  refine ⟨fun x => l (p x),fun x y hxy => ?_⟩
  apply Bool.eq_true_of_not_eq_false
  intro h
  have hz := l.injective hxy
  rcases e.2 _ _ h with hl|hr
  · exact no_witness hc (hp x (mem_univ _) y (mem_univ _) hz) hl
  exact no_witness hc (hp y (mem_univ _) x (mem_univ _) hz.symm) hr

end LogRank.Contexts
