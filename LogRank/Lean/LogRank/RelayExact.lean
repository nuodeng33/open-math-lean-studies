module

public import LogRank.RelayAmplify

/-! At a depth equal to the real rank bit-length, all distinct rows and columns are covered. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] {w u : X → ℕ} {A B C : Finset X}

def indicator (S : Finset X) (x : X) := if x ∈ S then 1 else 0

theorem total (S : Finset X) : mass (indicator S) = S.card := by
  rw [mass]
  simp [indicator]

theorem pays {S : Finset X} (hn : S.card < n) (hf : Fits n (indicator S) A) :
    S ⊆ A := by
  unfold Fits at hf
  rw [total] at hf
  intro x hx
  by_contra h
  have hp : 0 < mass (debt (indicator S) A) := by
    apply sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨x,mem_univ _,by simp [debt,hx,h,indicator]⟩
  exact hn.not_ge ((Nat.le_mul_of_pos_right _ hp).trans hf)

variable [Fintype Y] {f : X → Y → Bool}

theorem Wide.amplify (h : Wide f 16 c) (d : ℕ) :
    Wide f (8*2^(2^d)) (4*d+c) := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ 2 d,pow_mul,sq,mul_add,mul_one,add_comm _ 4,add_assoc]
    exact ih.next

theorem Wide.patch (h : Wide f 16 c) {U : Finset X} {V : Finset Y}
    (hu : U.Nonempty) (hv : V.Nonempty) (hs : U.card ≤ 2^r) (ht : V.card ≤ 2^r) :
    Patch f U V (4*height r+c) := by
  have he : 2^r < 8*2^(2^height r) := (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (lt_two_height r)).trans_le (Nat.le_mul_of_pos_left _ (by decide))
  obtain ⟨A,B,ha,hb,P,hp,hg⟩ := h.amplify (height r) (indicator U) (indicator V)
    (by rw [total]; exact card_pos.mpr hu) (by rw [total]; exact card_pos.mpr hv)
  exact ⟨P,hp,fun x hx y hy => hg _ (pays (hs.trans_lt he) ha hx) _ (pays (ht.trans_lt he) hb hy)⟩

theorem Wide.protocol [Nonempty X] [Nonempty Y] (h : Wide f 16 c) :
    Computes f (4*height (bitMatrix f).rank+c) := by
  let a := Set.rangeFactorization f
  let b := Set.rangeFactorization (Function.swap f)
  let u := representative f
  let v := representative (Function.swap f)
  let U := univ.image u
  let V := univ.image v
  have hu (x) : u (a x) ∈ U := mem_image_of_mem _ (mem_univ _)
  have hv (y) : v (b y) ∈ V := mem_image_of_mem _ (mem_univ _)
  obtain ⟨P,hp,he⟩ := h.patch (U := U) (V := V)
    ⟨_,hu (Classical.choice ‹Nonempty X›)⟩ ⟨_,hv (Classical.choice ‹Nonempty Y›)⟩
    (card_image_le.trans (card_univ.trans_le (row_card f)))
    (card_image_le.trans (card_univ.trans_le (column_card f)))
  obtain ⟨Q,hq,hg⟩ := pull_protocol P (u ∘ a) (v ∘ b)
  refine ⟨Q,?_,hq.trans_le hp⟩
  funext x y
  rw [hg]
  exact (he _ (hu x) _ (hv y)).trans ((congrFun (representative_apply f (a x)) (v (b y))).trans
    (congrFun (representative_apply (Function.swap f) (b y)) x))

end LogRank.Relay
