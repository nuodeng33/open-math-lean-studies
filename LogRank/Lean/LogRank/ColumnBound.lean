module

public import LogRank.ColumnBuckets

/-! A low simultaneous shattering dimension is impossible with
just one party restricted to cheap certificates from actual columns,
if the columns are sufficiently independent in small groups. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}
  {T S : Finset Y} {a : Y → Bool} {t : ℕ}

variable [Fintype X] [Fintype Y]

theorem shrink (hg : Guards f b (together f b U V)) (hp : Pins f U k) (h : Full f t)
    (ht : T.card+k*n+2 ≤ t)
    (hc : (family (together f b U V) (node f b T a S)).card < 2^n) :
    S.card ≤ t*(m+1)^n := by
  classical
  induction n generalizing T a S with
  | zero =>
    have he : S ⊆ T := by
      intro y hy
      by_contra hn
      have hu : (insert y T).card ≤ t := (card_insert_le _ _).trans (by omega)
      obtain ⟨x,hx⟩ := h _ hu (fun j => if j=y then b else a j)
      let z : Cell f b := ⟨(x,y),by simpa using hx y (mem_insert_self _ _)⟩
      have hz : z ∈ node f b T a S := by
        refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_,hy⟩
        have hj' : j ≠ y := by rintro rfl;contradiction
        simpa [hj'] using hx j (mem_insert_of_mem hj)
      have hp : ∅ ∈ family (together f b U V) (node f b T a S) :=
        mem_family.mpr (fun _ => ⟨z,hz,by simp⟩)
      have hh := card_pos.mpr ⟨_,hp⟩
      simp only [pow_zero] at hc
      omega
    rw [pow_zero,mul_one]
    exact (card_le_card he).trans (by omega)
  | succ n ih =>
    let P := together f b U V
    let L := node f b T a S
    choose v hv using choose_side (consistent f b U V) L
    rw [Nat.mul_succ] at ht
    rw [pow_succ] at hc
    have hs (i : Fin m) : (bucket f U V T a S i (v i)).card ≤ t*(m+1)^n := by
      by_cases hl : Live f U T a i
      · obtain ⟨D,w,hd,he⟩ := descend (V := V) hp hl (v i) b S
        apply ih (T := D) (a := w) (by omega)
        have hh : family P (node f b D w (bucket f U V T a S i (v i))) ⊆
            family P (part P L i (v i)) := by
          intro R hr
          apply mem_family.mpr
          intro u
          obtain ⟨z,hz,hu⟩ := mem_family.mp hr u
          exact ⟨z,he hz,hu⟩
        apply (card_le_card hh).trans_lt
        change (family P L).card < _ at hc
        have hu : 2*(family P (part P L i (v i))).card ≤ (family P L).card := hv i
        omega
      simp [bucket,hl]
    apply (lost hg h (by omega : T.card+2 ≤ t) a S v hs).trans
    rw [pow_succ,mul_add,mul_one,mul_comm m]
    have hu := Nat.one_le_pow n (m+1) (Nat.succ_pos _)
    nlinarith

theorem column_bound (hg : Guards f b (together f b U V)) (hp : Pins f U k)
    (hd : Dim (together f b U V) d) (h : Full f t)
    (ht : k*(height (m+1)*d+1)+2 ≤ t) :
    Fintype.card Y ≤ t*2^fee m d := by
  classical
  let P := together f b U V
  have he : family P (node f b ∅ (fun _ => false) univ) ⊆ small m d := by
    intro D hh
    apply mem_filter.mpr
    refine ⟨mem_univ _,hd D fun w => ?_⟩
    obtain ⟨z,_,hz⟩ := mem_family.mp hh w
    exact ⟨z,mem_univ _,hz⟩
  have hs := (card_le_card he).trans (small_size _ _)
  have hu := hs.trans (Nat.pow_le_pow_left (lt_two_height (m+1)).le d)
  rw [← pow_mul] at hu
  have hx := hu.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (Nat.lt_succ_self (height (m+1)*d)))
  have hz := shrink hg hp h (by simpa only [card_empty,zero_add] using ht) hx
  rw [card_univ] at hz
  apply hz.trans
  rw [fee,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lt_two_height _).le _)

end LogRank.Literals
