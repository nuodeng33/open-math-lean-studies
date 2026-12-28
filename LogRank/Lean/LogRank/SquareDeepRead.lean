module

public import LogRank.SquareDeepPad
public import LogRank.JetAdvLift

/-! A read of a short polynomial depends only on the short coordinates of the columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression
open scoped Classical

variable {Z : Type} [Fintype Z] {j d n k : ℕ}

omit [Fintype Z] in
theorem truncate_degree (h : j ≤ d) {f : Key Z d → ℝ} (hf : DegreeLE f k) :
    DegreeLE (truncate h f) k := fun w hw => hf (embed Z h w) hw

theorem truncate_dot (h : j ≤ d) {f : Key Z d → ℝ} (hf : DegreeLE f j)
    (v : Key Z d → ℝ) :
    truncate h f ⬝ᵥ truncate h v = f ⬝ᵥ v := by
  rw [dotProduct,dotProduct]
  apply Fintype.sum_of_injective (embed Z h) (embed Z h).injective
  · intro a ha
    have ht : j < a.val.length := lt_of_not_ge fun h' => ha ⟨⟨a.val,h'⟩,rfl⟩
    rw [hf a ht,zero_mul]
  exact fun _ => rfl

theorem truncate_mix (h : j ≤ d) (u v : Key Z d → ℝ) :
    truncate h (mix u v) = mix (truncate h u) (truncate h v) := by
  funext w
  have hp (a : List Z) (ha : a.length ≤ j) (f : Key Z d → ℝ) :
      peek f a = peek (truncate h f) a := by
    rw [peek,dite_eq_left (ha.trans h),peek,dite_eq_left ha]
    rfl
  change mix u v (embed Z h w) = _
  rw [mix_read,mix_read]
  apply split_congr
  intro a b hab
  change a.length + b.length = w.val.length at hab
  have hw := w.property
  rw [hp a (by omega),hp b (by omega)]

theorem truncate_chain (h : j ≤ d) (u : Fin n → Key Z d → ℝ) :
    truncate h (mixChain u) = mixChain (fun i => truncate h (u i)) := by
  induction n with
  | zero =>
    rw [mixChain,mixChain]
    funext a
    have he : embed Z h a = empty Z d ↔ a = empty Z j := by
      rw [Subtype.ext_iff,Subtype.ext_iff]
      rfl
    simp only [truncate,Jet.one,he]
  | succ n ih =>
    rw [mixChain,mixChain,truncate_mix,ih]

theorem squeeze_read (h : j ≤ d) (P : Op Z d) (H : Op Z j)
    {q : Key Z d → ℝ} (hq : DegreeLE q j) (n : ℕ) :
    en (read (squeeze h P * H) (truncate h q) n) ≤
      en (read (expandProbe h P H) q n) := by
  let e : (Fin n → Key Z j) ↪ (Fin n → Key Z d) :=
    ⟨fun y i => embed Z h (y i),fun _ _ hxy => funext fun i =>
      (embed Z h).injective (congrFun hxy i)⟩
  apply le_trans _ (en_embed e (read (expandProbe h P H) q n))
  apply le_of_eq
  congr 1
  funext y
  let u := fun i => (expandProbe h P H).col (embed Z h (y i))
  change _ = q ⬝ᵥ mixChain u
  rw [← truncate_dot h hq,truncate_chain]
  simp only [u,expandProbe_low,read]

theorem truncate_concat (h : j ≤ d) (u v : Key Z d → ℝ) :
    truncate h (concat u v) = concat (truncate h u) (truncate h v) := by
  funext w
  symm
  let e := (embed Z h).prodMap (embed Z h)
  simp only [concat,truncate,mulVec,dotProduct]
  apply Fintype.sum_of_injective e e.injective
  · rintro ⟨a,b⟩ hab
    have hh : (embed Z h w).val ≠ a.val ++ b.val := by
      intro he
      have hl : a.val.length+b.val.length ≤ j := by
        rw [← List.length_append,← he]
        exact w.property
      exact hab ⟨(⟨a.val,by omega⟩,⟨b.val,by omega⟩),rfl⟩
    rw [merge_zero _ _ _ hh,zero_mul]
  intro ab
  rfl

end LogRank.Square
