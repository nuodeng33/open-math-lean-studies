module

public import StructureCompetition.BinaryForms.AdjacentSigns

/-! The only possible cyclic patterns on at least three supported lines are constant and alternating. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {b e : ℝ} {S : Finset ℝ} {w f : ℝ → ℝ}

structure Pattern (d : ℕ) (P : ℝ[X]) (S : Finset ℝ) (e : ℝ) : Prop where
  unit : |e|=1
  step : ∀ u, Gap S u → traceForm d P u.2 = e*traceForm d P u.1
  close : ∀ hn : S.Nonempty,
    (-1:ℝ)^d*traceForm d P (S.min' hn)=e*traceForm d P (S.max' hn)

theorem Lift.pattern (h : Lift d P b S w) (hd : 0<d) (hc : 3≤S.card) :
    ∃ e, Pattern d P S e := by
  obtain ⟨e,he,hv⟩ := adjacent_products (f := traceForm d P) S h.sign
    (fun _ _ _ => h.skip hd hc)
  refine ⟨e,he,fun u g => ?_,fun hn => ?_⟩
  · rw [←hv u g]
    linarith only [congrArg (fun z => z*traceForm d P u.2) (h.sign _ g.left).square]
  obtain ⟨p,hp⟩ := penultimate hn (by omega)
  rw [←h.wrap hd hc hn hp,←hv _ hp]
  dsimp only
  rw [mul_assoc,←sq,(h.sign _ hp.right).square,mul_one]

theorem constant_adjacent (S : Finset ℝ) (h : ∀ u, Gap S u → f u.1=f u.2) :
    ∀ x∈S, ∀ y∈S, f x=f y := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert t S hl ih =>
    have hh (x) (hx : x∈insert t S) : f x=f t := by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · rfl
      have hn : S.Nonempty := ⟨x,hx⟩
      have g : Gap (insert t S) (S.max' hn,t) := by
        rw [←gap_mem,gap_last hn hl]
        exact Finset.mem_insert_self _ _
      exact (ih (fun u hu => h u (last_extends hl hu)) x hx _ (S.max'_mem hn)).trans
        (h _ g)
    exact fun x hx y hy => (hh x hx).trans (hh y hy).symm

theorem Pattern.same (h : Pattern d P S 1) :
    ∀ x∈S, ∀ y∈S, traceForm d P x=traceForm d P y :=
  constant_adjacent S (fun u g => by rw [h.step u g,one_mul])

theorem Pattern.even (h : Pattern d P S 1) (hs : Support d P S w) : Even d := by
  have hn := hs.nonempty
  have hv := h.close hn
  rw [h.same _ (S.max'_mem hn) _ (S.min'_mem hn)] at hv
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1:ℝ)≠1)).mp
    (mul_right_cancel₀ (hs.sign _ (S.min'_mem hn)).ne hv)

theorem Pattern.alternating_count (h : Pattern d P S (-1)) (hs : Support d P S w) :
    variations d S (traceForm d P)=S.card := by
  have hn := hs.nonempty
  have hg : changes S (traceForm d P)=gaps S := by
    apply Finset.filter_true_of_mem
    intro u hu
    have hv := gap_mem.mp hu
    rw [h.step u hv,neg_one_mul,mul_neg,←sq,(hs.sign _ hv.left).square]
    norm_num
  have hh : (-1:ℝ)^d*traceForm d P (S.min' hn)*traceForm d P (S.max' hn)<0 := by
    rw [h.close hn,neg_one_mul,neg_mul,←sq,(hs.sign _ (S.max'_mem hn)).square]
    norm_num
  rw [variations_eq _ _ hn,ite_eq_left hh,hg,gap_card,Nat.sub_add_cancel (Finset.card_pos.mpr hn)]

theorem Pattern.parity (h : Pattern d P S (-1)) (hs : Support d P S w) (hn : Nonconstant d P) :
    Even (d-S.card) := by
  have he := h.alternating_count hs
  have hr := variation_parity hs.nonempty hs.lift.loc (fun t ht => (hs.sign t ht).ne)
    (he.trans_le (hs.size hn))
  rwa [he] at hr

end
end StructureCompetition.BinaryForms
