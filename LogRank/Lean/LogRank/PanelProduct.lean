module

public import LogRank.PanelStability
public import LogRank.BlockSwitch

/-! Finding a large product rectangle after the addition of an equality test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


variable {q : ℕ}

private theorem take_label {A : Type} (hq : 0 < q) (U : Finset A)
    (p : A → ℝ) (s : A → Fin q) :
    ∃ (W : Finset A) (i : Fin q), W ⊆ U ∧ (∀ x ∈ W, s x = i) ∧
      (∑ x ∈ U, p x) ≤ q*∑ x ∈ W, p x := by
  let _ : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
  let W (i : Fin q) := U.filter fun x => s x = i
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (fun i => ∑ x ∈ W i, p x) univ_nonempty
  refine ⟨W i,i,filter_subset _ _,fun x hx => (mem_filter.mp hx).2,?_⟩
  apply (sum_fiberwise U s p).symm.le.trans
  apply (sum_le_sum hi).trans_eq
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem large_mark_aux (B : Board n) (hq : 0 < q) {k : ℕ} (h : Large (relation B) k)
    {d : ℕ} (hd : q*(k+1) ≤ d+1) : Large (mark B q) d := by
  intro I J _ _ a b p t hp hP ht hT
  obtain ⟨U,V,c,hs,hc⟩ := h I J (fun x => (a x).1) (fun y => (b y).1) p t hp hP ht hT
  obtain ⟨W,i,hw,hw',hp'⟩ := take_label hq U p fun x => (a x).2
  obtain ⟨Z,j,hz,hz',ht'⟩ := take_label hq V t fun y => (b y).2
  refine ⟨W,Z,c ^^ decide (i=j),?_,?_⟩
  · have hd' : (q:ℝ)*(k+1) ≤ d+1 := by exact_mod_cast hd
    have hu := hs.trans (mul_le_mul hp' ht' (sum_nonneg fun _ _ => ht _)
      ((sum_nonneg fun _ _ => hp _).trans hp'))
    rw [div_le_iff₀ (by positivity)] at hu
    apply (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) hd' 2)).trans
    rw [div_le_iff₀ (by positivity)]
    exact hu.trans_eq (by ring)
  intro x hx y hy
  simp only [mark,hc x (hw hx) y (hz hy),hw' x hx,hz' y hy]

theorem large_mark (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m) :
    Large (mark B (2^m)) (2^(131329*m+1)-1) := by
  apply large_mark_aux B (Nat.two_pow_pos _) (board_bounds B hn hm).2.2.2.2.2
  rw [Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide)),
    show 131329*m+1 = m+(131328*m+1) by omega,pow_add,pow_succ _ (131328*m)]
  apply Nat.mul_le_mul_left
  have h := Nat.two_pow_pos (131328*m)
  omega

theorem light_mark (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m) :
    Light (mark B (2^m)) (262658*m+2) := by
  rw [show 262658*m+2 = 2*(131329*m+1) by omega]
  exact (large_mark B hn hm).light (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))).le

end LogRank.BlockLift
