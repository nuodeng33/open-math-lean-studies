module

public import RA18.SparseIndexNormal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the one-mode case a larger exchange has a null witness
orthogonal to the top mode. It has at most two nonzero coordinates.
If both occur, they have opposite signs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Index
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
  {Q : Chart ι r} {g : ℝ} {u : Fin r → ℝ} {v : Q.J → ℝ}

private theorem two_coords (hu : ∀ i, 0 ≤ u i) {i k : Fin r} (hne : i ≠ k) :
    ∃ x : Fin r → ℝ, x ≠ 0 ∧ u ⬝ᵥ x = 0 ∧
      (∀ j, j ≠ i → j ≠ k → x j = 0) ∧ ∀ j l, j ≠ l → x j * x l ≤ 0 := by
  by_cases hi : u i = 0
  · refine ⟨Pi.single i 1,?_,?_,?_,?_⟩
    · exact fun h => one_ne_zero (by simpa using congrFun h i : (1:ℝ)=0)
    · simp [hi]
    · intro j hj _
      simp [hj]
    intro j l h
    by_cases hj : j=i
    · have hl : l ≠ i := fun he => h (hj.trans he.symm)
      simp [Pi.single_apply,hl]
    simp [Pi.single_apply,hj]
  let x : Fin r → ℝ := Pi.single i (u k) - Pi.single k (u i)
  have hx (j) (hj : j ≠ i) (hk : j ≠ k) : x j = 0 := by
    simp [x,hj,hk]
  have hi' : x i = u k := by simp [x,hne]
  have hk' : x k = -u i := by simp [x,hne.symm]
  refine ⟨x,fun h => hi (by simpa [hk'] using congrFun h k),?_,hx,?_⟩
  · simp [x,dotProduct_sub,mul_comm]
  intro j l h
  by_cases hj : j = i
  · subst j
    by_cases hl : l = k
    · rw [hl,hi',hk']
      exact mul_nonpos_of_nonneg_of_nonpos (hu _) (neg_nonpos.mpr (hu _))
    rw [hx l h.symm hl,mul_zero]
  by_cases hk : j = k
  · subst j
    by_cases hl : l = i
    · rw [hl,hi',hk']
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu _)) (hu _)
    rw [hx l hl h.symm,mul_zero]
  rw [hx j hj hk,zero_mul]

structure Chosen (Q : Chart ι r) (u : Fin r → ℝ)
    (S : ↥(tightSets Q.A Q.w)) (x : Fin r → ℝ) : Prop where
  nonzero : x ≠ 0
  null : gap Q.A Q.w S.val x = 0
  opposed : ∀ i k, i ≠ k → (Q.lead i).val ∉ S.val → (Q.lead k).val ∉ S.val →
    x i * x k ≤ 0
  invisible : ∀ i k, i ≠ k → (Q.lead i).val ∉ S.val → (Q.lead k).val ∉ S.val →
    u ⬝ᵥ x = 0 ∧ ∀ j : Q.J, j.val ∉ S.val → (Q.A *ᵥ x) j.val = 0

theorem choose_one (h : Normal Q g u v) (S : ↥(tightSets Q.A Q.w)) :
    ∃ x, Chosen Q u S x := by
  by_cases hh : ∃ i k, i ≠ k ∧ (Q.lead i).val ∉ S.val ∧ (Q.lead k).val ∉ S.val
  · obtain ⟨i,k,hne,hi,hk⟩ := hh
    obtain ⟨x,hx,hu,hs,hop⟩ := two_coords h.posL hne
    have h0 (a) (ha : a ∈ S.val \ Q.J) : ((Q.A *ᵥ x) a)^2 = 0 := by
      obtain ⟨ht,hn⟩ := mem_sdiff.mp ha
      have hI : a ∈ Q.I := not_not.mp (mt mem_compl.mpr hn)
      obtain ⟨l,hl⟩ := Q.lead.surjective ⟨a,hI⟩
      have hv : (Q.lead l).val ∈ S.val := by rw [hl];exact ht
      have hli : l ≠ i := fun he => hi (he ▸ hv)
      have hlk : l ≠ k := fun he => hk (he ▸ hv)
      have he := (Q.scaled_sq x l).trans (sq_eq_zero_iff.mpr (hs l hli hlk))
      have hz := (mul_eq_zero.mp he).resolve_left (Q.d_pos l).ne'
      rw [hl] at hz
      exact hz
    have he : gap Q.A Q.w S.val x + ∑ a ∈ Q.J \ S.val, ((Q.A *ᵥ x) a)^2 =
        gap Q.A Q.w Q.J x := by
      have hy := congrArg (fun W : Finset ι => ∑ a ∈ W, ((Q.A *ᵥ x) a)^2)
        (union_sdiff_symm (s := S.val) (t := Q.J))
      simp only [sum_union disjoint_sdiff,sum_eq_zero h0,add_zero] at hy
      unfold gap
      linarith only [hy]
    have hj : gap Q.A Q.w Q.J x ≤ 0 := by
      rw [Q.outside_form]
      exact sub_nonpos.mpr (h.small _ hu)
    have hp : 0 ≤ gap Q.A Q.w S.val x := sub_nonneg.mpr ((mem_tight.mp S.property).2 x)
    have hsum := sum_nonneg (s := Q.J \ S.val) fun a _ => sq_nonneg ((Q.A *ᵥ x) a)
    have hz : (∑ a ∈ Q.J \ S.val, ((Q.A *ᵥ x) a)^2) = 0 :=
      le_antisymm (by linarith only [he,hj,hp]) hsum
    refine ⟨x,hx,le_antisymm (by linarith only [he,hj,hz]) hp,
      fun j l h _ _ => hop j l h,fun _ _ _ _ _ => ⟨hu,fun j hn => ?_⟩⟩
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun a _ =>
      sq_nonneg ((Q.A *ᵥ x) a))).mp hz j.val (mem_sdiff.mpr ⟨j.property,hn⟩))
  obtain ⟨hx,hz⟩ := pickNull_ok Q.hm S
  exact ⟨pickNull Q.hm S,hx,hz,
    fun i k h hi hk => (hh ⟨i,k,h,hi,hk⟩).elim,
    fun i k h hi hk => (hh ⟨i,k,h,hi,hk⟩).elim⟩

end RA18.Weight.Index
