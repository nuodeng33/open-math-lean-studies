module

public import LogRank.PeriodDeficit

/-! One conditioning step for an arbitrary small-dimensional real test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable {h m c L : ℕ} {v : Y → Fin h → ℝ} {B S : Finset Y}
  {M : Matrix (Fin h) (Fin h) ℝ}

def dir (x : J → ℝ) := (Real.sqrt (en x))⁻¹ • x

theorem dir_one {x : J → ℝ} (hx : 0 < en x) : en (dir x) = 1 := by
  rw [dir,scaled,inv_pow,Real.sq_sqrt hx.le,inv_mul_cancel₀ hx.ne']

def hits (S : Finset Y) (u : Y → J → ℝ) {U : Angle.Functions J} (F : Angle.Frame U) :=
  S.filter fun y => 1/2 < en (F.op *ᵥ u y)

def Thin (m : ℕ) (S : Finset Y) (u : Y → Fin h → ℝ) :=
  ∀ (U : Angle.Functions (Fin h)), 8*finrank ℝ U ≤ h →
    ∀ F : Angle.Frame U, 2^m * (hits S u F).card < S.card

theorem charge_hit {U : Angle.Functions J} (F : Angle.Frame U) {x : J → ℝ}
    (hx : 0 < en x) (he : 1/2 < en (F.op *ᵥ dir x)) :
    en (halve F *ᵥ x) ≤ 5/8 * en x := by
  rw [dir,Matrix.mulVec_smul,scaled,inv_pow,Real.sq_sqrt hx.le,inv_mul_eq_div,
    lt_div_iff₀ hx] at he
  rw [halve_en]
  linarith only [he]

theorem halve_pos {U : Angle.Functions J} (F : Angle.Frame U) {x : J → ℝ}
    (hx : 0 < en x) : 0 < en (halve F *ᵥ x) := by
  have ht : en (F.op *ᵥ x) ≤ en x := Jet.proj_contractive F.trans F.idem x
  rw [halve_en]
  linarith only [hx,ht]

structure Stage (v : Y → Fin h → ℝ) (B : Finset Y) (m t : ℕ)
    (S : Finset Y) (M : Matrix (Fin h) (Fin h) ℝ) : Prop where
  sub : S ⊆ B
  many : B.card ≤ 2^(t*m) * S.card
  short : Contractive M
  det : ∃ k, 8*k ≤ t*h ∧ |M.det| * 2^k = 1
  pos : ∀ y ∈ S, 0 < en (M *ᵥ v y)
  small : ∀ y ∈ S, en (M *ᵥ v y) ≤ (5/8:ℝ)^t * h

omit [Fintype Y] in
theorem Stage.next (a : Stage v B m t S M)
    (hn : ¬ Thin m S (fun y => dir (M *ᵥ v y))) :
    ∃ T N, Stage v B m (t+1) T N := by
  unfold Thin at hn
  push Not at hn
  obtain ⟨U,hu,F,hf⟩ := hn
  let T := hits S (fun y => dir (M *ᵥ v y)) F
  have hs : T ⊆ S := filter_subset _ _
  refine ⟨T,halve F * M,hs.trans a.sub,a.many.trans ?_,?_,?_,?_,?_⟩
  · rw [Nat.add_mul,one_mul,pow_add,mul_assoc]
    exact Nat.mul_le_mul_left _ hf
  · intro x
    change en ((halve F * M) *ᵥ x) ≤ en x
    rw [← Matrix.mulVec_mulVec]
    exact (halve_contractive F _).trans (a.short x)
  · obtain ⟨k,hk,he⟩ := a.det
    refine ⟨finrank ℝ U + k,by rw [Nat.add_mul,one_mul];omega,?_⟩
    have hz : (halve F).det = (1/2 : ℝ)^finrank ℝ U := by
      exact (congrArg (fun d : DecidableEq (Fin h) =>
        @Matrix.det (Fin h) d _ ℝ _ (halve F)) (Subsingleton.elim _ _)).trans (halve_det F)
    rw [det_mul,hz,abs_mul,abs_of_pos (by positivity : (0:ℝ)<(1/2)^finrank ℝ U),
      pow_add,mul_mul_mul_comm,he,mul_one,← mul_pow]
    norm_num
  · intro y hy
    rw [← Matrix.mulVec_mulVec]
    exact halve_pos F (a.pos _ (hs hy))
  intro y hy
  rw [← Matrix.mulVec_mulVec,pow_succ',mul_assoc]
  exact (charge_hit F (a.pos _ (hs hy)) (mem_filter.mp hy).2).trans
    (mul_le_mul_of_nonneg_left (a.small _ (hs hy)) (by norm_num))

end LogRank.Periods
