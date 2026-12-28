module

public import LogRank.SquareSlotSlice

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z I : Type} [Fintype Z] {d n k : ℕ}

private structure Sh (Z : Type) (d : ℕ) where
  val : Key Z d → ℝ

private instance : CommMonoid (Sh Z d) where
  mul x y := ⟨mix x.val y.val⟩
  one := ⟨Jet.one Z d⟩
  mul_assoc x y z := congrArg Sh.mk (mix_assoc x.val y.val z.val)
  mul_comm x y := congrArg Sh.mk (mix_comm x.val y.val)
  one_mul x := congrArg Sh.mk (one_mix x.val)
  mul_one x := congrArg Sh.mk (mix_one x.val)

private theorem mixChain_prod (u : Fin n → Key Z d → ℝ) :
    mixChain u = (∏ i, Sh.mk (u i)).val := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty,prod_empty,mixChain]; rfl
  | succ n ih =>
    rw [chain_step,ih,Fin.prod_univ_succ]
    rfl

theorem read_inv (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (n : ℕ) :
    Invariant (read H f n) := by
  intro y σ
  rw [read,read,mixChain_prod,mixChain_prod]
  exact congrArg (fun q : Sh Z d => f ⬝ᵥ q.val)
    (Equiv.prod_comp σ (fun i => Sh.mk (H.col (y i))))

theorem read_degree (H : Matrix (Key Z d) I ℝ)
    (hz : ∀ i, H (empty Z d) i = 0) (f : Key Z d → ℝ)
    (h : ∀ a : Key Z d, n ≤ a.val.length → f a = 0) :
    read H f n = 0 := by
  induction n generalizing f with
  | zero =>
    funext y
    exact (read_nil _ _ _).trans (h _ (Nat.zero_le _))
  | succ n ih =>
    funext y
    obtain ⟨⟨i,x⟩,rfl⟩ := (prependSlot _ _).surjective y
    change read H f _ (Match.cons i x) = 0
    rw [read_step]
    refine sum_eq_zero fun a _ => ?_
    by_cases ha : a = empty Z d
    · exact mul_eq_zero_of_left (ha ▸ hz i) _
    have ha0 : 0 < a.val.length := List.length_pos_iff.mpr fun he => ha (Subtype.ext he)
    refine mul_eq_zero_of_right _ (congrFun (ih (slice f a) ?_) x)
    intro b hb
    exact slice_shrink (show DegreeLE f n from fun t ht => h t ht) a b (by omega)

variable [Fintype I]

theorem read_first (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) :
    en (read H f 1) = en (Hᵀ *ᵥ f) := by
  have he : read H f 1 = fun y => (Hᵀ *ᵥ f) ((Equiv.funUnique (Fin 1) I) y) :=
    funext (read_one H f)
  rw [he]
  exact en_vec_equiv _ _

theorem read_bound {H : Matrix (Key Z d) I ℝ} (hh : Moment.Contractive H)
    (f : Key Z d → ℝ) (n : ℕ) :
    en (read H f n) ≤ (4^d)^n * en f := by
  induction n generalizing f with
  | zero =>
    rw [en_sum,Fintype.sum_unique,read_nil,pow_zero,one_mul,en_sum]
    exact single_le_sum (fun _ _ => sq_nonneg _) (mem_univ _)
  | succ n ih =>
    rw [en_sum,Match.sum_cons,sum_comm]
    have hn (y : Tape I n) : ∑ i, read H f (n+1) (Match.cons i y)^2 ≤
        ∑ a, read H (slice f a) n y ^ 2 := by
      simp only [read_step]
      have ha : en (Hᵀ *ᵥ fun a => read H (slice f a) n y) ≤
          en (fun a => read H (slice f a) n y) := hh.trans _
      rw [en_sum,en_sum] at ha
      exact ha
    refine (sum_le_sum fun y _ => hn y).trans ?_
    rw [sum_comm]
    simp only [← en_sum]
    refine (sum_le_sum fun a _ => ih (slice f a)).trans ?_
    rw [← mul_sum,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (slice_en _) (by positivity)

end LogRank.Square
