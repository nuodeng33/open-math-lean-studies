module

public import LogRank.SquareSlotPattern

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I H A E : Type} [Fintype I] [Fintype H] [Fintype A] [Fintype E]
  {n : ℕ} {U : Matrix I I ℝ} {T : Matrix I (I × I) ℝ}
  {c h a b δ : ℝ}

instance emptyPairTape : Unique (PairTape I 0 0) where
  default := (default,default)
  uniq _ := Subsingleton.elim _ _

theorem cost_base [Unique I] [Unique H] : Cost (Matrix.of fun (_ : I) (_ : H) => (1 : ℝ)) 1 := by
  intro v
  simp [en_sum,mulVec,dotProduct]

theorem Pattern.cost (p : Pattern n) (hc : 0 ≤ c) (hu : Cost U c) (ht : Cost T c) :
    Cost (p.body U T) (c^n) := by
  induction p with
  | nil =>
    rw [pow_zero]
    exact cost_base (I := Tape I 0) (H := PairTape I 0 0)
  | left p ih =>
    rw [pow_succ',body]
    exact hu.link ih hc _
  | right p ih =>
    rw [pow_succ',body]
    exact hu.link ih hc _
  | share p ih =>
    rw [pow_succ',body]
    exact ht.link ih hc _

theorem link_error (e : H × A ≃ E) {C C' : Matrix I H ℝ} {D D' : Matrix (Tape I n) A ℝ}
    (hc : Cost C' c) (hd : Cost D h) (hc0 : 0 ≤ c) (hd0 : 0 ≤ h) (w : E → ℝ)
    (head : ∀ i, en ((C-C') *ᵥ fun j => w (e (j,i))) ≤ a * en (fun j => w (e (j,i))))
    (tail : ∀ j, en ((D-D') *ᵥ fun i => w (e (j,i))) ≤ b * en (fun i => w (e (j,i)))) :
    en ((link e C D - link e C' D') *ᵥ w) ≤ 2*(h*a+c*b)*en w := by
  have pr : en (fun q => w (e q)) = en w := en_vec_equiv e w
  have hh : en (link e (C-C') D *ᵥ w) ≤ h*a*en w := by
    rw [link_en]
    apply (hd.kron_tail _ _).trans
    rw [mul_assoc,← pr,en_prod']
    apply mul_le_mul_of_nonneg_left _ hd0
    rw [mul_sum]
    exact sum_le_sum fun i _ => head i
  have hg : en (link e C' (D-D') *ᵥ w) ≤ c*b*en w := by
    rw [link_en]
    apply (hc.kron_head _ _).trans
    rw [mul_assoc,← pr,en_prod]
    apply mul_le_mul_of_nonneg_left _ hc0
    rw [mul_sum]
    exact sum_le_sum fun i _ => tail i
  rw [link_diff,add_mulVec]
  apply (en_add _ _).trans
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hh hg) (by norm_num)

def PairCost (M : Matrix I (H × A) ℝ) (c : ℝ) : Prop :=
  ∀ (x : H → ℝ) (y : A → ℝ), en (M *ᵥ Moment.tens x y) ≤ c * en (Moment.tens x y)

theorem Cost.pairs {M : Matrix I (H × A) ℝ} (hm : Cost M c) : PairCost M c :=
  fun _ _ => hm _

theorem error_price (δ c : ℝ) (n : ℕ) (hl : 0 ≤ δ) (hc : 0 ≤ c) (hc1 : 1 ≤ c) :
    2*(c^n*δ+c*((4*c)^n*δ)) ≤ (4*c)^(n+1)*δ := by
  have h : c^n ≤ (4*c)^n := pow_le_pow_left₀ hc (by linarith) _
  have hg : 1 ≤ c := hc1
  · have ha : c^n * δ ≤ c * ((4*c)^n * δ) :=
      (mul_le_mul_of_nonneg_right h hl).trans (le_mul_of_one_le_left (by positivity) hg)
    rw [pow_succ]
    linarith


/-- Only the changed shared factor needs a bound on separate inputs.
All remaining factors use Hilbert space operator bounds. -/
theorem Pattern.pair_error (p : Pattern n)
    {V : Matrix I I ℝ} {R : Matrix I (I × I) ℝ}
    (hc : 1 ≤ c) (hδ : 0 ≤ δ) (hu : Cost U c) (ht : Cost T c)
    (hv : Cost V c) (hr : Cost R c)
    (du : Cost (U-V) δ) (dt : PairCost (T-R) δ) :
    PairCost (p.body U T - p.body V R) ((4*c)^n*δ) := by
  have hc0 : 0 ≤ c := zero_le_one.trans hc
  induction p with
  | nil =>
    intro x y
    rw [body,body,sub_self,zero_mulVec]
    exact (show en (0 : Tape I 0 → ℝ) = 0 by simp [en]).trans_le
      (mul_nonneg (by positivity) (en_nn _))
  | @left n p ih =>
    intro x y
    apply le_trans _ (mul_le_mul_of_nonneg_right (error_price δ c n hδ hc0 hc) (en_nn _))
    rw [body,body]
    exact link_error _ hv (p.cost hc0 hu ht) hc0 (by positivity) _
      (fun _ => du _) (fun i => ih (fun z => x (Match.cons i z)) y)
  | @right n p ih =>
    intro x y
    apply le_trans _ (mul_le_mul_of_nonneg_right (error_price δ c n hδ hc0 hc) (en_nn _))
    rw [body,body]
    exact link_error _ hv (p.cost hc0 hu ht) hc0 (by positivity) _
      (fun _ => du _) (fun i => ih x (fun z => y (Match.cons i z)))
  | @share n p ih =>
    intro x y
    apply le_trans _ (mul_le_mul_of_nonneg_right (error_price δ c n hδ hc0 hc) (en_nn _))
    rw [body,body]
    exact link_error _ hr (p.cost hc0 hu ht) hc0 (by positivity) _
      (fun z => dt (fun i => x (Match.cons i z.1)) (fun i => y (Match.cons i z.2)))
      (fun i => ih (fun z => x (Match.cons i.1 z)) (fun z => y (Match.cons i.2 z)))

end LogRank.Square
