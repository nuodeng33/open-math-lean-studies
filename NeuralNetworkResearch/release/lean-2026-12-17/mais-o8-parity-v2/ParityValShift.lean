import ParityValJet
/-! Polarization over the original field, before valuation or reduction. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra F L]
  {z t d : K} {Z T a b c : L} {n : ℕ} {D G E : ℤ}
  {p q p' q' u v : ℕ → ℤ} {x : Vec K} {y : Vec L}


theorem step_affine (z t : K) (G E p q : ℤ) (x y : Vec K) (a b : K) :
    step z t G E p q (a • x + b • y) =
      a • step z t G E p q x + b • step z t G E p q y := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [step,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul] <;> ring

theorem walk_affine (z t : K) (G E : ℤ) (p q : ℕ → ℤ) (x y : Vec K) (a b : K) (n : ℕ) :
    walk z t G E p q (a • x + b • y) n =
      a • walk z t G E p q x n + b • walk z t G E p q y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk,ih,step_affine,walk,walk]

theorem Returns.scale (h : Returns z t G E p q x n) (a : K) :
    Returns z t G E p q (a • x) n := by
  obtain ⟨r,hr⟩ := h
  have hh := walk_affine z t G E p q x x a 0 n
  simp only [zero_smul,add_zero,hr,smul_comm a r] at hh
  exact ⟨r,hh⟩

def shiftStep (z t : K) (G E p q u v : ℤ) (w x : Vec K) : Vec K :=
  step z t G E p q w + (t*hit (G:K) E u v x,(u:K)*x.1,(v:K)*x.1)

def shift (z t : K) (G E : ℤ) (p q p' q' u v : ℕ → ℤ) (x : Vec K) : ℕ → Vec K
  | 0 => 0
  | j+1 => shiftStep z t G E (p j) (q j) (u j) (v j)
      (shift z t G E p q p' q' u v x j) (walk z t G E p' q' x j)

theorem step_shift {p q p' q' u v : ℤ} (hp : p=p'+D*u) (hq : q=q'+D*v)
    (z t : K) (G E : ℤ) (w x : Vec K) :
    step z t G E p q ((D:K) • w + x) =
      (D:K) • shiftStep z t G E p q u v w x + step z t G E p' q' x := by
  rw [hp,hq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [step,shiftStep,hit,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
      smul_eq_mul,Int.cast_add,Int.cast_mul] <;> ring

theorem walk_shift (hp : ∀ j, p j=p' j+D*u j) (hq : ∀ j, q j=q' j+D*v j)
    (z t : K) (G E : ℤ) (x : Vec K) (n : ℕ) :
    walk z t G E p q x n =
      (D:K) • shift z t G E p q p' q' u v x n + walk z t G E p' q' x n := by
  induction n with
  | zero => simp [walk,shift]
  | succ n ih => rw [walk,ih,step_shift (hp _) (hq _),shift];rfl

theorem shift_multiple (hp : ∀ j, p j=p' j+D*u j) (hq : ∀ j, q j=q' j+D*v j)
    (hd : (D:K)≠0) (h₁ : Returns z t G E p q x n) (h₂ : Returns z t G E p' q' x n) :
    ∃ c : K, shift z t G E p q p' q' u v x n = c • x := by
  obtain ⟨a,ha⟩ := h₁
  obtain ⟨b,hb⟩ := h₂
  have he := walk_shift hp hq z t G E x n
  rw [ha,hb] at he
  refine ⟨(D:K)⁻¹*(a-b),?_⟩
  rw [mul_smul,sub_smul,sub_eq_iff_eq_add.mpr he,inv_smul_smul₀ hd]

#print axioms Returns.scale
#print axioms shift_multiple

end MAIS.CoinLine.Parity.Val
