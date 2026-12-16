import ParityValReduce
/-! The two genuine products over the initial field. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra F L]
  {z t d : K} {Z T a b c : L} {n : ℕ} {D G E : ℤ}
  {p q p' q' u v : ℕ → ℤ} {x : Vec K} {y : Vec L}


namespace Place
variable {P : Place K L} {δ : L} {α β : L}

def Named (y : Vec L) := (y.1=1 ∧ y.2.2=0) ∨ y.2.2=1

theorem normalize (hd : P.Red d δ) (ha : x.1=1) (hx : OnCut d x) :
    ∃ (k : K) (y : Vec L), P.VRed (k • x) y ∧ Named y := by
  by_cases hc : P.Red x.2.2 0
  · refine ⟨1,(1,0,0),?_,.inl ⟨rfl,rfl⟩⟩
    rw [one_smul]
    refine ⟨ha.symm ▸ P.red_one,?_,hc⟩
    rw [show x.2.1=d*x.2.2 from hx]
    simpa only [mul_zero] using hd.mul hc
  · have hn : x.2.2≠0 := fun he => hc (by rw [he];exact P.red_zero)
    have hu : x.2.2⁻¹∈P.V := by
      by_contra h
      have hz := P.inv_zero_of_out h
      rw [inv_inv] at hz
      exact hc hz
    obtain ⟨a,h⟩ := P.reduce hu
    refine ⟨x.2.2⁻¹,(a,δ,1),?_,.inr rfl⟩
    change P.Red (x.2.2⁻¹*x.1) a ∧ P.Red (x.2.2⁻¹*x.2.1) δ ∧ P.Red (x.2.2⁻¹*x.2.2) 1
    rw [ha,mul_one,show x.2.1=d*x.2.2 from hx,mul_left_comm,inv_mul_cancel₀ hn,mul_one]
    exact ⟨h,hd,P.red_one⟩

theorem Common.finite_loop (H : Common P G E t T p q) (H' : Common P G E t T p' q')
    (hz : P.Red z Z) (hs : Spec F Z T (G:L) α β) (hd : P.Red d δ)
    (hδ : δ≠0) (had : δ∈algebraicClosure F L) (hn : 2≤n)
    (hD : (D:K)≠0) (hp : ∀ j, p j=p' j+D*u j) (hq : ∀ j, q j=q' j+D*v j)
    (hv : (v 0:L)≠0) (hu₁ : u 1=0) (hv₁ : v 1=0)
    (hfirst : Val.hit (G:K) E (u 0) (v 0) x=0)
    (hx : OnCut d x) (ha : x.1=1)
    (hl : Returns z t G E p q x n) (hl' : Returns z t G E p' q' x n) : False := by
  obtain ⟨k,y,hy,hname⟩ := normalize hd ha hx
  have hnm : y.1=1 ∨ y.2.2=1 := hname.imp_left And.left
  have hyc := hy.cut hd (show OnCut d (k • x) by
    change k*x.2.1=d*(k*x.2.2)
    rw [show x.2.1=d*x.2.2 from hx,mul_left_comm])
  obtain ⟨r,hr⟩ := hy.multiple (H.walk hz n hy) hnm (hl.scale k)
  obtain ⟨r',hr'⟩ := hy.multiple (H.shift H' hz u v n hy) hnm
    (shift_multiple hp hq hD (hl.scale k) (hl'.scale k))
  have hv' (i : ℕ) : (v i:L) ∈ algebraicClosure F L := intCast_mem _ _
  have hv₁' : (v 1:L)=0 := by rw [hv₁,Int.cast_zero]
  rcases hname with ⟨h₁,h₂⟩|h₂
  · exact vertical_impossible hs hn h₁ hyc h₂ hr hv' hv hv₁' hr'
  · have hz' : Val.hit (G:K) E (u 0) (v 0) (k • x)=0 := by
      unfold Val.hit at hfirst ⊢
      simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
      linear_combination k*hfirst
    have he := H.hit (u 0) (v 0) hy
    rw [hz'] at he
    exact oblique_impossible hs hn h₂ hyc hδ had H.e (intCast_mem _ _) hr
      (fun i => intCast_mem _ _) hv' (he.uniq P.red_zero) hv
      (by rw [hu₁, Int.cast_zero]) hv₁' hr'

theorem Common.finite_line (H : Common P G E t T p q)
    (hz : P.Red z Z) (hs : Spec F Z T (G:L) α β)
    (hd : P.Red d δ) (hδ : δ≠0) (hn : 0<n)
    (hu : OnCut d (Val.walk z t G E p q (ua K) n))
    (hv : OnCut d (Val.walk z t G E p q (ub d) n)) : False := by
  have h1 : P.VRed (ua K) (ua L) := ⟨P.red_one,P.red_zero,P.red_zero⟩
  have h2 : P.VRed (ub d) (ub δ) := ⟨P.red_zero,hd,P.red_one⟩
  exact finite_no_line hs hδ hn ((H.walk hz n h1).cut hd hu) ((H.walk hz n h2).cut hd hv)

#print axioms Common.finite_line
#print axioms Common.finite_loop

end Place
end MAIS.CoinLine.Parity.Val
