import TransitJoin

namespace Transit
variable {V : Type*} [AddCommGroup V]
variable {Q : Form ℤ V} {D : Submodule ℤ V} {x : V} {m n : ℤ}

theorem patch (cop : IsCoprime m n) (h : slot Q D x m) (g : slot Q D x n) :
    slot Q D x (m*n) := by
  obtain ⟨i,hi,j,hj,r,s⟩ := h
  obtain ⟨a,ha,b,hb,t,z⟩ := g
  obtain ⟨u,hu,d,e,hd,he⟩ := two_congruences cop hi ha
  obtain ⟨v,hv,f,l,hf,hl⟩ := two_congruences cop hj hb
  have h1 : m ∣ Q.q (x+u) ∧ IsCoprime m (Q.b (x+u) v) := by
    rw [hd,hf,←add_assoc]
    exact preserve_both j f d r s
  have h2 : n ∣ Q.q (x+u) ∧ IsCoprime n (Q.b (x+u) v) := by
    rw [he,hl,←add_assoc]
    exact preserve_both b l e t z
  exact ⟨u,hu,v,hv,cop.mul_dvd h1.1 h2.1,h1.2.mul_left h2.2⟩

theorem one : slot Q D x 1 := by
  exact ⟨0,D.zero_mem,0,D.zero_mem,one_dvd _,isCoprime_one_left⟩

theorem simultaneous {d : ℕ} (hd : d≠0)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → slot Q D x p) : slot Q D x d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases e : d=1
    · subst d; simpa only [Nat.cast_one] using (one (D:=D) (Q:=Q) (x:=x))
    obtain ⟨p,hp,u,hu⟩ := Nat.exists_prime_and_dvd (show d≠1 from e)
    have hu0 : u≠0 := by intro hh; rw [hu,hh,mul_zero] at hd; exact hd rfl
    have hl : u<d := by
      rw [hu]
      simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hu0)
    have hs := ih u hl hu0 (fun q hq r => h q hq (dvd_trans r ⟨p,by rw [hu,mul_comm]⟩))
    have hg := h p hp ⟨u,hu⟩
    rw [hu,Nat.cast_mul]
    by_cases hdv : p ∣ u
    · exact prime_step hs (by exact_mod_cast hdv)
    exact patch (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr hdv)) hg hs

end Transit
