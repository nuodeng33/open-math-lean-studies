import PeriodReading

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}
variable {V : Type*} {Q : Form V} {u v : V}


theorem seed (b : basis Q p) (a j : ℕ) (q : ℤ) :
    ∃ u v k, nullRow p a j q ((p:ℤ)^gap p j q) (Q.norm u) k ∧
                 (p:ℤ) ∣ Q.pair u v-1 := by
  obtain ⟨t,ht⟩ := make_row p a j q
  obtain ⟨u,v,hs,hv⟩ := flexible b t (a+gap p j q)
  have hz : (p:ℤ)^(a+gap p j q) ∣ Q.norm u-t :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) hs
  obtain ⟨j₁,h1⟩ := hz
  refine ⟨u,v,(p:ℤ)^j*j₁,?_,hv⟩
  unfold nullRow at ht ⊢
  rw [pow_add] at h1
  linear_combination ht+(p:ℤ)^j*h1

theorem attains (b : basis Q p) (d : cost p a j q < a) :
    ∃ u k, nullRow p a j q ((p:ℤ)^gap p j q) (Q.norm u) k ∧
       ∀ i, pairing Q p a j q ((p:ℤ)^gap p j q) k u i ↔ i ≤ cost p a j q := by
  obtain ⟨u,v,k,h,hv⟩ := seed b a j q
  refine ⟨u,k,h,fun i => ⟨fun w => sharp d (upper hv w),fun hi => ?_⟩⟩
  have hl := lower h
  have tr := pow_dvd_pow (p:ℤ) hi
  exact ⟨dvd_trans tr hl.1,fun x => dvd_trans tr (hl.2.1 x),dvd_trans tr hl.2.2⟩

end Period
