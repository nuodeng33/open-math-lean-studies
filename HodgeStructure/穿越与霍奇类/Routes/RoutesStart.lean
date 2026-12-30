import RoutesWitness

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

theorem basic_sep {n : V} {z : ℤ} (g : ∃ v, M.b n v = 2) :
    apart M (start M) ⟨z,n,0⟩ := by
  obtain ⟨v,hv⟩ := g
  intro c l _ h w
  refine ⟨by simpa [start] using h, two_unit ?_⟩
  simpa only [start,M.b0,hv,mul_zero,zero_add] using w v

theorem basic_cost (hj : e ≤ j) {n : V} :
    period M a j ⟨f e,n,0⟩ e := by
  intro c
  constructor
  · intro h
    have z : c ∣ 2*f e := by simpa [read] using h.1
    have g : c ∣ f a*f e := h.2.1
    obtain ⟨y,hy⟩ := odd a
    have i := dvd_sub g (dvd_mul_of_dvd_left z y)
    rw [hy] at i
    convert i using 1
    ring
  · intro h
    refine ⟨?_,dvd_mul_of_dvd_right h _,fun _ => dvd_mul_of_dvd_left (dvd_trans h (f_le hj)) _⟩
    simpa [read] using (dvd_mul_of_dvd_right h 2)

def single (M : Room V) (a j e : ℕ) (x : Row V) : Prop :=
  null M a j x ∧ period M a j x e ∧ apart M (start M) x ∧
  pairing M a j (start M) x = -f (a+e)

theorem base (lo : (j+1)/2 ≤ e) (hi : e ≤ j)
    {n : V} (hn : M.q n = f (e+e-j)) (g : ∃ v, M.b n v = 2) :
    single M a j e ⟨f e,n,0⟩ := by
  refine ⟨?_,basic_cost hi,basic_sep g,?_⟩
  · simp only [null,hn,mul_zero,add_zero,←f_sum, pow_two,show j+(e+e-j)=e+e by omega]
  · rw [first,f_sum]

theorem first_table (M : Room V) (a : ℕ) (lo : (j+1)/2 ≤ e) (hi : e ≤ j) :
    ∃ x, single M a j e x := by
  obtain ⟨n,hq,hu⟩ := two_axes M (e+e-j)
  exact ⟨_,base lo hi hq hu⟩

end Routes
