import ParityValRaw
/-! Periodic replay to a *common* length. The second symbol of each original
word is retained; in particular, replay does not duplicate a first-symbol defect. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
variable {K : Type} [Field K] {z t : K} {n m ℓ : ℕ} [Fact ℓ.Prime]
  {D G E U V : ℤ} {p q p' q' : ℕ → ℤ} {x : Vec K}

def repeatCode (n : ℕ) (p : ℕ → ℤ) (i : ℕ) := p (i%n)

theorem repeat_block (z t : K) (G E : ℤ) (p q : ℕ → ℤ) (x : Vec K)
    (l n j : ℕ) (hj : j ≤ n) :
    walk z t G E (repeatCode n p) (repeatCode n q) x (l*n+j) =
    walk z t G E p q (walk z t G E (repeatCode n p) (repeatCode n q) x (l*n)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ,walk,walk,ih (by omega)]
    have h : (l*n+j)%n=j := by
      rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : j<n)]
    unfold repeatCode
    rw [h]

theorem Returns.repeated (h : Returns z t G E p q x n) (l : ℕ) :
    Returns z t G E (repeatCode n p) (repeatCode n q) x (l*n) := by
  induction l with
  | zero => exact ⟨1,by rw [zero_mul,walk,one_smul]⟩
  | succ l ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := h.scale a
    refine ⟨b*a,?_⟩
    rw [Nat.succ_mul,repeat_block _ _ _ _ _ _ _ _ _ _ le_rfl,ha,hb,smul_smul]

omit [Fact ℓ.Prime] in
theorem WordData.repeated (h : WordData ℓ G E U V p q) (n : ℕ) :
    WordData ℓ G E U V (repeatCode n p) (repeatCode n q) :=
  ⟨h.two,h.g,h.e,h.num,h.den,fun i => h.all (i%n)⟩

theorem WordData.no_distinct (H : WordData ℓ G E U V p q) (H' : WordData ℓ G E U V p' q')
    (ht : Transcendental ℤ t) (hn : 2≤n) (hm : 2≤m) (hD : (D:K)≠0)
    (hw : ∀j, D ∣ p j - G ∧ D ∣ q j) (hw' : ∀j, D ∣ p' j - G ∧ D ∣ q' j)
    (h1 : p 1=p' 1) (h2 : q 1=q' 1) (hv : (((q 0-q' 0)/D:ℤ) : ZMod ℓ)≠0)
    (hfirst : hit (G:K) E (p 0-p' 0:ℤ) (q 0-q' 0:ℤ) x=0)
    (hx : OnCut (slope K G E U V) x) (ha : x.1=1)
    (hl : Returns z t G E p q x n) (hl' : Returns z t G E p' q' x m) : False := by
  let u := fun j => (p (j%n)-p' (j%m))/D
  let v := fun j => (q (j%n)-q' (j%m))/D
  have hp (j : ℕ) : D*u j=p (j%n)-p' (j%m) := by
    rw [mul_comm]
    apply Int.ediv_mul_cancel
    simpa only [sub_sub_sub_cancel_right] using dvd_sub (hw (j%n)).1 (hw' (j%m)).1
  have hq (j : ℕ) : D*v j=q (j%n)-q' (j%m) := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel (dvd_sub (hw (j%n)).2 (hw' (j%m)).2)
  have hz : hit (G:K) E (u 0) (v 0) x=0 := by
    apply mul_left_cancel₀ hD
    rw [mul_zero, ← hfirst]
    have a := hp 0
    have b := hq 0
    simp only [Nat.zero_mod] at a b
    rw [←a,←b,Int.cast_mul,Int.cast_mul]
    unfold hit
    ring
  have hmn : 3≤m*n := le_trans (by decide : 3≤2*2) (Nat.mul_le_mul hm hn)
  have hs := hl'.repeated n
  rw [Nat.mul_comm n m] at hs
  refine (H.repeated n).no_loop (H'.repeated m) ht hmn hD (u:=u) (v:=v)
    (fun j => ?_) (fun j => ?_) ?_ ?_ ?_ hz hx ha (hl.repeated m) hs
  · rw [hp];unfold repeatCode;ring
  · rw [hq];unfold repeatCode;ring
  · simpa only [v,Nat.zero_mod] using hv
  · simp [u,Nat.mod_eq_of_lt (by omega : 1<n),Nat.mod_eq_of_lt (by omega : 1<m),h1]
  · simp [v,Nat.mod_eq_of_lt (by omega : 1<n),Nat.mod_eq_of_lt (by omega : 1<m),h2]

#print axioms WordData.no_distinct
end MAIS.CoinLine.Parity.Val
