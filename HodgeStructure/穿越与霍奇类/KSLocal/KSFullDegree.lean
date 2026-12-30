import KSFullResidue

namespace KSKoszul
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
   {f g : R × R}

def wt : Fin 4 → ℕ := ![0,1,1,2]

def part (n : ℕ) (H : Both M) : Both M :=
    fun i j => if wt i + wt j = n then H i j else 0

def Pure (n : ℕ) (H : Both M) := part n H = H

theorem ofPart (n : ℕ) (H : Both M) : Pure n (part n H) := by
  funext i j
  simp only [part]; split <;> rfl

theorem Pure.vanish {n : ℕ} {H : Both M} (h : Pure n H)
    {i j : Fin 4} (z : wt i + wt j ≠ n) : H i j = 0 := by
  simpa only [part,ite_eq_right z] using congrFun (congrFun h.symm i) j

theorem Pure.sub {n : ℕ} {H Q : Both M} (h : Pure n H)
    (q : Pure n Q) : Pure n (H-Q) := by
  funext i j
  simp only [part,Pi.sub_apply]
  split
  · rfl
  · rename_i e
    rw [h.vanish e,q.vanish e,sub_zero]

theorem noInitial (f g : R × R) (H : Both M) : part 0 (product f g H) = 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [part,wt,product,D]

theorem row₀ (f g : R × R) (H : Both M) (j : Fin 4) :
  product f g H 0 j = -(D g (H 0) j) := rfl
theorem row₁ (f g : R × R) (H : Both M) (j : Fin 4) :
  product f g H 1 j = -(f.2 • H 0 j) + D g (H 1) j := rfl
theorem row₂ (f g : R × R) (H : Both M) (j : Fin 4) :
  product f g H 2 j = f.1 • H 0 j + D g (H 2) j := rfl
theorem row₃ (f g : R × R) (H : Both M) (j : Fin 4) :
  product f g H 3 j = f.1 • H 1 j + f.2 • H 2 j - D g (H 3) j := rfl

set_option maxHeartbeats 600000 in
theorem upOne (f g : R × R) (H : Both M) (n : ℕ) :
    product f g (part n H) = part (n+1) (product f g H) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [row₀,row₁,row₂,row₃,D,wt,part,eq_comm] <;>
    split_ifs <;> first | rfl | omega | simp_all

theorem liftDegree {n : ℕ} (h : Sequence f g M) (H : Both M)
    (hg : Pure (n+1) H) (hc : product f g H = 0) (hz : combined f g (H 3 3)) :
    ∃ B : Both M, Pure n B ∧ product f g B = H := by
  obtain ⟨A,e⟩ := (measured h H hc).mpr hz
  exact ⟨part n A,ofPart _ _,by rw [upOne,e,hg]⟩

theorem liftLower {n : ℕ} (h : Sequence f g M) (H : Both M)
    (hg : Pure (n+1) H) (hc : product f g H = 0) (hn : n < 3) :
    ∃ B : Both M, Pure n B ∧ product f g B = H := by
  apply liftDegree h _ hg hc
  rw [hg.vanish (show wt 3 + wt 3 ≠ n + 1 by change 4 ≠ n + 1; omega)]
  exact combinedZero _ _

theorem firstInjective (h : Sequence f g M) (H : Both M)
    (hg : Pure 0 H) (hc : product f g H = 0) : H = 0 := by
  have hz : combined f g (H 3 3) := by
    rw [hg.vanish (by decide)]
    exact combinedZero _ _
  obtain ⟨B,e⟩ := (measured h H hc).mpr hz
  rw [←hg,←e,noInitial]

end KSKoszul
