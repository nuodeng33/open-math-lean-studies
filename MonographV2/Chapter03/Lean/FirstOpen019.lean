import FirstEliminant019

/-! A test on five coordinates for the open part of the original system.
No elimination certificate is assumed. The two exceptional hyperplanes
remain explicit in the unit-ideal criterion. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 30000
variable {K : Type} [Field K]

def equations (z : ℕ → K) : Prop :=
  ∀ t ∈ orig, evalSPoly 10 z (unpackSPoly 2502 t) = 0

private theorem agree_key {x y : ℕ → K} {d : ℕ}
    (agree : ∀ i, i < d → x i = y i) :
    ∀ n j k : ℕ, j+n ≤ d → evalMKey x n j k = evalMKey y n j k
  | 0,_,_,_ => rfl
  | n+1,j,k,h => by
    change x j^(k%32)*evalMKey x n (j+1) (k/32) = y j^(k%32)*evalMKey y n (j+1) (k/32)
    rw [agree j (by omega),agree_key agree n (j+1) (k/32) (by omega)]

theorem agree_eval {x y : ℕ → K} {d : ℕ}
    (agree : ∀ i, i < d → x i = y i) :
    ∀ t : Terms, evalSPoly d x t = evalSPoly d y t
  | [] => rfl
  | (k,c)::t => by
    change (c:K)*evalMKey x d 0 k + evalSPoly d x t =
      (c:K)*evalMKey y d 0 k + evalSPoly d y t
    rw [agree_key agree d 0 k (by omega),agree_eval agree t]

def initialFive (a : Fin 5 → K) (i : ℕ) : K := if h : i < 5 then a ⟨i,h⟩ else 0
def fromFive (a : Fin 5 → K) : ℕ → K := back (initialFive a) (U (initialFive a))

def FiveTest (a : Fin 5 → K) : Prop :=
  let z := fromFive a
  z 1 ≠ 0 ∧ D z ≠ 0 ∧ E z = 0 ∧ checked z (z 9) (slope z) 2

private theorem values {x y : ℕ → K} (h : ∀ i, i < 5 → x i = y i) (h₆ : x 6 = y 6) :
    U x = U y ∧ S x (U x) = S y (U y) ∧ R x (U x) = R y (U y) ∧ J x (U x) = J y (U y) := by
  have e (i : ℕ) : low x i = low y i := agree_eval h _
  have h₀ := h 0 (by decide)
  have h₁ := h 1 (by decide)
  have h₂ := h 2 (by decide)
  have h₃ := h 3 (by decide)
  have h₄ := h 4 (by decide)
  have u : U x = U y := by simp only [U,B,e,D,h₀,h₁,h₂,h₃,h₄]
  have s : S x (U x) = S y (U y) := by rw [S,S,e,h₂,u,h₁]
  have r : R x (U x) = R y (U y) := by rw [R,R,e,h₄,u,h₁]
  refine ⟨u,s,r,?_⟩
  rw [J,J,s,r,C,C,e,h₆,h₁]
  simp only [A,h₀,h₁,h₃]

theorem fromFive_values (a : Fin 5 → K) :
    let z := fromFive a
    z 5 = U z ∧ z 7 = S z (U z) ∧ z 8 = R z (U z) ∧ z 9 = J z (U z) := by
  apply values (x:=initialFive a) (y:=fromFive a)
  · intro i hi
    interval_cases i <;> rfl
  · rfl

private theorem reconstruct {z : ℕ → K} (ht : z 6=0)
    (tail : ∀ i, 10 ≤ i → z i=0)
    (v : z 5 = U z ∧ z 7 = S z (U z) ∧ z 8 = R z (U z) ∧ z 9 = J z (U z)) :
    fromFive (fun i => z i.val) = z := by
  let a : Fin 5 → K := fun i => z i.val
  have agree : ∀ i, i < 5 → initialFive a i = z i := by
    intro i hi
    simp [initialFive,hi,a]
  obtain ⟨u,s,r,c⟩ := values agree (by exact ht.symm)
  obtain ⟨hu,hs,hr,hc⟩ := v
  change fromFive a = _
  funext i
  by_cases large : 10 ≤ i
  · simp [fromFive,back,initialFive,tail i large,show ¬ i < 5 by omega,
      show i ≠ 5 by omega,show i ≠ 7 by omega,show i ≠ 8 by omega,show i ≠ 9 by omega]
  have hi : i ≤ 9 := by omega
  interval_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact u.trans hu.symm
  · exact ht.symm
  · exact s.trans hs.symm
  · exact r.trans hr.symm
  · exact c.trans hc.symm

variable [CharP K 31]

theorem open_equivalence :
    (∃ z : ℕ → K, equations z ∧ z 1 ≠ 0 ∧ D z ≠ 0) ↔ ∃ a : Fin 5 → K, FiveTest a := by
  constructor
  · rintro ⟨z,h,hx,hd⟩
    let y : ℕ → K := fun i => if i < 10 then z i else 0
    have hy : equations y := by
      intro t ht
      have a : ∀ i, i < 10 → y i = z i := by intro i hi; simp [y,hi]
      exact (agree_eval a _).trans (h t ht)
    have h₁ : start y 1 ≠ 0 := hx
    have h₂ : D (start y) ≠ 0 := hd
    obtain ⟨hh,hb⟩ := (eleven_rows y).mp hy
    have hs : High (start y) := by
      rw [←high_slice _ (start_six y) (y 6),line_through]
      exact hh
    have tail : ∀ i, 10 ≤ i → start y i = 0 := by
      intro i hi
      simp [start,line,y,show i ≠ 6 by omega,show i ≠ 9 by omega,show ¬ i<10 by omega]
    obtain ⟨e,v⟩ := (pivot_open _ h₁ h₂).mp hs
    refine ⟨fun i => start y i.val,?_⟩
    unfold FiveTest
    rw [reconstruct (start_six y) tail v]
    refine ⟨h₁,h₂,e,?_⟩
    apply (eliminated_rows _ _ _ 2 (show weightQ (start y) 2 ≠ 0 from h₂)).mp
    exact ⟨y 6,(bottom_iff _ _ _ _).mp (by rw [line_through];exact hb)⟩
  · rintro ⟨a,h⟩
    let z := fromFive a
    obtain ⟨hx,hd,he,hc⟩ := h
    have hh : High z := (pivot_open z hx hd).mpr ⟨he,fromFive_values a⟩
    have hz : z 6=0 := rfl
    obtain ⟨t,ht⟩ := (eliminated_rows z (z 9) (slope z) 2
      (show weightQ z 2 ≠ 0 from hd)).mpr hc
    exact ⟨line z (z 9) (slope z) t,(eleven_rows _).mpr
      ⟨(high_slice z hz t).mpr hh,(bottom_iff _ _ _ _).mpr ht⟩,hx,hd⟩

theorem five_criterion :
    (1:Poly) ∈ ideal ↔ ∀ (F : Type) [Field F] [CharP F 31] [Algebra (ZMod 31) F],
      (∀ z : ℕ → F, equations z → z 1 ≠ 0 ∧ D z ≠ 0) ∧ ¬ ∃ a : Fin 5 → F, FiveTest a := by
  rw [ideal_iff]
  constructor
  · intro h F _ _ _
    have bad : ¬ ∃ z : ℕ → F, equations z := fun e => h F (solution_iff.mp e)
    refine ⟨fun z he => (bad ⟨z,he⟩).elim,?_⟩
    intro ht
    obtain ⟨z,he,_⟩ := open_equivalence.mpr ht
    exact bad ⟨z,he⟩
  · intro h F _ _ _ hc
    obtain ⟨z,he⟩ := solution_iff.mpr hc
    exact (h F).2 (open_equivalence.mp ⟨z,he,(h F).1 z he⟩)

#print axioms agree_eval
#print axioms fromFive_values
#print axioms open_equivalence
#print axioms five_criterion
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut
