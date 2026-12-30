import OnlyOrbitMaps

namespace OnlyOrbit

variable (s : Case) (F : Type*) [Field F] (ι G : Type*)

structure Input where
  support : List ι
  label : ι → Label s
  rowMap : ι → F
  signal : ι → F
  angle : G → F
  preserve : compatible label rowMap
  inv : residue label signal angle

variable {s F ι G}

def answer (a : Input s F ι G) : F := read a.support a.rowMap a.signal

theorem succeeds (l : List (Input s F ι G)) (h : (l.map answer).sum ≠ 0) :
    ∃ a ∈ l, answer a ≠ 0 ∧ ∀ g, a.angle g = 1 := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    by_cases t : answer a = 0
    · simp only [List.map_cons,List.sum_cons,t,zero_add] at h
      obtain ⟨b,i,q,j⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ i,q,j⟩
    · exact ⟨a,by simp,t,detected a.preserve a.inv t⟩

def limit (s : Case) := if s = .last then p s else 2*p s

theorem divisors (s : Case) : ∀ n ∈ List.range (limit s + 1),
    n ∣ limit s → n ≠ 1 → n ≠ 2 → n ≠ p s →
    s ≠ .last ∧ n = 2*p s := by
  cases s <;> simp only [limit,p] <;> decide

theorem necessary (l : List (Input s F ι G)) (degree : Input s F ι G → ℕ)
    (possible : ∀ a ∈ l, (∀ g, a.angle g = 1) → degree a ∣ limit s ∧
      degree a ≠ 1 ∧ degree a ≠ 2 ∧ degree a ≠ p s)
    (h : (l.map answer).sum ≠ 0) :
    s ≠ .last ∧ ∃ a ∈ l, degree a = 2*p s ∧ answer a ≠ 0 := by
  obtain ⟨a,i,n,k⟩ := succeeds l h
  obtain ⟨d,q,u,t⟩ := possible a i k
  have g : 0 < limit s := by cases s <;> decide
  have sz := Nat.le_of_dvd g d
  have x := divisors s (degree a) (List.mem_range.mpr (by omega)) d q u t
  exact ⟨x.1,a,i,x.2,n⟩

end OnlyOrbit
