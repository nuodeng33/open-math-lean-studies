import KSFinalOddTensor

namespace KSFinal
noncomputable section
namespace OddLie


open Standard
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : Family ℚ I (Matrix J J ℚ)) {a b : ℕ}


omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Dcomm (q : Mixed I J a b) (X Y : Matrix J J ℚ) :
    D q (X*Y-Y*X) = D (D q Y) X - D (D q X) Y := by
  funext i
  exact action_commutator X Y (q i)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem Dzero (X : Matrix J J ℚ) : D (0:Mixed I J a b) X=0 := by
  funext i
  exact map_zero (linearTensor (n:=b) X)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem Ezero (X : Matrix I I ℚ) : E (0:Mixed I J a b) X=0 := by
  funext i j
  exact congrFun (map_zero (linearTensor (n:=a) X)) i

def turn (i k : I) :=
  (-2:ℚ) • (Matrix.single i k (F.ν k) - Matrix.single k i (F.ν i))

def diagonal (q : Mixed I J a b) := ∀ i k, i≠k → D q (F.E i*F.E k)=E q (turn F i k)

def detected (q : Mixed I J a b) := ∃ i k, i≠k ∧ E q (turn F i k)≠0

theorem stableD (q : Mixed I J a b) (hg : diagonal F q) : stable F (LinearMap.ker (D q)) := by
  intro i k hi X hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [Dcomm,hx,Dzero,hg i k hi,independent,hx,Ezero,sub_zero]

theorem mixed (q : Mixed I J a b) (hn : Fintype.card I%2=1)
    (hg : diagonal F q) (ht : detected F q) :
    Function.Injective ((D q).domRestrict (skew F)) := by
  apply injective_on_skew F _ hn (stableD F q hg) (closedD q)
  obtain ⟨i,k,hi,hk⟩ := ht
  exact ⟨i,k,hi,by rw [hg i k hi];exact hk⟩

theorem recover (q : Mixed I J a b) (hn : Fintype.card I%2=1)
    (hg : diagonal F q) (ht : detected F q)
    (i k : I) (hi : i≠k) (X : Matrix J J ℚ) :
    X∈skew F ∧ D q X = E q (turn F i k) ↔ X=F.E i*F.E k := by
  have hm : F.E i*F.E k∈skew F := (rotations_in F _).mp (two_le F) i k hi
  constructor
  · rintro ⟨hx,he⟩
    have hh : (⟨X,hx⟩: skew F) = ⟨F.E i*F.E k,hm⟩ :=
      mixed F q hn hg ht (he.trans (hg i k hi).symm)
    exact congrArg Subtype.val hh
  rintro rfl
  exact ⟨hm,hg i k hi⟩

end OddLie
end
end KSFinal
