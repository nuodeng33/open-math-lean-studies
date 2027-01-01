import PowerSlotsKernel

namespace PowerSlots

variable {I J K : Type} [Field K] [DecidableEq I]

def Locked (T : Box I J K →ₗ[K] Box I J K) : Prop :=
  Keeps T 0 0 ∧ ∀ (i : I) (j : J),
    Keeps T (ray i j 1) (ray i j 1) ∧
    Keeps T (ray i j (-1)) (ray i j (-1))

variable {T : Box I J K →ₗ[K] Box I J K}

theorem graph_pair (h : Locked T) (i : I) (j : J) (y : J → K) :
    let x : I → K := Pi.single i (y j)
    (T (x,0)).1 = Pi.single i ((T (x,0)).2 j + (T (0,y)).2 j) ∧
    (T (x,0)).1 i = -((T (x,0)).2 j + -(T (0,y)).2 j) := by
  let x : I → K := Pi.single i (y j)
  have hp := (h.2 i j).1 y
  have hm := (h.2 i j).2 (-y)
  have ea : ray i j 1 y = x := by simp [x,ray]
  have eb : ray i j (-1) (-y) = x := by simp [x,ray]
  have en : T (0,-y) = -T (0,y) := by rw [← map_neg]; simp
  rw [ea,(keeps_split T h.1 x y).1,(keeps_split T h.1 x y).2] at hp
  rw [eb,(keeps_split T h.1 x (-y)).1,(keeps_split T h.1 x (-y)).2,en] at hm
  exact ⟨by simpa [ray] using hp, by simpa [ray] using congrFun hm i⟩

variable [CharZero K]

theorem graph_cross (h : Locked T) (i : I) (j : J) (y : J → K) :
    (T (Pi.single i (y j),0)).2 j = 0 ∧
    (T (Pi.single i (y j),0)).1 = Pi.single i ((T (0,y)).2 j) := by
  obtain ⟨ha,hb⟩ := graph_pair h i j y
  rw [ha, Pi.single_eq_same] at hb
  have hz : (T (Pi.single i (y j),0)).2 j = 0 := by
    apply (mul_eq_zero.mp (show (2:K) * (T (Pi.single i (y j),0)).2 j = 0 from
      by linear_combination hb)).resolve_left
    exact two_ne_zero
  rw [hz, zero_add] at ha
  exact ⟨hz,ha⟩

end PowerSlots
