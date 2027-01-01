import JordanFrameLevel

namespace JordanFrame

variable {R : Type*} [CommRing R] {a k : ℕ}

def MatData (n D W H : Sq R k) (a h : ℕ) (c : R) :=
  W^h=0 ∧ Matrix.trace (D*W)=c ∧ ∀ t, Parameter t →
    (n+t*D)^a=0 ∧ (n+t*D)*(W+t*H)=(W+t*H)*(n+t*D)

theorem pair_all (R : Type*) [CommRing R] (hk : 2 ≤ k) :
    MatData (graph R (k+1) (move (k+1) k 1))
      (graph R (k+1) (rev k)) (graph R (k+1) (go k))
      (graph R (k+1) (back (k+1) k)) (k+1) 3 2 := by
  refine ⟨cube R hk,bridge_trace R hk,fun t ht => ⟨?_,?_⟩⟩
  · apply jet_vanish ht
    · rw [pow_succ,move_zero R (by omega) (by omega),zero_mul]
    · exact bridge_term R hk
  · rw [expand_pair ht,expand_pair ht,commute_base R hk,factor_case R hk,add_comm
      (graph R (k+1) (back (k+1) k) * _)]

theorem inner_all (R : Type*) [CommRing R] (hk : 2≤k) (ha : k+2≤a) :
    MatData (graph R k (move k k 1)) (graph R k (edge k))
      (graph R k (move k k 1)) (graph R k (edge k)) a k 1 := by
  refine ⟨move_zero R le_rfl (by omega),edge_trace R hk,fun t ht => ⟨?_,rfl⟩⟩
  apply jet_vanish ht
  · rw [show a=k+(a-k) by omega,pow_add,move_zero R le_rfl (by omega),zero_mul]
  · exact edge_term R hk ha

end JordanFrame
