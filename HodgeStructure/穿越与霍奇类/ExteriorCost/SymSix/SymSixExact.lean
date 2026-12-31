import SymSixExamples

namespace SymCost

def Sharp (r m n : ℕ) : Prop :=
  (∃ w : Common 6 3 r m n, Uniform w) ∧
  ∀ {D k} {w : Common 6 3 r D k}, Uniform w → k%2=r%2 → LexMin D k m n

theorem copies_four (a : ℕ) : Possible (4*a) (10*a) (10*a) := by
  induction a with
  | zero => exact use_zero
  | succ a ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact combine_seed ih use_four

theorem optimum_zero (a : ℕ) : Sharp (4*a) (10*a) (10*a) :=
  ⟨seed_coverage (copies_four a),fun hw _ => common_zero hw⟩

theorem optimum_one (a : ℕ) (ha : 0<a) : Sharp (4*a+1) (10*a+6) (10*a+3) := by
  refine ⟨seed_coverage ?_,fun hw e => common_one hw (by omega)⟩
  rw [show 4*a+1=4*(a-1)+5 by omega,show 10*a+6=10*(a-1)+16 by omega,
    show 10*a+3=10*(a-1)+13 by omega]
  exact combine_seed (copies_four (a-1)) use_five

theorem optimum_two (a : ℕ) : Sharp (4*a+2) (10*a+6) (10*a+6) :=
  ⟨seed_coverage (combine_seed (copies_four a) use_two),fun hw _ => common_two hw⟩

theorem optimum_three (a : ℕ) : Sharp (4*a+3) (10*a+10) (10*a+7) :=
  ⟨seed_coverage (combine_seed (copies_four a) use_three),
    fun hw e => common_three hw (by omega)⟩

theorem repeated_prices (a : ℕ) :
    Sharp (4*a) (10*a) (10*a) ∧ Sharp (4*a+2) (10*a+6) (10*a+6) ∧
    Sharp (4*a+3) (10*a+10) (10*a+7) ∧ Sharp (4*a+5) (10*a+16) (10*a+13) := by
  refine ⟨optimum_zero a,optimum_two a,optimum_three a,?_⟩
  rw [show 4*a+5=4*(a+1)+1 by omega,show 10*a+16=10*(a+1)+6 by omega,
    show 10*a+13=10*(a+1)+3 by omega]
  exact optimum_one _ (by omega)

end SymCost
