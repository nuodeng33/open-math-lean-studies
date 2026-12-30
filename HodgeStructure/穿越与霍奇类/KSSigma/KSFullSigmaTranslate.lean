import KSFullSigmaReject

namespace KSDegree
open Complex KSSeed
open scoped Matrix
noncomputable section

theorem opDiff (M : LatticeMap) (a : Period) :
    Differentiable ℂ (fun p => op (M.pull a p)) :=
  ((stepAnalytic (M.indices a)).comp M.matrix.contDiff).differentiable (by simp)

def move (n : ℕ) (a : Period) := (n:ℂ)⁻¹ • displacement a

theorem reduces (n : ℕ) (hn : 0<n) (a : Period) :
    (n:ℂ) • move n a = displacement a := smul_inv_smul₀ (by exact_mod_cast hn.ne') _

theorem shiftSub (n : ℕ) (a b : Period) :
    move n (a-b) = move n a-move n b := by
  change (n:ℂ)⁻¹ • periods (a-b) = (n:ℂ)⁻¹ • periods a-(n:ℂ)⁻¹ • periods b
  rw [map_sub,smul_sub]

theorem timesPull (M : LatticeMap) (n : ℕ) (hn : 0<n) (b : Period) (z : Pair) :
    (join M (times n hn)).pull b z = M.pull (n • b) ((n:ℂ) • z) := rfl

theorem repeatPeriod (n : ℕ) (a : Period) :
    displacement (n • a) = (n:ℂ) • displacement a := by
  change periods (n • a) = (n:ℂ) • periods a
  rw [map_nsmul,Nat.cast_smul_eq_nsmul]

def alternate (M : LatticeMap) (n : ℕ) (w : Pair → Column) (a : Period) (z : Pair) :=
  M.pull (-a) ((n:ℂ) • z + displacement a) *ᵥ w (z+move n a)

theorem alternateAnalytic (M : LatticeMap) (n : ℕ) (w : Pair → Column)
    (h : ∀ i, Differentiable ℂ (fun p => w p i)) (a : Period) :
    Differentiable ℂ (alternate M n w a) :=
  ((opDiff M (-a)).comp ((differentiable_id.const_smul (n:ℂ)).add_const _)).clm_apply
    ((differentiable_pi.mpr h).comp (differentiable_id.add_const _))

theorem pullExchange (M : LatticeMap) (a b : Period) (z : Pair) :
    M.pull b z * M.pull (-a) (z+displacement a) =
    M.pull (-a) (z+displacement b+displacement a) * M.pull b (z+displacement a) := by
  have t : z + displacement a + displacement (-a) = z := by
    rw [add_assoc,←displace,add_neg_cancel]
    simp [displacement]
  have k := M.pullPlus b (-a) (z+displacement a)
  rw [t,add_comm b,M.pullPlus,add_right_comm z] at k
  exact k.symm

theorem translatedVector (M : LatticeMap) (n : ℕ) (hn : 0<n)
    {L : Line} {w : Pair → Column} (s : Vector (join M (times n hn)) L w)
    (a : Period) :
    Vector (join M (times n hn)) (L.translated (move n a)) (alternate M n w a) := by
  refine ⟨fun i => differentiable_pi.mp (alternateAnalytic M n w s.entire a) i,?_⟩
  intro b z
  have p := s.relation b (z+move n a)
  rw [timesPull,smul_add,reduces n hn] at p
  rw [timesPull,alternate,alternate,Matrix.mulVec_mulVec,pullExchange,←Matrix.mulVec_mulVec,
    p,Matrix.mulVec_smul,smul_add,repeatPeriod,add_right_comm z]
  rfl

theorem moved (M : LatticeMap) (n : ℕ) (hn : 0<n)
    (w : Pair → Column) (a b : Period) (z : Pair) :
    alternate M n w (a-b) (z+move n b) =
      M.pull b ((n:ℂ) • z) *ᵥ alternate M n w a z := by
  have t : displacement b + displacement (a-b) = displacement a := by
    rw [←displace,add_sub_cancel]
  rw [alternate,alternate,shiftSub,smul_add,reduces n hn,add_assoc,t,
    show z+move n b+(move n a-move n b) = z+move n a by abel,
    show -(a-b) = b+(-a) by abel,M.pullPlus,Matrix.mulVec_mulVec,
    add_assoc,←displace,add_neg_cancel]
  have r : displacement 0 = 0 := by simp [displacement]
  rw [r,add_zero]

end
end KSDegree