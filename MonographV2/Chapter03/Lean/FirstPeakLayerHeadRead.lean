import FirstPeakLayerScalar
import FirstPeakLayerPull
import FirstPeakLayerForms

/-! All eleven coefficients are extracted with their exact orders before any pivot is cleared. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000


variable {K : Type} [Field K] [CharZero K]
theorem read_sym (v : ℕ → K) {i : ℕ} (hi : i<42) :
    (entry i 0).read v=v (i+1) := by rw [read_entry _ _ _ hi (by decide),pow_zero,one_mul]

theorem read0 (v : ℕ → K) : exprHead0.read v=head0 v := by
  simp only [exprHead0,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 4<42),
    read_sym v (by decide : 5<42),
    read_sym v (by decide : 10<42),
    read_sym v (by decide : 11<42)]
  norm_num [head0]
theorem read1 (v : ℕ → K) : exprHead1.read v=head1 v := by
  simp only [exprHead1,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 3<42),
    read_sym v (by decide : 5<42),
    read_sym v (by decide : 7<42)]
  norm_num [head1]
theorem read2 (v : ℕ → K) : exprHead2.read v=head2 v := by
  simp only [exprHead2,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 1<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 5<42),
    read_sym v (by decide : 9<42),
    read_sym v (by decide : 10<42),
    read_sym v (by decide : 11<42)]
  norm_num [head2]
theorem read3 (v : ℕ → K) : exprHead3.read v=head3 v := by
  simp only [exprHead3,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 7<42),
    read_sym v (by decide : 10<42),
    read_sym v (by decide : 11<42)]
  norm_num [head3]
theorem read4 (v : ℕ → K) : exprHead4.read v=head4 v := by
  simp only [exprHead4,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 1<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 3<42),
    read_sym v (by decide : 5<42),
    read_sym v (by decide : 8<42),
    read_sym v (by decide : 9<42),
    read_sym v (by decide : 10<42),
    read_sym v (by decide : 11<42)]
  norm_num [head4]
theorem read5 (v : ℕ → K) : exprHead5.read v=head5 v := by
  simp only [exprHead5,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 3<42),
    read_sym v (by decide : 8<42)]
  norm_num [head5]
theorem read6 (v : ℕ → K) : exprHead6.read v=head6 v := by
  simp only [exprHead6,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 3<42),
    read_sym v (by decide : 8<42),
    read_sym v (by decide : 9<42),
    read_sym v (by decide : 10<42),
    read_sym v (by decide : 11<42)]
  norm_num [head6]
theorem read7 (v : ℕ → K) : exprHead7.read v=head7 v := by
  simp only [exprHead7,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 1<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 3<42),
    read_sym v (by decide : 4<42),
    read_sym v (by decide : 5<42),
    read_sym v (by decide : 6<42),
    read_sym v (by decide : 8<42),
    read_sym v (by decide : 9<42),
    read_sym v (by decide : 10<42),
    read_sym v (by decide : 11<42),
    read_sym v (by decide : 12<42),
    read_sym v (by decide : 13<42)]
  norm_num [head7]
theorem read8 (v : ℕ → K) : exprHead8.read v=head8 v := by
  simp only [exprHead8,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 3<42),
    read_sym v (by decide : 6<42),
    read_sym v (by decide : 8<42)]
  norm_num [head8]
theorem read9 (v : ℕ → K) : exprHead9.read v=head9 v := by
  simp only [exprHead9,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 1<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 3<42),
    read_sym v (by decide : 5<42),
    read_sym v (by decide : 8<42),
    read_sym v (by decide : 9<42),
    read_sym v (by decide : 10<42),
    read_sym v (by decide : 11<42)]
  norm_num [head9]
theorem read10 (v : ℕ → K) : exprHead10.read v=head10 v := by
  simp only [exprHead10,Expr.read_mul,Expr.read_add,num_read,
    read_sym v (by decide : 0<42),
    read_sym v (by decide : 2<42),
    read_sym v (by decide : 3<42),
    read_sym v (by decide : 6<42),
    read_sym v (by decide : 8<42),
    read_sym v (by decide : 9<42),
    read_sym v (by decide : 10<42),
    read_sym v (by decide : 11<42)]
  norm_num [head10]

variable {A F : Type} [CommRing A] [IsDomain A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]

def Equations (x : ℕ → F) :=
    x 0^0*(J 7).read x=0 ∧
    x 0^2*(J 6).read x=0 ∧
    x 0^0*(J 5).read x=0 ∧
    x 0^0*(J 3).read x=0 ∧
    x 0^0*(R 11).read x=0 ∧
    x 0^2*(R 10).read x=0 ∧
    x 0^0*(delta9).read x=0 ∧
    x 0^0*(delta7).read x=0 ∧
    x 0^2*(R 6).read x=0 ∧
    x 0^0*(R 5).read x=0 ∧
    x 0^0*(R 3).read x=0

theorem read_all {x : ℕ → A} {φ : A →ₐ[ℚ] F} {ψ : A →ₐ[ℚ] K}
    (h : Link x φ ψ) (e : Equations (φ ∘ x)) : Heads (ψ ∘ x) := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := e
  exact ⟨(read0 _).symm.trans (h.obtain_head 0 7 (by decide) 6 _ _ _ shape0 h0),
    (read1 _).symm.trans (h.obtain_head 2 2 (by decide) 3 _ _ _ shape1 h1),
    (read2 _).symm.trans (h.obtain_head 0 6 (by decide) 30 _ _ _ shape2 h2),
    (read3 _).symm.trans (h.obtain_head 0 5 (by decide) 45 _ _ _ shape3 h3),
    (read4 _).symm.trans (h.obtain_head 0 6 (by decide) 54 _ _ _ shape4 h4),
    (read5 _).symm.trans (h.obtain_head 2 1 (by decide) 27 _ _ _ shape5 h5),
    (read6 _).symm.trans (h.obtain_head 0 5 (by decide) 810 _ _ _ shape6 h6),
    (read7 _).symm.trans (h.obtain_head 0 7 (by decide) 810 _ _ _ shape7 h7),
    (read8 _).symm.trans (h.obtain_head 2 2 (by decide) 81 _ _ _ shape8 h8),
    (read9 _).symm.trans (h.obtain_head 0 6 (by decide) 810 _ _ _ shape9 h9),
    (read10 _).symm.trans (h.obtain_head 0 5 (by decide) 2430 _ _ _ shape10 h10)⟩

#print axioms read_all
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
