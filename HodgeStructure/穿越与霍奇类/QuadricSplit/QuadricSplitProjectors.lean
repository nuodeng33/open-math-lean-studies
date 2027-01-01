import QuadricSplitOrder

namespace QuadricSplit

variable {R : Type*} [Ring R] {ι x y z : R}

def proj (u w : R) := u*(1+w)

variable {u w : R}

theorem projector_pair (hu : u+u=1) : proj u w + proj u (-w) = 1 := by
  unfold proj
  rw [←mul_add,show (1:R)+w+(1+ -w)=1+1 by abel,mul_add,mul_one,hu]

theorem projector_eigen (hc : ∀ y, Commute u y) (hw : w*w=1) :
    w*proj u w = proj u w := by
  unfold proj
  rw [←mul_assoc,(hc _).symm.eq,mul_assoc,mul_add,mul_one,hw,add_comm w]

theorem projector_commutes (hc : ∀ y, Commute u y)
    (h : Commute z w) : Commute z (proj u w) :=
  (hc _).symm.mul_right ((Commute.one_right z).add_right h)

theorem projector_idem (hu : u+u=1) (hc : ∀ y, Commute u y) (hw : w*w=1) :
    proj u w * proj u w = proj u w := by
  conv => lhs; lhs; unfold proj
  rw [mul_assoc,add_mul,one_mul,projector_eigen hc hw,mul_add,←add_mul,hu,one_mul]

theorem projector_zero (hc : ∀ y, Commute u y) (hw : w*w=1) :
    proj u (-w) * proj u w = 0 := by
  conv => lhs; lhs; unfold proj
  rw [mul_assoc,add_mul,one_mul,neg_mul,projector_eigen hc hw,add_neg_cancel,mul_zero]

theorem clipped_third {m : ℕ} (hm : 3 ≤ m) {L : List R}
    (hi : ScalarI ι) (f : Frame L) (h : Normal z L)
    (hs : squareThrough m x z y) (hu : u+u=1) (hc : ∀ v, Commute u v) :
    let l := residue ι z L
    let p := proj u l
    let q := proj u (-l)
    p+q = 1 ∧ p*p=p ∧ q*q=q ∧ q*p=0 ∧ p*q=0 ∧
    (∀ v ∈ z::L, Commute v p ∧ Commute v q) ∧
    z*p=volume ι L*p ∧ z*q = -(volume ι L*q) := by
  dsimp only
  have hs' := residue_root hi f h (next_square hm hs)
  have hb : (-residue ι z L)*(-residue ι z L)=1 := by rw [neg_mul_neg,hs']
  refine ⟨projector_pair hu,projector_idem hu hc hs',projector_idem hu hc hb,
    projector_zero hc hs',?_,?_,?_,?_⟩
  · simpa only [neg_neg] using projector_zero hc hb
  · intro v hv
    have a := residue_commutes hi f h v hv
    exact ⟨projector_commutes hc a,projector_commutes hc a.neg_right⟩
  · conv => lhs; lhs; rw [←residue_reconstruct (z := z) hi f]
    rw [mul_assoc,projector_eigen hc hs']
  · have ht := projector_eigen hc hb
    rw [neg_mul,neg_eq_iff_eq_neg] at ht
    conv => lhs; lhs; rw [←residue_reconstruct (z := z) hi f]
    rw [mul_assoc,ht,mul_neg]

end QuadricSplit
