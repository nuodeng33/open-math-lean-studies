import RibbonProjector
namespace KSRibbon
variable {R K : Type} [Ring R] [CommRing K] [Algebra K R] {u t : K}

theorem covector (D E : R) (z : K) (h : D*D=0)
    (hE : D*E+E*D=lam z • (1:R)) : (D*E)*(D*E)=lam z • (D*E) := by
  have H : (D*E)*D=lam z • D := by
    have j := congrArg (fun A : R => A * D) hE
    simpa only [add_mul,mul_assoc E D D,h,mul_zero,add_zero,smul_mul_assoc,one_mul] using j
  rw [← mul_assoc,H,smul_mul_assoc]

theorem image (D E : R) (z c : K) (h : D*D=0)
    (hE : D*E+E*D=lam z • (1:R)) (hv : c*lam z=1) :
    (c • (D*E))*(c • (D*E))=c • (D*E) ∧ lam z • (c • (D*E))=D*E := by
  constructor
  · rw [smul_mul_assoc,mul_smul_comm,covector D E z h hE,
     smul_smul c (lam z),hv,one_smul]
  · rw [smul_smul,mul_comm,hv,one_smul]

theorem regular {z k : K} {D : R} {P : R} (h : lam z • P=D)
    (hv : k*(1-z)=1) (a b : K) (w : z ∣ b-a) :
    ∃ r : K, phase P a b=a • (1:R)+r • D := by
  obtain ⟨d,hd⟩ := w
  refine ⟨d*k,?_⟩
  rw [← h]
  apply sat
  rw [hd,lam]
  calc
    z*d = z*d*(k*(1-z)) := by rw [hv,mul_one]
    _ = _ := by ring

def cleared (K : Type) [CommRing K] [Algebra K R] (D A : R) : Prop := ∃ a r : K, A=a • (1:R)+r • D
def regularized (D P : R) (u t z v w : K) : Prop :=
    cleared K D (leftA P t z v) ∧ cleared K D (rightA P t z v) ∧
    cleared K D (leftC P u t z w) ∧ cleared K D (rightC P u t z w)

theorem clear_one {P D : R} {z k : K} (ht : u*t=1)
    (h : lam z • P=D) (hv : k*(1-z)=1) :
    regularized D P u t z u t := by
  obtain ⟨a,b,c,d⟩ := small_side ht z
  refine ⟨⟨_,regular h hv _ _ a⟩,⟨_,regular h hv _ _ b⟩,⟨_,regular h hv _ _ c⟩,⟨_,regular h hv _ _ d⟩⟩

theorem clear_two {P D : R} {z k : K} (ht : u*t=1)
    (h : lam z • P=D) (hv : k*z=1) :
    regularized D P u t z t u := by
  obtain ⟨a,b,c,d⟩ := large_side ht z
  have h' : lam (1-z) • P=D := by rw [lam_flip,h]
  have hv' : k*(1-(1-z))=1 := by rw [sub_sub_cancel,hv]
  refine ⟨⟨_,regular h' hv' _ _ a⟩,⟨_,regular h' hv' _ _ b⟩,
    ⟨_,regular h' hv' _ _ c⟩,⟨_,regular h' hv' _ _ d⟩⟩

end KSRibbon