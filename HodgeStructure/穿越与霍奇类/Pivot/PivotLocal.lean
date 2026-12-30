import PivotPoint

namespace Pivot

variable {R k : Type*} [CommRing R] [CommRing k]

def reduce (π : R →+* k) (u : Pt R) : Pt k := ⟨π u.x,π u.y,π u.z⟩

theorem reduce_sub (π : R →+* k) (u v : Pt R) :
    reduce π (diff u v) = diff (reduce π u) (reduce π v) := by
  ext <;> simp [diff,reduce]

theorem reduce_det (π : R →+* k) (u v w : Pt R) :
    π (det u v w) = det (reduce π u) (reduce π v) (reduce π w) := by
  simp [det,reduce]

def test (π : R →+* k) : Prop := ∀ a : R, IsUnit (π a) → IsUnit a

theorem lift_full {π : R →+* k} (h : test π) (u v w : Pt R)
    (hd : IsUnit (det (reduce π u) (reduce π v) (reduce π w))) : full u v w := by
  apply full_of_unit
  apply h
  rwa [reduce_det]

def triple (u v w : Pt R) : Prop := ∀ t : Pt R, ∃ a b c : R,
  a+b+c=0 ∧ lin a b c u v w=t

theorem det_zero {u v w : Pt R} {a b c : R} (h : a+b+c=0) :
    det (diff u w) (diff v w) (lin a b c u v w) = 0 := by
  have hc : c=-(a+b) := by linear_combination h
  rw [hc]
  simp only [diff,det,lin]
  ring

theorem two_vectors (h k l a b c : R) (u v : Pt R) :
    det (lin h k 0 u v u) (lin l a 0 u v u) (lin b c 0 u v u)=0 := by
  simp only [det,lin,zero_mul,add_zero]
  ring

theorem triple_sub {u v w : Pt R} {a b c : R} (h : a+b+c=0) :
    lin a b c u v w = lin a b 0 (diff u w) (diff v w) (diff u w) := by
  have hc : c=-(a+b) := by linear_combination h
  rw [hc]
  ext <;> simp only [lin,diff] <;> ring

theorem three_fail [Nontrivial R] (u v w : Pt R) : ¬ triple u v w := by
  intro h
  obtain ⟨a,b,c,h1,he1⟩ := h ⟨1,0,0⟩
  obtain ⟨d,e,f,h2,he2⟩ := h ⟨0,1,0⟩
  obtain ⟨g,i,j,h3,he3⟩ := h ⟨0,0,1⟩
  rw [triple_sub h1] at he1
  rw [triple_sub h2] at he2
  rw [triple_sub h3] at he3
  have ht := two_vectors a b d e g i (diff u w) (diff v w)
  rw [he1,he2,he3] at ht
  simp [det] at ht

end Pivot
