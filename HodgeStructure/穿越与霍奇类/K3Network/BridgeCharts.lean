import BridgeSeam

namespace KSBridge

variable {K R : Type*} [CommRing K] [Ring R] [Algebra K R]

theorem cleared (x y m : K) (hd : (x^2+y^2)*m = 1) {a b : R}
    (hab : a*b=(x*y)^2 • (1:R)) (hba : b*a=(x*y)^2 • (1:R)) :
    Seam (y^2*m) (x^2*m) a (m^2 • b) := by
  refine ⟨?_,?_,?_⟩
  · rw [←add_mul,add_comm,hd]
  · rw [mul_smul_comm,hab,smul_smul]
    congr 1
    ring
  · rw [smul_mul_assoc,hba,smul_smul]
    congr 1
    ring

theorem on_overlap (x y m p q : K) (hp : p*(y^2*m)=1) (hq : q*(x^2*m)=1)
    {a b g u : R} (ha : a=(x*y) • g) (hb : b=(x*y) • u)
    (hgu : g*u=1) (hug : u*g=1) :
    q • a=(q*(x*y)) • g ∧
    p • (m^2 • b)=(p*m^2*(x*y)) • u ∧
    (q • a)*(p • (m^2 • b))=1 ∧
    (p • (m^2 • b))*(q • a)=1 := by
  have one : q*(x*y)*(p*m^2*(x*y))=1 := by
    calc
      _ = p*(y^2*m)*(q*(x^2*m)) := by ring
      _ = _ := by rw [hp,hq,one_mul]
  have h₁ : q • a=(q*(x*y)) • g := by rw [ha,smul_smul]
  have h₂ : p • (m^2 • b)=(p*m^2*(x*y)) • u := by rw [hb,smul_smul,smul_smul]
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [h₁,h₂,smul_mul_assoc,mul_smul_comm,hgu,smul_smul,one,one_smul]
  · rw [h₁,h₂,smul_mul_assoc,mul_smul_comm,hug,smul_smul,
      mul_comm (p*m^2*(x*y)),one,one_smul]

theorem actual_charts (x y m : K) (hd : (x^2+y^2)*m=1) {a b : R}
    (hab : a*b=(x*y)^2 • (1:R)) (hba : b*a=(x*y)^2 • (1:R)) :
    let e := y^2*m
    let h := x^2*m
    let c := m^2 • b
    ((e • (1:R))*(e • (1:R)) + a*c = e • (1:R) ∧
      (e • (1:R))*a + a*(h • (1:R)) = a ∧
      c*(e • (1:R)) + (h • (1:R))*c = c ∧
      c*a + (h • (1:R))*(h • (1:R)) = h • (1:R)) ∧
    (∀ p : K, p*e=1 → (e • (1:R)) + a*(p • c) = 1 ∧
      c + h • (p • c) = p • c ∧
      (p • c)*(e • (1:R)) = c ∧
      (p • c)*a = h • (1:R)) ∧
    (∀ q : K, q*h=1 → (h • (1:R)) + c*(q • a) = 1 ∧
      a + e • (q • a) = q • a ∧
      (q • a)*(h • (1:R)) = a ∧
      (q • a)*c = e • (1:R)) := by
  have t := cleared x y m hd hab hba
  exact ⟨blocks t,pos_frame t,neg_frame t⟩

end KSBridge
