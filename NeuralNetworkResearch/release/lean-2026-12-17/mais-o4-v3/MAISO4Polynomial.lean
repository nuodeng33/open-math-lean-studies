import MAISO4SingleRow
/-! # Homogeneous coefficient witnesses for the dense sign test

A certificate uses ordinary natural-number arithmetic in the kernel.
The radix-21 Kronecker map is injective on homogeneous forms of degree
twenty in four variables. No unproved coefficient array or external
evaluation is trusted. -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

namespace Pack

structure Ex where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ

def Ex.idx (m : Ex) : ℕ := m.b + 21*m.c + 441*m.d
def Ex.deg (m : Ex) : ℕ := m.a + m.b + m.c + m.d
def Ex.val (m : Ex) (x y z w : ℝ) : ℝ := x^m.a * y^m.b * z^m.c * w^m.d
def Ex.join (m n : Ex) : Ex := ⟨m.a+n.a,m.b+n.b,m.c+n.c,m.d+n.d⟩

theorem Ex.bound {m : Ex} (h : m.deg = 20) : m.idx < 8821 := by
  unfold deg at h
  unfold idx
  omega

theorem Ex.inj {m n : Ex} (h : m.deg = 20) (h' : n.deg = 20)
    (he : m.idx = n.idx) : m = n := by
  unfold deg at h h'
  unfold idx at he
  have h₁ : m.d = n.d := by omega
  have h₂ : m.c = n.c := by omega
  have h₃ : m.b = n.b := by omega
  have h₄ : m.a = n.a := by omega
  cases m; cases n; simp_all

theorem Ex.join_idx (m n : Ex) : (m.join n).idx = m.idx + n.idx := by
  simp only [idx,join]; omega
theorem Ex.join_deg (m n : Ex) : (m.join n).deg = m.deg + n.deg := by
  simp only [deg,join]; omega
theorem Ex.join_val (m n : Ex) (x y z w : ℝ) :
    (m.join n).val x y z w = m.val x y z w * n.val x y z w := by
  simp only [val,join,pow_add]; ring

def B : ℕ := 2^256

structure Tag where
  code : ℕ
  mass : ℕ

def Tag.plus (p q : Tag) : Tag := ⟨p.code+q.code,p.mass+q.mass⟩
def Tag.times (p q : Tag) : Tag := ⟨p.code*q.code,p.mass*q.mass⟩
def Tag.mulN (n : ℕ) (p : Tag) : Tag := ⟨n*p.code,n*p.mass⟩
def Tag.raise (n : ℕ) (p : Tag) : Tag := ⟨p.code^n,p.mass^n⟩
def Tag.one : Tag := ⟨1,1⟩
def Tag.zero : Tag := ⟨0,0⟩

def Rep (x y z w : ℝ) (d : ℕ) (p : Tag) (t : ℝ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (m : α → Ex) (c : α → ℕ),
    (∀ i, (m i).deg = d) ∧
    p.code = ∑ i, c i * B^(m i).idx ∧
    p.mass = ∑ i, c i ∧
    t = ∑ i, (c i : ℝ) * (m i).val x y z w

section
variable {d e : ℕ} {P Q : Tag} {s t : ℝ}

theorem atom (m : Ex) (n : ℕ) :
    Rep x y z w m.deg ⟨n*B^m.idx,n⟩ (n * m.val x y z w) :=
  ⟨Unit,inferInstance,fun _ => m,fun _ => n,fun _ => rfl,by simp,by simp,by simp⟩

theorem Rep.plus (hp : Rep x y z w d P s) (hq : Rep x y z w d Q t) :
    Rep x y z w d (P.plus Q) (s+t) := by
  obtain ⟨α,ia,m,c,h,k,l,r⟩ := hp
  obtain ⟨β,ib,n,f,h',k',l',r'⟩ := hq
  refine ⟨α ⊕ β,inferInstance,Sum.elim m n,Sum.elim c f,?_,?_,?_,?_⟩
  · rintro (i|i); exact h i; exact h' i
  · simp [Tag.plus,Fintype.sum_sum_type,k,k']
  · simp [Tag.plus,Fintype.sum_sum_type,l,l']
  · simp [Fintype.sum_sum_type,r,r']

theorem Rep.times (hp : Rep x y z w d P s) (hq : Rep x y z w e Q t) :
    Rep x y z w (d+e) (P.times Q) (s*t) := by
  obtain ⟨α,ia,m,c,h,k,l,r⟩ := hp
  obtain ⟨β,ib,n,f,h',k',l',r'⟩ := hq
  refine ⟨α × β,inferInstance,fun i => (m i.1).join (n i.2),
    fun i => c i.1*f i.2,fun i => by rw [Ex.join_deg,h,h'],?_,?_,?_⟩
  · simp only [Tag.times,k,k',Fintype.sum_prod_type,Ex.join_idx,pow_add,Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  · simp only [Tag.times,l,l',Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
  · simp only [r,r',Fintype.sum_prod_type,Ex.join_val,Nat.cast_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring

theorem Rep.mulN (n : ℕ) (hp : Rep x y z w d P s) :
    Rep x y z w d (P.mulN n) ((n:ℝ)*s) := by
  obtain ⟨α,ia,m,c,h,k,l,r⟩ := hp
  exact ⟨α,ia,m,fun i=>n*c i,h,by simp [Tag.mulN,k,Finset.mul_sum,mul_assoc],
    by simp [Tag.mulN,l,Finset.mul_sum],by simp [r,Finset.mul_sum,mul_assoc]⟩

theorem Rep.raise (hp : Rep x y z w d P s) (n : ℕ) :
    Rep x y z w (d*n) (P.raise n) (s^n) := by
  induction n with
  | zero =>
    simpa [Tag.raise,Ex.val,Ex.deg,Ex.idx] using (atom (x:=x) (y:=y) (z:=z) (w:=w) ⟨0,0,0,0⟩ 1)
  | succ n ih =>
    simpa only [Nat.mul_succ,Tag.raise,pow_succ,Tag.times] using ih.times hp

end
end Pack

end
end MAIS.O4.Dense
