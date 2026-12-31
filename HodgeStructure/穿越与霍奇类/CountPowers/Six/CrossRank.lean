import QuadraticRows

namespace SixRows

abbrev Correct (p q z : ℕ) : Prop :=
  (p=2 ∧ q=1 ∧ z=1) ∨ (p=1 ∧ q=2 ∧ z=1) ∨
  (p=0 ∧ q=1 ∧ z=0) ∨ (p=1 ∧ q=0 ∧ z=0)

def types (p q z : ℕ) : List ℕ :=
  [ p*q*(1-z),
    p*q*z + (p*(2-q)+(2-p)*q)*(1-z),
    (2-p)*(2-q)*(1-z) + (p*(2-q)+(2-p)*q)*z,
    (2-p)*(2-q)*z ]

theorem noTop {p q z : ℕ} (h : Correct p q z) :
    types p q z = [0,2,2,0] := by
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> rfl

theorem rankFromDet {p q u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1)
    (hp : p = u+v) (hq : q+v = u+1) : Correct p q u := by
  unfold Correct
  omega

theorem rankRaw (r : Seed) : ∀ k : Fin (table r).n, Nat.gcd (table r).n k.val=1 →
    let s := table r
    Correct (s.h s.x k.val) (s.h s.y (s.r*k.val)) (s.l s.z k.val) := by
  cases r <;> decide +kernel

theorem rankOutput (r : Seed) (k : Fin (table r).n) (hk : Nat.gcd (table r).n k.val = 1) :
    let s := table r
    types (s.h s.x k.val) (s.h s.y (s.q*k.val)) (s.l s.u k.val) = [0,2,2,0] := by
  obtain ⟨hu,hv,hx,hy,_⟩ := signatures r k hk
  exact noTop (rankFromDet hu hv hx.2.2.2.1 hy.2.2.2.2)

theorem compensated (r : Seed) (k : Fin (table r).n) (hk : Nat.gcd (table r).n k.val = 1) :
    let s := table r
    s.x.c + s.y.c*s.r%s.n=s.n ∧ s.x.d + s.y.d*s.r%s.n=s.n ∧
    s.matchLines s.x ∧ s.matchLines s.y ∧ s.crosses k.val ∧
    (s.r=s.q ∨ s.r+s.q=s.n) ∧
    (s.r = s.q → s.l s.z k.val = s.l s.u k.val) ∧
    (s.r + s.q = s.n → s.l s.z k.val = s.l s.v k.val) ∧
    types (s.h s.x k.val) (s.h s.y (s.r*k.val)) (s.l s.z k.val) =
    types (s.h s.x k.val) (s.h s.y (s.q*k.val)) (s.l s.u k.val) ∧
    types (s.h s.x k.val) (s.h s.y (s.q*k.val)) (s.l s.u k.val) = [0,2,2,0] := by
  obtain ⟨_,_,_,_,hr,hc,hd,_⟩ := parameters r
  obtain ⟨hx,hy⟩ := fermat r
  have hout := rankOutput r k hk
  obtain ⟨_,_,_,_,_,hp,hn⟩ := signatures r k hk
  exact ⟨hc,hd,hx,hy,crossing r k hk,hr,hp,hn,
    (noTop (rankRaw r k hk)).trans hout.symm,hout⟩

theorem spinFrequencies (a b : ℤ)
    (h : ((a+b).natAbs = 2 ∧ a-b = 0) ∨ ((a-b).natAbs = 2 ∧ a+b = 0)) :
    a.natAbs=1 ∧ b.natAbs=1 := by omega

end SixRows
