import SexticOrbit

namespace Sextic

theorem sextic (a b c : ℕ) (u : 0 < a) (v : 0 < b) (w : 0 < c)
    (h : a+b+c=6) :
    a = 1 ∨ b = 1 ∨ c = 1 ∨ (a = 2 ∧ b = 2 ∧ c = 2) := by
  omega

theorem labels (a b c : ℕ) (ha : 1 ≤ a ∧ a ≤ 5) (hb : 1 ≤ b ∧ b ≤ 5)
    (hc : 1 ≤ c ∧ c ≤ 5) (h : (a+b+c)%6=0) :
    (a+b+c=6 ∧ (a=1 ∨ b=1 ∨ c=1 ∨ (a=2 ∧ b=2 ∧ c=2))) ∨
    (a+b+c=12 ∧ (a=5 ∨ b=5 ∨ c=5 ∨ (a=4 ∧ b=4 ∧ c=4))) := by
  rcases (show a+b+c=6 ∨ a+b+c=12 by omega) with e|e
  · exact .inl ⟨e,sextic a b c ha.1 hb.1 hc.1 e⟩
  · have k := sextic (6-a) (6-b) (6-c) (by omega) (by omega) (by omega) (by omega)
    omega

theorem splitOfSum {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (w : (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) = 1) :
    Exactly P Q R := by
  unfold Exactly
  by_cases a : P <;> by_cases b : Q <;> by_cases c : R <;> simp [a,b,c] at w ⊢

variable {G A B C : Type*} [Group G] [MulAction G A] [MulAction G B] [MulAction G C]
variable [MulAction.IsPretransitive G A] [MulAction.IsPretransitive G B]
    [MulAction.IsPretransitive G C]

theorem dichotomy [Fintype A] (a x : A) (b y : B)
    (h : ∀ g : G, g • a = x ↔ g • b ≠ y) : Fintype.card A = 2 := by
  obtain ⟨k,hk⟩ := MulAction.exists_smul_eq G b y
  have neq : k • a ≠ x := fun he => ((h k).mp he) hk
  have line (z : A) : z = x ∨ z = k • a := by
    by_cases hz : z = x
    · exact .inl hz
    right
    obtain ⟨j,rfl⟩ := MulAction.exists_smul_eq G a z
    have jhit : j • b = y := by
      by_contra v
      exact hz ((h j).mpr v)
    obtain ⟨l,hl⟩ := MulAction.exists_smul_eq G (k • a) x
    have ee : (l*j) • b = (l*k) • b := by rw [mul_smul,mul_smul,jhit,hk]
    have yes : (l*j) • a = x := (h _).mpr (by
      rw [ee]
      exact (h _).mp (by rw [mul_smul,hl]))
    rw [mul_smul] at yes
    exact smul_left_cancel l (yes.trans hl.symm)
  let f : Bool → A := fun t => if t then k • a else x
  have ii : Function.Injective f := by
    intro i j hij
    cases i <;> cases j
    · rfl
    · exact (neq hij.symm).elim
    · exact (neq hij).elim
    · rfl
  have onto : Function.Surjective f := by
    intro z
    rcases line z with rfl|rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  have bq : Fintype.card Bool = 2 := by decide
  exact (Fintype.card_of_bijective (f:=f) ⟨ii,onto⟩).symm.trans bq

theorem linkedPair [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (a x : A) (b y : B) (c z : C) (s : ℕ)
    (sync : ∀ g : G, g • a = x ↔ g • b = y)
    (h : ∀ g : G, (if g • a = x then 1 else 0) + (if g • b = y then 1 else 0) +
        (if g • c = z then s else 0) = s) :
    s = 2 ∧ s * Fintype.card A = 4 ∧ s * Fintype.card B = 4 ∧ Fintype.card C = 2 := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G a x
  have eqs : s = 2 := by
    have t := h g
    rw [ite_eq_left hg,ite_eq_left ((sync g).mp hg)] at t
    split at t <;> omega
  have opp : ∀ k : G, k • a = x ↔ k • c ≠ z := by
    intro k
    have t := h k
    by_cases u : k • a = x
    · have v := (sync k).mp u
      rw [ite_eq_left u,ite_eq_left v] at t
      by_cases w : k • c = z
      · rw [ite_eq_left w] at t
        omega
      · simp [u,w]
    · have v := mt (sync k).mpr u
      rw [ite_eq_right u,ite_eq_right v] at t
      by_cases w : k • c = z
      · simp [u,w]
      · rw [ite_eq_right w] at t
        omega
  have ca := dichotomy (G:=G) a x c z opp
  have cb := dichotomy (G:=G) b y c z (fun k => (sync k).symm.trans (opp k))
  have cc := dichotomy (G:=G) c z a x (by
    intro k
    rw [ne_eq,opp k,ne_eq,not_not])
  exact ⟨eqs,by rw [eqs,ca],by rw [eqs,cb],cc⟩

theorem linkedThree [Fintype A] [DecidableEq A]
    (a x : A) (s : ℕ) (hs : 1 < s)
    (h : ∀ g : G, (if g • a = x then 3 else 0) = s) :
    s = 3 ∧ Fintype.card A = 1 := by
  have all (z : A) : z = x := by
    obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq G a z
    by_contra u
    have t := h g
    rw [ite_eq_right u] at t
    omega
  have ht := h 1
  rw [ite_eq_left (all _)] at ht
  have one : Fintype.card Unit = 1 := by decide
  have card : Fintype.card Unit = Fintype.card A := Fintype.card_of_bijective
    (f:=fun _ : Unit => x) ⟨fun i j _ => Subsingleton.elim i j,fun y => ⟨(),(all y).symm⟩⟩
  exact ⟨ht.symm,card.symm.trans one⟩

theorem cmRows [Fintype G] [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (v : A × B × C) (a : A) (b : B) (c : C)
    (w : ∀ g : G, (if g • a = v.1 then 1 else 0) +
        (if g • b = v.2.1 then 1 else 0) + (if g • c = v.2.2 then 1 else 0) = 1) :
    letI : Fintype (Rows G v) := finiteRows G v
    let t := Fintype.card (Rows G v)
    (t = 3 ∨ t = 4 ∨ t = 6) ∧
      (∀ x, width (first G v) x ≤ 2) ∧
      (∀ x, width (second G v) x ≤ 2) ∧
      (∀ x, width (third G v) x ≤ 2) ∧
      (t = 6 → Fintype.card A = 3 ∧ ∀ x, width (first G v) x = 2) := by
  let _ : Fintype (Rows G v) := finiteRows G v
  exact commonRows G v a b c (fun g => splitOfSum (w g))

end Sextic
