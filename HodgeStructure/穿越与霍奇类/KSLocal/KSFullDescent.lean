import KSFullAtlas

namespace KSKoszul

/-- The associated graded differential in the cover filtration is
the local Koszul differential. The remaining components of D can
jump several levels, as occurs when local lifts glue up to homotopy. -/
structure Descent (A : Atlas) where
  D : A.Total →+ A.Total
  square : ∀ x, D (D x) = 0
  degree : ∀ n x, A.hom n x → A.hom (n+1) (D x)
  leading : ∀ p x, A.above p x → D x p = A.vertical p (x p)

namespace Descent
variable {A : Atlas} (L : Descent A)

theorem aboveD {p : ℕ} {x : A.Total} (h : A.above p x) : A.above p (L.D x) := by
  intro q e
  rw [L.leading _ _ (fun t ht => h t (by omega)),h _ e,A.initialVertical]

theorem classZero (x : A.Total) : A.supported (L.D x) := by
  intro i
  rw [L.leading _ _ (fun _ h => by omega)]
  exact productImage _ _ _

theorem slice {p n : ℕ} (hp : p < n) (hn : n ≤ 4)
    {x : A.Total} (h0 : A.hom n x) (hf : A.above p x)
    (hc : L.D x = 0) (hz : A.supported x) :
    ∃ b, A.hom (n-1) b ∧ A.above (p+1) (x - L.D b) := by
  have hv : A.vertical p (x p) = 0 := by rw [←L.leading _ _ hf,hc]; rfl
  have lifts (i : A.I p) : ∃ u, Pure (n-1-p) u ∧
      product (A.loc p i).f (A.loc p i).g u = x p i := by
    have hs := A.rowHom h0 p (by omega) i
    have hsucc : n-p = n-1-p+1 := by omega
    rw [hsucc] at hs
    apply liftDegree (A.loc p i).regular _ hs (congrFun hv i)
    by_cases q : p = 0
    · subst p
      exact hz i
    have he := h0 p i 3 3 (by change p + 4 ≠ n; omega)
    rw [he]
    exact combinedZero _ _
  choose u hu eu using lifts
  have ha := A.aboveOne p u
  refine ⟨A.one p u,?_,?_⟩
  · convert A.oneHom p (n-1-p) u hu using 1
    omega
  intro q hq
  rw [Pi.sub_apply,sub_eq_zero]
  by_cases eq : p=q
  · subst q
    rw [L.leading _ _ ha,A.selfOne]
    exact (funext eu).symm
  rw [hf _ (by omega),L.aboveD ha _ (by omega)]

theorem last {n : ℕ} {x : A.Total} (h0 : A.hom n x)
    (hf : A.above n x) (hc : L.D x = 0) : x = 0 := by
  have hv : A.vertical n (x n) = 0 := by rw [←L.leading _ _ hf,hc]; rfl
  funext p
  rcases lt_trichotomy p n with h|h|h
  · exact hf _ h
  · subst p
    funext i
    have e := A.rowHom h0 n le_rfl i
    rw [Nat.sub_self] at e
    exact firstInjective (A.loc n i).regular _ e (congrFun hv i)
  exact A.vanished h0 _ h

theorem correct {n : ℕ} (hn : n ≤ 4)
    {x : A.Total} (h0 : A.hom n x) (hc : L.D x = 0) (hz : A.supported x)
    (p : ℕ) (hp : p ≤ n) :
    ∃ b, A.hom (n-1) b ∧ A.above p (x-L.D b) := by
  induction p with
  | zero => exact ⟨0,A.homZero _,fun _ h => by omega⟩
  | succ p ih =>
    obtain ⟨a,ha,ea⟩ := ih (by omega)
    have hy : A.hom n (x-L.D a) := by
      apply A.homSub h0
      simpa only [show n-1+1=n by omega] using L.degree _ _ ha
    have cy : L.D (x-L.D a) = 0 := by rw [map_sub,L.square,hc,sub_zero]
    have zy : A.supported (x-L.D a) := fun i => combinedSub (hz i) (L.classZero a i)
    obtain ⟨b,hb,eb⟩ := L.slice hp hn hy ea cy zy
    exact ⟨a+b,A.homAdd ha hb,by rw [map_add,←sub_sub]; exact eb⟩

theorem detect {n : ℕ} (hn : n ≤ 4)
    {x : A.Total} (h0 : A.hom n x) (hc : L.D x = 0) :
    (∃ b, A.hom (n-1) b ∧ L.D b = x) ↔ A.supported x := by
  constructor
  · rintro ⟨b,_,rfl⟩
    exact L.classZero b
  intro hz
  by_cases e : n = 0
  · subst n
    exact ⟨0,A.homZero _,by rw [map_zero,L.last h0 (fun _ h => by omega) hc]⟩
  obtain ⟨b,hb,eb⟩ := L.correct hn h0 hc hz n le_rfl
  have hy : A.hom n (x-L.D b) := by
    apply A.homSub h0
    simpa only [show n-1+1=n by omega] using L.degree _ _ hb
  have cy : L.D (x-L.D b) = 0 := by rw [map_sub,L.square,hc,sub_zero]
  exact ⟨b,hb,(sub_eq_zero.mp (L.last hy eb cy)).symm⟩

theorem lower {n : ℕ} (hn : n < 4)
    {x : A.Total} (h0 : A.hom n x) (hc : L.D x = 0) :
    ∃ b, A.hom (n-1) b ∧ L.D b = x := by
  apply (L.detect hn.le h0 hc).mpr
  intro i
  rw [h0 0 i 3 3 (by change 4 ≠ n; omega)]
  exact combinedZero _ _

end Descent
end KSKoszul
