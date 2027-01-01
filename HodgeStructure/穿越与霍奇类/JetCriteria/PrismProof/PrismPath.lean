import PrismStable

noncomputable section
namespace Prism
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)

/-- Left-to-right recurrence for the crossed homomorphism at the final puncture. -/
def follow (v : I → V) (x : V) : List I → V
  | [] => x
  | i :: tail => follow v ((g i).symm (x + v i)) tail

omit [LinearOrder I] in
theorem followed_add (u v : I → V) (x y : V) (l : List I) :
    follow g (u+v) (x+y) l = follow g u x l + follow g v y l := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    simp only [follow,Pi.add_apply]
    rw [add_add_add_comm,map_add,ih]

omit [LinearOrder I] in
theorem followed_neg (u : I → V) (x : V) (l : List I) :
    follow g (-u) (-x) l = -follow g u x l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [follow,Pi.neg_apply,← neg_add,map_neg,ih]

omit [LinearOrder I] in
theorem followed_smul (u : I → V) (x : V) (l : List I) (a : K) :
    follow g (a • u) (a • x) l = a • follow g u x l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [follow,Pi.smul_apply,← smul_add,map_smul,ih]

theorem follow_tail (i : I) (h : V) {l : List I} (hl : ∀ j ∈ l, i < j) :
    follow g (row g i h) (-h) l = -h := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have hij := hl j (List.mem_cons_self)
    have eq : -h + row g i h j = -(g j h) := by
      simp only [row,hij.ne,hij,ite_false,ite_true]
      abel
    rw [follow,eq,map_neg,LinearEquiv.symm_apply_apply,ih]
    exact fun k hk => hl k (List.mem_cons_of_mem j hk)

theorem follow_row (i : I) (h : V) {l : List I} (hl : l.Pairwise (· < ·)) (hi : i ∈ l) :
    follow g (row g i h) h l = -h := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hlj,hl'⟩ := List.pairwise_cons.mp hl
    rcases List.mem_cons.mp hi with hij|hi'
    · subst j
      have eq : h + row g i h i = -(g i h) := by
        simp only [row,ite_true]
        abel
      rw [follow,eq,map_neg,LinearEquiv.symm_apply_apply,follow_tail g i h hlj]
    · have hji := hlj i hi'
      have eq : h + row g i h j = g j h := by
        simp only [row,hji.ne',not_lt_of_ge hji.le,ite_false]
        abel
      rw [follow,eq,LinearEquiv.symm_apply_apply,ih hl' hi']

def closes (l : List I) (v : I → V) : Prop :=
  ∃ x, follow g v x l = -x

theorem chord_closes {l : List I} (hl : l.Pairwise (· < ·)) (hI : ∀ i, i ∈ l)
    {v : I → V} (hv : v ∈ chord g) : closes g l v := by
  induction hv using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,x,_,rfl⟩ := hz
    exact ⟨x,follow_row g i x hl (hI i)⟩
  | zero =>
    have h : follow g (0 : I → V) 0 l = 0 := by
      simpa using followed_smul g (0 : I → V) 0 l (0 : K)
    exact ⟨0, by simpa using h⟩
  | add u v _ _ hu hv =>
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hv
    exact ⟨x+y,by rw [followed_add,hx,hy,neg_add]⟩
  | smul a v _ hv =>
    obtain ⟨x,hx⟩ := hv
    exact ⟨a • x,by rw [followed_smul,hx,smul_neg]⟩

end Prism
