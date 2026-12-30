/-! An integral charge on vertices, represented as a functional on arbitrary
integer-valued labels. A distinguished vertex can encode a freely supplied slot.
No finiteness assumption is needed on the vertex type. -/
namespace QuarticSpecial
variable {I : Type}

def dot (w : List (I × Int)) (u : I → Int) : Int :=
  match w with
  | [] => 0
  | (i,a)::v => a*u i+dot v u

theorem dot_append (a b : List (I × Int)) (u : I → Int) :
    dot (a++b) u = dot a u + dot b u := by
  induction a with
  | nil => simp only [dot,List.nil_append];omega
  | cons t l ih =>
    obtain ⟨i,v⟩ := t
    rw [List.cons_append,dot,dot,ih];omega

def atRoot (w : List (I × Int)) (r : I → I) :=
  w.map (fun p => (r p.1, p.2))

theorem dot_root (w : List (I × Int)) (r : I → I) (u : I → Int) :
    dot (atRoot w r) u = dot w (u ∘ r) := by
  unfold atRoot
  induction w with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨i,a⟩ := p
    simp only [List.map_cons,dot,ih,Function.comp_apply]

inductive walk (E : I → I → Prop) : I → I → Prop where
  | stay (i) : walk E i i
  | edge (i j) : E i j → walk E i j
  | flip (i j) : walk E i j → walk E j i
  | join (i j k) : walk E i j → walk E j k → walk E i k

inductive supplied (E : I → I → Prop) : ((I → Int) → Int) → Prop where
  | twice (w : List (I × Int)) : supplied E (fun u => 2*dot w u)
  | step (i j : I) (a : Int) : E i j → supplied E (fun u => a*(u i-u j))
  | add (f g) : supplied E f → supplied E g → supplied E (fun u => f u + g u)

variable {E : I → I → Prop}

theorem transport {i j : I} (h : walk E i j) (a : Int) :
    supplied E (fun u => a*(u i-u j)) := by
  induction h generalizing a with
  | stay i =>
    have he : (fun u : I → Int => a*(u i-u i))=(fun u => 2*dot [] u) := by
      funext u; simp only [dot];grind
    rw [he]
    exact supplied.twice []
  | edge i j h => exact supplied.step i j a h
  | flip i j _ ih =>
    have he : (fun u : I → Int => a*(u j-u i))=(fun u => (-a)*(u i-u j)) := by
      funext u;grind
    rw [he]
    exact ih (-a)
  | join i j k _ _ ih hj =>
    have he : (fun u : I → Int => a*(u i-u k))=
        (fun u => a*(u i-u j)+a*(u j-u k)) := by funext u;grind
    rw [he]
    exact supplied.add _ _ (ih a) (hj a)

theorem fold_root (w : List (I × Int)) (r : I → I) (h : ∀ i,walk E i (r i)) :
    supplied E (fun u => dot w u-dot w (u∘r)) := by
  induction w with
  | nil =>
    have he : (fun u : I → Int => dot [] u - dot [] (u∘r))=
        (fun u => 2*dot [] u) := by funext u; simp only [dot]; omega
    rw [he];exact supplied.twice []
  | cons t l ih =>
    obtain ⟨i,a⟩ := t
    have he : (fun u : I → Int => dot ((i,a)::l) u - dot ((i,a)::l) (u∘r))=
        (fun u => a*(u i-u (r i)) + (dot l u - dot l (u∘r))) := by
      funext u; simp only [dot,Function.comp_apply]; grind
    rw [he]
    exact supplied.add _ _ (transport (h i) a) ih

theorem read_root (r : I → I) (hr : ∀ i j,E i j → r i=r j)
    (f : (I → Int) → Int) (hf : supplied E f) :
    ∃ w : List (I × Int), ∀ u, f (u∘r)=2*dot w u := by
  induction hf with
  | twice w =>
    exact ⟨atRoot w r,fun u => by rw [dot_root]⟩
  | step i j a e =>
    refine ⟨[],fun u => ?_⟩
    simp only [Function.comp_apply,hr i j e,dot];grind
  | add f g _ _ h k =>
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy⟩ := k
    refine ⟨x++y,fun u => ?_⟩
    change f (u∘r)+g (u∘r)=2*dot (x++y) u
    rw [hx,hy,dot_append];omega

theorem component_criterion (w : List (I × Int)) (r : I → I)
    (h : ∀ i,walk E i (r i)) (hr : ∀ i j,E i j → r i=r j) :
    supplied E (dot w) ↔ ∃ x : List (I × Int), ∀ u,dot w (u∘r)=2*dot x u := by
  constructor
  · exact read_root r hr (dot w)
  · rintro ⟨x,hx⟩
    have he : (dot w)=(fun u => (dot w u-dot w (u∘r))+2*dot x u) := by
      funext u;rw [hx];omega
    rw [he]
    exact supplied.add _ _ (fold_root w r h) (supplied.twice x)

end QuarticSpecial
