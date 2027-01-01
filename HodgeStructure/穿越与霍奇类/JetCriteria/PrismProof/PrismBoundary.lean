import PrismInfinity

noncomputable section
namespace Prism
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)

abbrev DataSpace := (∀ i, level g i) × V

def forget : DataSpace g →ₗ[K] (I → V) where
  toFun p i := (p.1 i).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def horizon (l : List I) : V →ₗ[K] V where
  toFun x := follow g 0 x l + x
  map_add' x y := by
    have e := followed_add g 0 0 x y l
    rw [add_zero] at e
    rw [e,add_add_add_comm]
  map_smul' a x := by
    have e := followed_smul g 0 x l a
    rw [smul_zero] at e
    rw [e,RingHom.id_apply,smul_add]

def obstruction (l : List I) : DataSpace g →ₗ[K] V where
  toFun p := follow g (forget g p) p.2 l + p.2
  map_add' x y := by rw [map_add,Prod.snd_add,followed_add,add_add_add_comm]
  map_smul' a x := by rw [map_smul,show (a • x).2 = a • x.2 from rfl,followed_smul,RingHom.id_apply,smul_add]

abbrev closedData (l : List I) := LinearMap.ker (obstruction g l)

def output (l : List I) : closedData g l →ₗ[K] (I → V) :=
  (forget g).comp (closedData g l).subtype

omit [LinearOrder I] in
theorem closed_iff (l : List I) (x : DataSpace g) :
    x ∈ closedData g l ↔ follow g (forget g x) x.2 l = -x.2 := by
  rw [closedData,LinearMap.mem_ker,eq_neg_iff_add_eq_zero]
  rfl

omit [LinearOrder I] in
theorem full_boundary [NeZero (2 : K)] (l : List I) :
    Function.Surjective (obstruction g l) := by
  intro y
  let x := (2 : K)⁻¹ • y
  let p : DataSpace g := (fun i => ⟨_,level_mem g i x⟩,x)
  refine ⟨p,?_⟩
  change follow g (jumps g x) x l + x = y
  have e := path_jumps g x 0 l
  have e0 : follow g 0 0 l = 0 := by
    simpa using followed_smul g 0 0 l (0 : K)
  rw [e0,add_zero] at e
  rw [e,← two_smul K]
  unfold x
  rw [smul_smul,mul_inv_cancel₀ two_ne_zero,one_smul]

omit [LinearOrder I] in
theorem embed_obstruction (l : List I) (x : V) :
    obstruction g l (0,x) = horizon g l x := by
  change follow g 0 x l + x = _
  rfl

omit [LinearOrder I] in
def origin (l : List I) :
    LinearMap.ker (horizon g l) →ₗ[K] closedData g l where
  toFun x := ⟨(0,x.1),by
    rw [closedData,LinearMap.mem_ker,embed_obstruction]
    exact x.2⟩
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

omit [LinearOrder I] in
theorem origin_inj (l : List I) : Function.Injective (origin g l) := by
  intro x y h
  exact Subtype.ext (congrArg (fun z : closedData g l => z.1.2) h)

omit [LinearOrder I] in
theorem origin_range (l : List I) :
    (origin g l).range = LinearMap.ker (output g l) := by
  ext w
  constructor
  · rintro ⟨x,rfl⟩
    rfl
  · intro hw
    obtain ⟨⟨v,x⟩,hc⟩ := w
    have hv : v = 0 := by
      funext j
      exact Subtype.ext (congrFun (LinearMap.mem_ker.mp hw) j)
    subst v
    rw [closedData,LinearMap.mem_ker,embed_obstruction] at hc
    exact ⟨⟨x,hc⟩,rfl⟩

theorem output_range [NeZero (2 : K)] {l : List I}
    (hl : l.Pairwise (· < ·)) (hI : ∀ i, i ∈ l) : (output g l).range = chord g := by
  apply le_antisymm
  · rintro _ ⟨⟨⟨v,x⟩,h⟩,rfl⟩
    exact (parabolic g hl hI _).mpr ⟨fun j => (v j).2,x,(closed_iff g l _).mp h⟩
  · intro v hv
    obtain ⟨h,x,hx⟩ := (parabolic g hl hI _).mp hv
    exact ⟨⟨(fun j => ⟨_,h j⟩,x),(closed_iff g l _).mpr hx⟩,rfl⟩

end Prism
