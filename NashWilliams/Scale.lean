module

public import NashWilliams.Simultaneous

@[expose] public section

open Cardinal Set Order
namespace NW
universe u
variable {α β ι : Type u} {μ : Cardinal.{u}} [LinearOrder ι]

/-- A common enumeration of the active pairs and each rule's outputs.
The size of the whole ambient ground never occurs in the bounds. -/
structure Scale (μ : Cardinal.{u}) (ι : Type u) [LinearOrder ι] where
  ν : ι → Cardinal.{u}
  mono : Monotone ν
  inf : ∀ i, ℵ₀ ≤ ν i
  lt : ∀ i, ν i < μ
  size : #ι ≤ μ
  part : ι → Set μ.ord.ToType
  growing : Monotone part
  bound : ∀ i, #(part i) ≤ ν i
  cover : ∀ x, ∃ i, x ∈ part i

variable (s : Scale μ ι)

lemma Scale.split {A : Set β} (h : #A ≤ μ) :
    ∃ B : ι → Set β, Monotone B ∧ (∀ i, #(B i) ≤ s.ν i) ∧ ⋃ i, B i = A := by
  obtain ⟨e⟩ := (Cardinal.le_def A μ.ord.ToType).mp (h.trans_eq (mk_ord_toType μ).symm)
  let B (i : ι) := (Subtype.val : A → β) '' (e ⁻¹' s.part i)
  refine ⟨B,fun _ _ hij ↦ image_mono (preimage_mono (s.growing hij)),fun i ↦
    mk_image_le.trans ((mk_preimage_of_injective _ _ e.injective).trans (s.bound i)),?_⟩
  apply subset_antisymm (iUnion_subset fun _ ↦ image_subset_iff.mpr fun x _ ↦ x.property)
  intro x hx
  obtain ⟨i,hi⟩ := s.cover (e ⟨x,hx⟩)
  exact mem_iUnion.mpr ⟨i,⟨x,hx⟩,hi,rfl⟩

lemma Scale.split_rule {f : Set α → Set α} (hf : Rule μ f) :
    ∃ g : ι → Set α → Set α, (∀ i, Rule (s.ν i) (g i)) ∧
      (∀ A : Set α, A.Finite → Monotone (fun i ↦ g i A)) ∧
      ∀ A : Set α, A.Finite → ⋃ i, g i A = f A := by
  classical
  choose B hm hb he using fun A ha ↦ s.split (hf A ha)
  let g (i : ι) (A : Set α) := if ha : A.Finite then B A ha i else ∅
  exact ⟨g,fun i A ha ↦ by simpa only [g,ha,↓reduceDIte] using hb A ha i,
    fun A ha ↦ by simpa only [g,ha,↓reduceDIte] using hm A ha,
    fun A ha ↦ by simpa only [g,ha,↓reduceDIte] using he A ha⟩

structure Schedule (s : Scale μ ι) (D : Set (Pair α)) (f : Set α → Set α) where
  d : ι → Set (Pair α)
  mono : Monotone d
  size : ∀ i, #(d i) ≤ s.ν i
  all : ⋃ i, d i = D
  g : ι → Set α → Set α
  rule : ∀ i, Rule (s.ν i) (g i)
  more : ∀ A : Set α, A.Finite → Monotone (fun i ↦ g i A)
  full : ∀ A : Set α, A.Finite → ⋃ i, g i A = f A

variable {s} {D : Set (Pair α)} {f : Set α → Set α}

lemma Scale.schedule (s : Scale μ ι) (hd : #D ≤ μ) (hf : Rule μ f) :
    Nonempty (Schedule s D f) := by
  obtain ⟨d,hm,hs,he⟩ := s.split hd
  obtain ⟨g,hg,hg',ha⟩ := s.split_rule hf
  exact ⟨d,hm,hs,he,g,hg,hg',ha⟩

lemma Schedule.sub (q : Schedule s D f) (i : ι) : q.d i ⊆ D :=
  (subset_iUnion q.d i).trans_eq q.all

lemma Schedule.active (q : Schedule s D f) {P : Pair α} (hp : P ∈ D) : ∃ i, P ∈ q.d i :=
  mem_iUnion.mp (q.all.symm ▸ hp)

lemma Scale.union_size (s : Scale μ ι) (hm : ℵ₀ ≤ μ) {Y : ι → Set α}
    (hy : ∀ i, #(Y i) ≤ s.ν i) : #(⋃ i, Y i) ≤ μ :=
  bound_iUnion hm s.size fun i ↦ (hy i).trans (s.lt i).le

lemma Scale.prior_size (s : Scale μ ι) {Y : ι → Set α} {i : ι}
    (hi : #(Iio i) ≤ s.ν i) (hy : ∀ j, #(Y j) ≤ s.ν j) :
    #(prior Y i) ≤ s.ν i :=
  bound_biUnion (s.inf i) hi fun j hj ↦ (hy j).trans (s.mono (le_of_lt hj))

lemma Schedule.union_closed [Nonempty ι] (q : Schedule s D f) {Y : ι → Set α}
    (hm : Monotone Y)
    (hg : ∀ i, ∀ A : Set α, A.Finite → A ⊆ Y i → q.g i A ⊆ ⋃ i, Y i) :
    Closed f (⋃ i, Y i) := by
  intro A ha hs x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, q.g i A by rwa [q.full A ha])
  have hd : Directed (· ⊆ ·) Y :=
    fun i j ↦ ⟨max i j,hm (le_max_left i j),hm (le_max_right i j)⟩
  obtain ⟨j,hj⟩ := finite_directed hd ha hs
  exact hg (max i j) _ ha (hj.trans (hm (le_max_right _ _)))
    (q.more A ha (le_max_left _ _) hi)

lemma ord_initial_lt (h : ℵ₀ ≤ μ) (i : μ.ord.ToType) : #(Iic i) < μ := by
  have e : #μ.ord.ToType = μ := mk_ord_toType μ
  exact (mk_Iic_lt i (by rw [e,Ordinal.type_toType]) (h.trans_eq e.symm)).trans_eq e

lemma ord_nonempty (h : ℵ₀ ≤ μ) : Nonempty μ.ord.ToType := by
  have := aleph0_le_mk_iff.mp (h.trans_eq (mk_ord_toType μ).symm)
  infer_instance

lemma ord_noMax (h : ℵ₀ ≤ μ) : NoMaxOrder μ.ord.ToType := by
  constructor
  intro i
  by_contra! hn
  have he : Iic i = Set.univ := eq_univ_of_forall hn
  have := ord_initial_lt h i
  rw [he,mk_univ,mk_ord_toType] at this
  exact lt_irrefl _ this

lemma regular_scale (h : ℵ₀ < μ) :
    ∃ s : Scale μ μ.ord.ToType, ∀ i, #(Iic i) ≤ s.ν i := by
  let ν (i : μ.ord.ToType) := max ℵ₀ #(Iic i)
  refine ⟨⟨ν,fun i j hij ↦ max_le_max le_rfl (mk_le_mk_of_subset (Iic_subset_Iic.2 hij)),
    fun i ↦ le_max_left _ _,fun i ↦ max_lt h (ord_initial_lt h.le i),
    (mk_ord_toType μ).le,fun i ↦ Iic i,fun i j hij ↦ Iic_subset_Iic.2 hij,
    fun _ ↦ le_max_right _ _,fun i ↦ ⟨i,le_refl i⟩⟩,fun _ ↦ le_max_right _ _⟩

lemma singular_scale (h : ℵ₀ < μ) (hs : μ.IsSingular) :
    ∃ A : Set μ.ord.ToType, A.Nonempty ∧ ∃ s : Scale μ A, ∀ i, #A ≤ s.ν i := by
  have := ord_nonempty h.le
  obtain ⟨A,ha,he⟩ := Order.exists_cof_eq μ.ord.ToType
  rw [Ordinal.cof_toType] at he
  have hA := he.trans_lt hs.cof_ord_lt
  let ν (i : A) := max (max ℵ₀ #A) #(Iic i.val)
  refine ⟨A,ha.nonempty,⟨ν,fun i j hij ↦ max_le_max le_rfl
      (mk_le_mk_of_subset (Iic_subset_Iic.2 hij)),fun i ↦
      (le_max_left _ _).trans (le_max_left _ _),fun i ↦
      max_lt (max_lt h hA) (ord_initial_lt h.le _),hA.le,fun i ↦ Iic i.val,
      fun i j hij ↦ Iic_subset_Iic.2 hij,fun i ↦ le_max_right _ _,?_⟩,
    fun i ↦ (le_max_right _ _).trans (le_max_left _ _)⟩
  intro x
  obtain ⟨i,hi,hx⟩ := ha x
  exact ⟨⟨i,hi⟩,hx⟩
end NW
