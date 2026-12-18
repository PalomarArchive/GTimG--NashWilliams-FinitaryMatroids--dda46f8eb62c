module

public import NashWilliams.Earlier

@[expose] public section

open Cardinal Matroid Set
namespace NW
universe u
variable {α ι : Type u} {P : Pair α} {X Y B : Set α}

/-- For a singular row a first basis spanning the second restriction
contains all the information needed for extension and trimming. -/
structure CoverBasis (P : Pair α) (X B : Set α) : Prop where
  basis : P.M.IsBasis B (P.M.E ∩ X)
  span : P.N.E ∩ X ⊆ P.N.closure B

lemma CoverBasis.empty (P : Pair α) : CoverBasis P ∅ ∅ :=
  ⟨by rw [inter_empty]; exact P.M.empty_indep.isBasis_self,by rw [inter_empty]; exact empty_subset _⟩

lemma CoverBasis.extend (h : CoverBasis P X B) (hs : X ⊆ Y) (hm : (P.post X).matches Y) :
    ∃ B', CoverBasis P Y B' ∧ B ⊆ B' := by
  obtain ⟨I,hiy,hi,hspan⟩ := joins_of_post hm
  have hi' : (P.M ／ (P.M.E ∩ X)).Indep I := by rwa [inter_comm,contract_inter_ground_eq]
  have hu := lift_indep h.basis hi'
  obtain ⟨B',hb,hsub⟩ := hu.subset_isBasis_of_subset
    (union_subset (h.basis.subset.trans (inter_subset_inter Subset.rfl hs))
      (subset_inter hi.of_contract.subset_ground hiy)) inter_subset_left
  have hbb := subset_union_left.trans hsub
  refine ⟨B',⟨hb,hspan.trans (closure_subset_closure_of_subset_closure ?_)⟩,hbb⟩
  exact union_subset (P.N.subset_closure_of_subset' (subset_union_right.trans hsub)
    (hi.of_contract.subset_ground.trans_eq P.eq)) (h.span.trans (P.N.closure_subset_closure hbb))

lemma CoverBasis.limit {X B : ℕ → Set α} (h : ∀ n, CoverBasis P (X n) (B n))
    (hm : Monotone B) : CoverBasis P (⋃ n, X n) (⋃ n, B n) := by
  have hi := indep_iUnion_nat hm fun n ↦ (h n).basis.indep
  refine ⟨hi.isBasis_of_subset_of_subset_closure
    (subset_inter hi.subset_ground (iUnion_mono fun n ↦
      (h n).basis.subset.trans inter_subset_right)) ?_,?_⟩
  · rintro x ⟨hx,hx'⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
    exact P.M.closure_subset_closure (subset_iUnion B n) ((h n).basis.subset_closure ⟨hx,hn⟩)
  rintro x ⟨hx,hx'⟩
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
  exact P.N.closure_subset_closure (subset_iUnion B n) ((h n).span ⟨hx,hn⟩)

variable {C : Matroid α → Matroid α → Prop} {μ : Cardinal.{u}} [LinearOrder ι]
    {s : Scale μ ι} {D : Set (Pair α)} {f : Set α → Set α}

structure Rows (ι α : Type u) where
  X : ι → Set α
  B : ι → Pair α → Set α

structure RowValid (C : Matroid α → Matroid α → Prop) (q : Schedule s D f)
    (w : Rows ι α) : Prop where
  size : ∀ i, #(w.X i) ≤ s.ν i
  active : ∀ i, ∀ P ∈ q.d i, (P.post (w.X i)).inClass C ∧ CoverBasis P (w.X i) (w.B i P)

structure RowStep (q : Schedule s D f) (w v : Rows ι α) : Prop where
  nested : ∀ i j, i ≤ j → w.X i ⊆ v.X j
  keep : ∀ i, ∀ P ∈ q.d i, w.B i P ⊆ v.B i P
  closed : ∀ i, Closed (q.g i) (v.X i)
  supports : ∀ i, ∀ P ∈ q.d i, ∀ j, i ≤ j →
    (P.M.E ∩ w.X j) ∩ v.X i ⊆ P.M.closure (w.B j P ∩ v.X i)

variable {q : Schedule s D f} {w : Rows ι α}

lemma empty_rows (q : Schedule s D f) (hc : ∀ P ∈ D, P.inClass C) :
    RowValid C q ⟨fun _ ↦ ∅,fun _ _ ↦ ∅⟩ := by
  refine ⟨fun i ↦ bound_count (s.inf i) countable_empty,fun i P hP ↦ ⟨?_,CoverBasis.empty P⟩⟩
  change (P.post ∅).inClass C
  rw [Pair.post_empty]
  exact hc P (q.sub i hP)

/-- Request old supports from all larger rows. The size of the index
set fits even the smallest row. -/
lemma RowValid.supports (h : RowValid C q w) (i : ι) (hi : #ι ≤ s.ν i) :
    ∃ g : Set α → Set α, Rule (s.ν i) g ∧ ∀ Z, Closed g Z →
      ∀ P ∈ q.d i, ∀ j, i ≤ j → (P.M.E ∩ w.X j) ∩ Z ⊆ P.M.closure (w.B j P ∩ Z) := by
  have hs : ∀ P ∈ q.d i, ∀ j ∈ Ici i, ∃ g, CRule g ∧ ∀ Z, Closed g Z →
      (P.M.E ∩ w.X j) ∩ Z ⊆ P.M.closure (w.B j P ∩ Z) :=
    fun P hp j hj ↦ support_rule (h.active j P (q.mono hj hp)).2.basis.subset_closure
  choose g hg ht using hs
  let a (P : Pair α) (hp : P ∈ q.d i) (S : Set α) :=
    ⋃ j, ⋃ hj : j ∈ Ici i, g P hp j hj S
  have ha : ∀ P hp, Rule (s.ν i) (a P hp) :=
    fun P hp ↦ rule_many (s.inf i) ((mk_subtype_le _).trans hi)
      (fun j hj ↦ (hg P hp j hj).rule (s.inf i))
  refine ⟨_,rule_many (s.inf i) (q.size i) ha,?_⟩
  intro Z hz P hp j hj
  apply ht P hp j hj Z
  intro S hf hs x hx
  exact hz S hf hs (mem_iUnion₂.mpr ⟨P,hp,mem_iUnion₂.mpr ⟨j,hj,hx⟩⟩)

lemma RowValid.next_one (h : RowValid C q w) (ih : Smaller C μ) (i : ι) (hi : #ι ≤ s.ν i) :
    ∃ (Z : Set α) (B : Pair α → Set α), #Z ≤ s.ν i ∧
      (∀ j ≤ i, w.X j ⊆ Z) ∧ Closed (q.g i) Z ∧
      ∀ P ∈ q.d i, (P.post Z).inClass C ∧ CoverBasis P Z (B P) ∧ w.B i P ⊆ B P ∧
        ∀ j, i ≤ j → (P.M.E ∩ w.X j) ∩ Z ⊆ P.M.closure (w.B j P ∩ Z) := by
  have hν := s.inf i
  let E := (fun P : Pair α ↦ P.post (w.X i)) '' q.d i
  have he : #E ≤ s.ν i := mk_image_le.trans (q.size i)
  have hce : ∀ P ∈ E, P.inClass C := by
    rintro _ ⟨P,hP,rfl⟩
    exact (h.active i P hP).1
  obtain ⟨g,hg,hs⟩ := h.supports i hi
  let R := ⋃ j ∈ Iic i, w.X j
  have hr : #R ≤ s.ν i :=
    bound_biUnion hν ((mk_subtype_le _).trans hi) fun j hj ↦ (h.size j).trans (s.mono hj)
  obtain ⟨Z,hz,hR,hcl,hm⟩ := (ih _ (s.lt i) hν).apply_with hν he hce hr
    ((q.rule i).union hg hν)
  have hold : ∀ j ≤ i, w.X j ⊆ Z := fun j hj x hx ↦ hR (mem_iUnion₂.mpr ⟨j,hj,hx⟩)
  have hpost : ∀ P ∈ q.d i, (P.post (w.X i)).matches Z ∧ (P.post Z).inClass C := by
    intro P hP
    have hh := hm _ (show P.post (w.X i) ∈ E from ⟨P,hP,rfl⟩)
    rwa [Pair.post_post P (hold i le_rfl)] at hh
  choose! B hb hkeep using fun P hP ↦
    (h.active i P hP).2.extend (hold i le_rfl) (hpost P hP).1
  exact ⟨Z,B,hz,hold,(closed_pair hcl).1,fun P hP ↦ ⟨(hpost P hP).2,hb P hP,hkeep P hP,
    hs Z (closed_pair hcl).2 P hP⟩⟩

lemma RowValid.next (h : RowValid C q w) (ih : Smaller C μ) (hsize : ∀ i, #ι ≤ s.ν i) :
    ∃ v, RowValid C q v ∧ RowStep q w v := by
  choose Z B hz ho hc hp using fun i ↦ h.next_one ih i (hsize i)
  exact ⟨⟨Z,B⟩,⟨hz,fun i P hP ↦ ⟨(hp i P hP).1,(hp i P hP).2.1⟩⟩,
    fun i j hij ↦ ho j i hij,fun i P hP ↦ (hp i P hP).2.2.1,hc,
    fun i P hP ↦ (hp i P hP).2.2.2⟩

end NW
