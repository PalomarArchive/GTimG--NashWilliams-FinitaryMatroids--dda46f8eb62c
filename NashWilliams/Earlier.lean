module

public import NashWilliams.Scale

@[expose] public section

open Set Cardinal
namespace NW
universe u

variable {α ι : Type u} {C : Matroid α → Matroid α → Prop} {μ ν : Cardinal.{u}}
    {f : Set α → Set α} {D : Set (Pair α)} {X : Set α} {H : Set (Set α)}
    {p : Pair α → Set α → Set α → Set α}

lemma Rule.weaken (h : Rule μ f) (hm : μ ≤ ν) : Rule ν f :=
  fun A ha ↦ (h A ha).trans hm

def descendants (C : Matroid α → Matroid α → Prop) (P : Pair α) (H : Set (Set α)) :=
  {Q | Q ∈ P.post '' H ∧ Q.inClass C}

structure Success (C : Matroid α → Matroid α → Prop) (D : Set (Pair α))
    (p : Pair α → Set α → Set α → Set α) (f : Set α → Set α)
    (H : Set (Set α)) (Y : Set α) : Prop where
  contains : ∀ A ∈ H, A ⊆ Y
  rule : Closed f Y
  prep : ∀ P ∈ D, ∀ A ∈ H, Closed (p P A) Y
  diff : ∀ P ∈ D, ∀ A ∈ H, (P.post A).inClass C → (P.post A).matches Y
  good : ∀ P ∈ D, (P.post Y).inClass C

/-- Apply the smaller-cardinal theorem simultaneously to every eligible
earlier cut. The active family includes each original pair via ∅. -/
lemma Simul.success (h : Simul C μ) (hm : ℵ₀ ≤ μ)
    (hd : #D ≤ μ) (hc : ∀ P ∈ D, P.inClass C) (hp : ∀ P ∈ D, Prep (p P))
    (hf : Rule μ f) (hH : #H ≤ μ) (hs : ∀ A ∈ H, #A ≤ μ) (h0 : ∅ ∈ H) :
    ∃ Y : Set α, #Y ≤ μ ∧ Success C D p f H Y := by
  let E := ⋃ P ∈ D, descendants C P H
  have he : #E ≤ μ := bound_biUnion hm hd fun P _ ↦
    (mk_le_mk_of_subset (show descendants C P H ⊆ P.post '' H from fun _ h ↦ h.1)).trans
      (mk_image_le.trans hH)
  have hec : ∀ P ∈ E, P.inClass C := by
    intro P hP
    obtain ⟨Q,_,hQ⟩ := mem_iUnion₂.mp hP
    exact hQ.2
  let g (P : Pair α) (a : Set α) := ⋃ A ∈ H, p P A a
  have hg : ∀ P ∈ D, Rule μ (g P) := by
    intro P hP a ha
    exact bound_biUnion hm hH fun A hA ↦
      (hp P hP A a ha).trans (max_le hm (hs A hA))
  have htotal := hf.union (rule_many hm hd hg) hm
  obtain ⟨Y,hy,hsub,hcl,hdiff⟩ := h.apply_with hm he hec (bound_biUnion hm hH hs) htotal
  have horig : ∀ P ∈ D, P ∈ E := by
    intro P hP
    exact mem_iUnion₂.mpr ⟨P,hP,⟨∅,h0,P.post_empty⟩,hc P hP⟩
  refine ⟨Y,hy,fun A hA ↦ (subset_iUnion₂ (s := fun B (_ : B ∈ H) ↦ B) A hA).trans hsub,
    (closed_pair hcl).1,?_,?_,fun P hP ↦ (hdiff P (horig P hP)).2⟩
  · intro P hP A hA b hb hbs x hx
    exact (closed_pair hcl).2 b hb hbs (mem_iUnion₂.mpr ⟨P,hP,mem_iUnion₂.mpr ⟨A,hA,hx⟩⟩)
  intro P hP A hA hPA
  exact (hdiff (P.post A) (mem_iUnion₂.mpr ⟨P,hP,⟨A,hA,rfl⟩,hPA⟩)).1

variable [LinearOrder ι]

def earlier (g : ι → Set α) : Set (Set α) :=
  {∅, ⋃ i, g i} ∪ (range g ∪ range (prior g))

lemma earlier_size {g : ι → Set α} (hm : ℵ₀ ≤ μ) (hi : #ι ≤ μ) :
    #(earlier g) ≤ μ :=
  bound_union hm (bound_count hm ((countable_singleton _).insert _))
    (bound_union hm (mk_range_le.trans hi) (mk_range_le.trans hi))

lemma earlier_small {g : ι → Set α} (hm : ℵ₀ ≤ μ) (hi : #ι ≤ μ)
    (hg : ∀ i, #(g i) ≤ μ) : ∀ A ∈ earlier g, #A ≤ μ := by
  have h := bound_iUnion hm hi hg
  rintro A (ha | (⟨i,rfl⟩ | ⟨i,rfl⟩))
  · rcases mem_insert_iff.mp ha with rfl | ha
    · exact bound_count hm countable_empty
    rw [mem_singleton_iff.mp ha]
    exact h
  · exact hg i
  exact (mk_le_mk_of_subset (show prior g i ⊆ ⋃ j, g j from
    iUnion₂_subset fun j _ ↦ subset_iUnion _ j)).trans h

def history (Y : ι → Set α) (i : ι) := earlier (fun j : Iio i ↦ Y j)

lemma history_empty (Y : ι → Set α) (i : ι) : ∅ ∈ history Y i :=
  .inl (mem_insert _ _)

lemma history_succ (Y : ι → Set α) {i j : ι} (hj : j < i) : Y j ∈ history Y i :=
  .inr (.inl ⟨⟨j,hj⟩,rfl⟩)

lemma history_prior (Y : ι → Set α) {i j : ι} (hj : j ≤ i) :
    prior Y j ∈ history Y i := by
  rcases hj.eq_or_lt with rfl | hj
  · left
    right
    rw [mem_singleton_iff,iUnion_subtype]
    rfl
  right
  right
  refine ⟨⟨j,hj⟩,?_⟩
  ext x
  rw [prior_mem,prior_mem]
  constructor
  · rintro ⟨k,hk,hx⟩
    exact ⟨k,hk,hx⟩
  rintro ⟨k,hk,hx⟩
  exact ⟨⟨k,hk.trans hj⟩,hk,hx⟩

variable [WellFoundedLT ι] {s : Scale μ ι}

lemma regular_chain (ih : Smaller C μ) (q : Schedule s D f)
    (hsize : ∀ i, #(Iic i) ≤ s.ν i) (hc : ∀ P ∈ D, P.inClass C) (hp : ∀ P ∈ D, Prep (p P)) :
    ∃ Y : ι → Set α, Monotone Y ∧ (∀ i, #(Y i) ≤ s.ν i) ∧
      ∀ i, Success C (q.d i) p (q.g i) (history Y i) (Y i) := by
  obtain ⟨Y,hy,hmon,hstep⟩ := choose_chain (fun i (A : Set α) ↦ #A ≤ s.ν i) (· ⊆ ·)
    (fun i g A ↦ Success C (q.d i) p (q.g i) (earlier g) A) (by
      intro i g hg _
      have hi := (mk_le_mk_of_subset Iio_subset_Iic_self).trans (hsize i)
      have hsm := earlier_small (g := g) (s.inf i) hi (fun j ↦
        (hg j).trans (s.mono (le_of_lt j.property)))
      obtain ⟨Y,hY,hs⟩ := (ih _ (s.lt i) (s.inf i)).success (s.inf i) (q.size i)
        (fun P hP ↦ hc P (q.sub _ hP)) (fun P hP ↦ hp P (q.sub _ hP))
        (q.rule i) (earlier_size (s.inf i) hi) hsm (.inl (mem_insert _ _))
      exact ⟨Y,hY,fun j ↦ hs.contains _ (.inr (.inl (mem_range_self j))),hs⟩)
  refine ⟨Y,?_,hy,hstep⟩
  intro i k hik
  rcases hik.eq_or_lt with rfl | hi
  · exact Subset.rfl
  exact hmon i k hi
end NW
