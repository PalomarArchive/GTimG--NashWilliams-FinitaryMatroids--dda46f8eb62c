module

public import NashWilliams.Finite

@[expose] public section

open Matroid Set
namespace NW
variable {α : Type*} {M N : Matroid α} {I J F A D : Set α} {x t i z : α}

/-- Membership in the closure of part of an independent set is tested
by omitting each unwanted coordinate in turn. -/
lemma span_of_omit (hi : M.Indep I) (hx : x ∈ M.closure I)
    (h : ∀ i ∈ I, i ∉ D → x ∈ M.closure (I \ {i})) : x ∈ M.closure D := by
  let S := {J | J ⊆ I ∧ x ∈ M.closure J}
  have hk : ⋂₀ S ⊆ D := by
    intro y hy
    have hyI := mem_sInter.mp hy I (show I ∈ S from ⟨Subset.rfl,hx⟩)
    by_contra hyD
    exact (mem_sInter.mp hy (I \ {y}) ⟨sdiff_subset,h y hyI hyD⟩).2 rfl
  apply M.closure_subset_closure hk
  rw [hi.closure_sInter_eq_biInter_closure_of_forall_subset (Js := S) ⟨I,Subset.rfl,hx⟩
    (fun _ hj ↦ hj.1)]
  exact mem_iInter₂.mpr fun _ hj ↦ hj.2

/-- An alternating walk to an M-free endpoint. F records its finite set
of vertices, including pivots. Walks need not be shortest or simple. -/
inductive Route (M N : Matroid α) (I : Set α) : α → Set α → Prop where
  | last {x : α} (hx : x ∈ M.E \ M.closure I) : Route M N I x {x}
  | step {x i z : α} {F : Set α} (hx : x ∈ M.closure I) (hi : i ∈ I)
      (hp : x ∉ M.closure (I \ {i})) (hz : z ∈ N.closure I)
      (hq : z ∉ N.closure (I \ {i})) (tail : Route M N I z F) :
      Route M N I x (insert x (insert i F))

def Can (M N : Matroid α) (I : Set α) (x : α) := ∃ F, Route M N I x F

def stuck (M N : Matroid α) (I : Set α) := {i | i ∈ I ∧ ¬ Can M N I i}

lemma stuck_subset : stuck M N I ⊆ I := fun _ h ↦ h.1

lemma pivot_can (hm : M.Indep I) (hi : i ∈ I) (hz : z ∈ N.closure I)
    (hq : z ∉ N.closure (I \ {i})) (hc : Can M N I z) : Can M N I i :=
  ⟨_, .step (M.subset_closure _ hm.subset_ground hi) hi
    (hm.notMem_closure_sdiff_of_mem hi) hz hq hc.choose_spec⟩

lemma stuck_spans (hm : M.Indep I) (hx : x ∈ M.E) (hc : ¬ Can M N I x) :
    x ∈ M.closure (stuck M N I) := by
  have hx' : x ∈ M.closure I := by
    by_contra h
    exact hc ⟨_,.last ⟨hx,h⟩⟩
  apply span_of_omit hm hx'
  intro i hi h
  by_contra hp
  have hcan : Can M N I i := by
    by_contra hn
    exact h ⟨hi,hn⟩
  obtain ⟨F,hF⟩ := hcan
  cases hF with
  | last h' => exact h'.2 (M.subset_closure _ hm.subset_ground hi)
  | @step _ j z G _ hj hq hz hr ht =>
    have hij : i = j := by
      by_contra hn
      exact hq (M.subset_closure _ (sdiff_subset.trans hm.subset_ground) ⟨hi,hn⟩)
    subst j
    exact hc ⟨_, .step hx' hi hp hz hr ht⟩

lemma Route.start (p : Route M N I x F) : x ∈ F := by
  cases p <;> simp

lemma Route.finite (p : Route M N I x F) : F.Finite := by
  induction p with
  | last => exact finite_singleton _
  | step _ _ _ _ _ _ ih => exact (ih.insert _).insert _

lemma Route.all_can (hm : M.Indep I) (p : Route M N I x F) :
    ∀ y ∈ F, Can M N I y := by
  induction p with
  | last h =>
    rintro y rfl
    exact ⟨_, .last h⟩
  | step hx hi hp hz hq ht ih =>
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | h
    · exact ⟨_, .step hx hi hp hz hq ht⟩
    rcases mem_insert_iff.mp h with rfl | h
    · exact pivot_can hm hi hz hq ⟨_,ht⟩
    exact ih _ h

lemma Route.second (hn : N.Indep I) (p : Route M N I x F) :
    F ⊆ insert x (N.closure I) := by
  induction p with
  | last => exact singleton_subset_iff.mpr (mem_insert _ _)
  | step _ hi _ hz _ _ ih =>
    exact insert_subset (mem_insert _ _) ((insert_subset
      (N.subset_closure _ hn.subset_ground hi) (ih.trans (insert_subset hz Subset.rfl))).trans
      (subset_insert _ _))

lemma Route.first (hm : M.Indep I) (p : Route M N I x F) :
    ∃ t ∈ F, t ∈ M.E \ M.closure I ∧ F ⊆ insert t (M.closure I) := by
  induction p with
  | last h => exact ⟨_,rfl,h,singleton_subset_iff.mpr (mem_insert _ _)⟩
  | step hx hi _ _ _ _ ih =>
    obtain ⟨t,ht,he,hs⟩ := ih
    exact ⟨t,mem_insert_of_mem _ (mem_insert_of_mem _ ht),he,
      insert_subset (mem_insert_of_mem _ hx) (insert_subset
        (mem_insert_of_mem _ (M.subset_closure _ hm.subset_ground hi)) hs)⟩

lemma Route.no_split (p : Route M N I x F) {G : Set α} (hFG : F ⊆ G)
    (hxA : x ∈ A)
    (ha : G ∩ A ⊆ M.closure ((I ∩ G ∩ A) ∪ (I \ G)))
    (hb : G \ A ⊆ N.closure (((I ∩ G) \ A) ∪ (I \ G))) : False := by
  induction p with
  | last h =>
    exact h.2 (M.closure_subset_closure (union_subset
      (inter_subset_left.trans inter_subset_left) sdiff_subset) (ha ⟨hFG rfl,hxA⟩))
  | @step x i z F _ hi hp _ hq ht ih =>
    have hiG := hFG (mem_insert_of_mem x (mem_insert i F))
    have hiA : i ∈ A := by
      by_contra h
      apply hp
      refine M.closure_subset_closure ?_ (ha ⟨hFG (mem_insert _ _),hxA⟩)
      rintro y (hy | hy)
      · exact ⟨hy.1.1, fun e ↦ h ((show y = i from e) ▸ hy.2)⟩
      · exact ⟨hy.1, fun e ↦ hy.2 ((show y = i from e).symm ▸ hiG)⟩
    have hsub : F ⊆ G := (subset_insert i F).trans ((subset_insert x _).trans hFG)
    apply ih hsub
    by_contra h
    apply hq
    refine N.closure_subset_closure ?_ (hb ⟨hsub ht.start,h⟩)
    rintro y (hy | hy)
    · exact ⟨hy.1.1, fun e ↦ hy.2 ((show y = i from e).symm ▸ hiA)⟩
    · exact ⟨hy.1, fun e ↦ hy.2 ((show y = i from e).symm ▸ hiG)⟩

/-- An augmentation leaves stuck coordinates untouched. For each such
coordinate i the new N-basis off i lies in the enlarged flat off i. -/
lemma augment (hE : M.E = N.E) (hm : M.Indep I) (hn : N.Indep I)
    (hx : x ∉ N.closure I) (hc : Can M N I x) :
    ∃ J t, M.Indep J ∧ N.Indep J ∧ t ∈ N.closure J ∧ t ∈ M.E \ M.closure I ∧
      M.closure J = M.closure (insert t I) ∧ N.closure J = N.closure (insert x I) ∧
      stuck M N I ⊆ J ∧ ∀ i ∈ stuck M N I,
        J \ {i} ⊆ N.closure (insert x (I \ {i})) := by
  obtain ⟨F,p⟩ := hc
  obtain ⟨t,ht,ht',hs⟩ := p.first hm
  have hf := hs.trans (insert_subset ht'.1 (M.closure_subset_ground I))
  have hblock : ∀ A : Set α, F ∩ A ⊆ M.closure ((I ∩ F ∩ A) ∪ (I \ F)) →
      F \ A ⊆ N.closure (((I ∩ F) \ A) ∪ (I \ F)) → False := by
    intro A ha hb
    apply p.no_split Subset.rfl _ ha hb
    by_contra h
    exact hx (N.closure_subset_closure (union_subset
      (sdiff_subset.trans inter_subset_left) sdiff_subset) (hb ⟨p.start,h⟩))
  obtain ⟨J,hj,hj',hmj,hnj,hmc,hnc⟩ := window_augment hE hm hn p.finite hf p.start
    hx (p.second hn) ht ht'.2 hs hblock
  have hxe := (hf.trans_eq hE) p.start
  refine ⟨J,t,hmj,hnj,by
    rw [hnc]
    exact (insert_subset (N.subset_closure _ (insert_subset hxe hn.subset_ground)
      (mem_insert x I)) (N.closure_subset_closure (subset_insert x I))) (p.second hn ht),
    ht',hmc,hnc,fun i hi ↦ hj ⟨hi.1,fun h ↦ hi.2
    (p.all_can hm i h)⟩,?_⟩
  intro i hi z hz
  have hss := N.subset_closure (insert x (I \ {i}))
    (insert_subset hxe (sdiff_subset.trans hn.subset_ground))
  rcases hj' hz.1 with h | h
  · exact hss (mem_insert_of_mem _ ⟨h,hz.2⟩)
  rcases mem_insert_iff.mp (p.second hn h) with he | he
  · exact hss (mem_insert_iff.mpr (.inl he))
  apply N.closure_subset_closure (subset_insert _ _)
  by_contra hq
  exact hi.2 (pivot_can hm hi.1 he hq (p.all_can hm z h))

end NW
