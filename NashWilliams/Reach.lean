module

public import NashWilliams.Trace

@[expose] public section

open Matroid Set
namespace NW

variable {α : Type*} {M Q N : Matroid α} {W H C D L R : Set α} {x y i : α}

structure Bases (M Q : Matroid α) (H C : Set α) : Prop where
  first : M.IsBasis H Q.E
  second : Q.IsBase C
  sub : H ⊆ C

/-- The positive form of a support incidence. It can be certified by
finitely many coordinates of the original matroid, even in a minor. -/
def Uses (M : Matroid α) (H : Set α) (x i : α) :=
  i ∈ M.closure (insert x (H \ {i}))

lemma Uses.omit (h : Uses M H x i) (hi : i ∈ H) (hh : M.Indep H) :
    x ∉ M.closure (H \ {i}) :=
  (closure_exchange (show i ∈ M.closure (insert x (H \ {i})) \ M.closure (H \ {i}) from
    ⟨h,hh.notMem_closure_sdiff_of_mem hi⟩)).2

lemma uses_of_omit (hx : x ∈ M.closure H) (hi : i ∈ H)
    (hn : x ∉ M.closure (H \ {i})) : Uses M H x i :=
  (closure_exchange (show x ∈ M.closure (insert i (H \ {i})) \ M.closure (H \ {i}) from
    ⟨by rwa [insert_sdiff_singleton,insert_eq_of_mem hi],hn⟩)).1

/-- A family of paths starting at all spare coordinates. D bounds the
vertices. Both types of arc may be used for the first step. -/
inductive Reach (M Q : Matroid α) (H C D : Set α) : α → Prop
  | start {x : α} (hx : x ∈ C \ H) (hd : x ∈ D) : Reach M Q H C D x
  | left {x i : α} (prev : Reach M Q H C D x) (hi : i ∈ H) (hd : i ∈ D)
      (hu : Uses M H x i) : Reach M Q H C D i
  | right {i x : α} (prev : Reach M Q H C D i) (hi : i ∈ C) (hx : x ∈ Q.E)
      (hd : x ∈ D) (hu : Uses Q C x i) : Reach M Q H C D x

def region (M Q : Matroid α) (H C : Set α) :=
  {x | Reach M Q H C univ x}

lemma Reach.mem (h : Reach M Q H C D x) : x ∈ D := by
  cases h <;> assumption

lemma Reach.mono (h : Reach M Q H C D x) (hs : D ⊆ L) : Reach M Q H C L x := by
  induction h with
  | start hx hd => exact .start hx (hs hd)
  | left _ hi hd hu ih => exact .left ih hi (hs hd) hu
  | right _ hi hx hd hu ih => exact .right ih hi hx (hs hd) hu

lemma Reach.region_mem (h : Reach M Q H C D x) : x ∈ region M Q H C :=
  h.mono (subset_univ _)

lemma Reach.finite (h : Reach M Q H C D x) :
    ∃ A : Set α, A.Finite ∧ A ⊆ region M Q H C ∧ Reach M Q H C A x := by
  induction h with
  | @start x hx hd =>
    exact ⟨{x},finite_singleton _,singleton_subset_iff.mpr
      (Reach.start hx (mem_univ x)),.start hx rfl⟩
  | @left x i p hi hd hu ih =>
    obtain ⟨A,hf,hs,hr⟩ := ih
    exact ⟨insert i A,hf.insert _,insert_subset (Reach.left p.region_mem hi (mem_univ _) hu) hs,
      .left (hr.mono (subset_insert _ _)) hi (mem_insert _ _) hu⟩
  | @right i x p hi hx hd hu ih =>
    obtain ⟨A,hf,hs,hr⟩ := ih
    exact ⟨insert x A,hf.insert _,insert_subset
      (Reach.right p.region_mem hi hx (mem_univ _) hu) hs,
      .right (hr.mono (subset_insert _ _)) hi hx (mem_insert _ _) hu⟩

lemma Bases.region_subset (h : Bases M Q H C) : region M Q H C ⊆ Q.E := by
  intro x hx
  cases hx with
  | start hx => exact h.second.subset_ground hx.1
  | left _ hi => exact h.first.subset hi
  | right _ _ hx => exact hx

lemma Bases.region_basis (h : Bases M Q H C) :
    M.IsBasis (H ∩ region M Q H C) (region M Q H C) := by
  apply (h.first.indep.inter_right _).isBasis_of_subset_of_subset_closure inter_subset_right
  intro x hx
  have hs := h.first.subset_closure (h.region_subset hx)
  apply span_of_omit h.first.indep hs
  intro i hi hnot
  by_contra hn
  exact hnot ⟨hi,Reach.left hx hi (mem_univ _) (uses_of_omit hs hi hn)⟩

lemma Bases.outside (h : Bases M Q H C) :
    Q.IsBasis (C \ region M Q H C) (Q.E \ region M Q H C) := by
  apply (h.second.indep.sdiff _).isBasis_of_subset_of_subset_closure
    (sdiff_subset_sdiff_left h.second.subset_ground)
  rintro x ⟨hx,hnx⟩
  have hs := h.second.isBasis_ground.subset_closure hx
  apply span_of_omit h.second.indep hs
  intro i hi hn
  by_contra hnot
  exact hn ⟨hi,fun hr ↦ hnx (Reach.right hr hi hx (mem_univ _) (uses_of_omit hs hi hnot))⟩

lemma Bases.region_base (h : Bases M Q H C) :
    (onto Q (region M Q H C)).IsBase (C ∩ region M Q H C) := by
  let R := region M Q H C
  have hi : (onto Q R).Indep (C ∩ R) := by
    rw [onto,h.outside.contract_indep_iff]
    exact ⟨h.second.indep.subset (by tauto_set),disjoint_left.mpr fun _ hh hh' ↦ hh.2 hh'.2⟩
  apply hi.isBase_of_spanning
  rw [spanning_iff_ground_subset_closure hi.subset_ground,onto,contract_ground,contract_closure_eq]
  intro x hx
  refine ⟨?_,hx.2⟩
  have := h.second.subset_ground
  exact Q.closure_subset_closure (show C ⊆ C ∩ R ∪ (Q.E \ R) by tauto_set)
    (h.second.isBasis_ground.subset_closure hx.1)

lemma Bases.region_indep (h : Bases M Q H C) (hs : L ⊆ R) (hr : R = region M Q H C)
    (hi : Q.Indep (L ∪ (C \ R))) : (onto Q R).Indep L := by
  subst R
  rw [onto,h.outside.contract_indep_iff]
  exact ⟨hi,disjoint_left.2 fun _ hx hy ↦ hx.2 (hs hy)⟩

end NW
