module

public import NashWilliams.Cuts

@[expose] public section

open Matroid Set Cardinal
namespace NW
universe u

structure Pair (α : Type u) where
  M : Matroid α
  N : Matroid α
  eq : M.E = N.E
  fm : M.Finitary
  fn' : N.Finitary

attribute [instance] Pair.fm Pair.fn'

variable {α ι : Type u} {P : Pair α} {I X Y : Set α}

def Pair.post (P : Pair α) (X : Set α) : Pair α :=
  ⟨P.M ／ X,P.N ／ X,contract_eq P.eq X,inferInstance,inferInstance⟩

def Pair.matches (P : Pair α) (X : Set α) := Matchable (tr P.M X) (tr P.N X)

def Pair.inClass (P : Pair α) (C : Matroid α → Matroid α → Prop) := C P.M P.N

lemma Pair.post_empty (P : Pair α) : P.post ∅ = P := by
  cases P
  simp [post]

lemma Pair.post_post (P : Pair α) (h : X ⊆ Y) : (P.post X).post Y = P.post Y := by
  simp [post,contract_contract,union_eq_self_of_subset_left h]

lemma Pair.matches_iff : P.matches X ↔ ∃ I, P.M.Indep I ∧ P.N.IsBasis I (P.N.E ∩ X) := by
  constructor
  · rintro ⟨I,hi,hb⟩
    exact ⟨I,(tr_indep.mp hi).1,tr_base.mp hb⟩
  rintro ⟨I,hi,hb⟩
  exact ⟨I,tr_indep.2 ⟨hi,hb.subset.trans inter_subset_right⟩,tr_base.2 hb⟩

lemma matches_of_span (hi : P.M.Indep I) (hs : I ⊆ X) (hn : P.N.E ∩ X ⊆ P.N.closure I) :
    P.matches X := by
  have he := tr_eq P.eq X
  apply matchable_of_span (tr_indep.mpr ⟨hi,hs⟩) _ he
  rw [tr_closure hs (hi.subset_ground.trans_eq P.eq)]
  exact subset_inter hn inter_subset_right

/-- The weak form of a matching on a successive difference. -/
def Joins (P : Pair α) (X Y I : Set α) :=
  I ⊆ Y ∧ (P.M ／ X).Indep I ∧ P.N.E ∩ Y ⊆ P.N.closure (I ∪ (P.N.E ∩ X))

lemma joins_of_post (h : (P.post X).matches Y) : ∃ I, Joins P X Y I := by
  obtain ⟨I,hi,hb⟩ := Pair.matches_iff.mp h
  change (P.N ／ X).IsBasis I ((P.N ／ X).E ∩ Y) at hb
  refine ⟨I,hb.subset.trans inter_subset_right,hi,?_⟩
  have hs := hb.subset_closure
  rw [contract_closure_eq,contract_ground] at hs
  rintro x ⟨hx,hy⟩
  by_cases hX : x ∈ X
  · exact P.N.subset_closure_of_subset' subset_union_right inter_subset_left ⟨hx,hX⟩
  have hx' := (hs ⟨⟨hx,hX⟩,hy⟩).1
  rw [← P.N.closure_inter_ground] at hx'
  exact P.N.closure_subset_closure (by tauto_set) hx'

lemma joins_of_trim (hi : P.M.Indep I) (hs : I ⊆ Y)
    (hn : P.N.E ∩ Y ⊆ P.N.closure I) {B : Set α} (hb : P.M.Indep B) (hsub : I ⊆ B)
    (ht : P.M.E ∩ X ⊆ P.M.closure (B ∩ X)) : Joins P X Y (I \ X) := by
  have hbx := (hb.inter_right X).isBasis_of_subset_of_subset_closure
    (inter_subset_inter hb.subset_ground Subset.rfl) ht
  refine ⟨sdiff_subset.trans hs,?_,hn.trans (P.N.closure_subset_closure ?_)⟩
  · rw [← P.M.contract_inter_ground_eq,inter_comm X P.M.E,hbx.contract_indep_iff]
    exact ⟨hb.subset (union_subset (sdiff_subset.trans hsub) inter_subset_left),
      disjoint_left.2 fun _ hx hy ↦ hy.2 hx.2⟩
  intro x hx
  by_cases hx' : x ∈ X
  · exact .inr ⟨hi.subset_ground.trans_eq P.eq hx,hx'⟩
  exact .inl ⟨hx,hx'⟩

section Join
variable [LinearOrder ι] [WellFoundedLT ι] {A J : ι → Set α}

omit [WellFoundedLT ι] in
lemma independent_layers {M : Matroid α} [M.Finitary]
    (hs : ∀ i, J i ⊆ A i) (hi : ∀ i, (M ／ prior A i).Indep (J i)) :
    M.Indep (⋃ i, J i) := by
  have hg := iUnion_subset fun i ↦ (hi i).of_contract.subset_ground
  by_contra hn
  obtain ⟨C,hC,hc⟩ := ((not_indep_iff hg).1 hn).exists_isCircuit_subset
  choose f hf using fun x : C ↦ mem_iUnion.mp (hC x.property)
  have : Finite C := hc.finite
  have : Nonempty C := hc.nonempty.to_subtype
  obtain ⟨x,_,hx⟩ := (finite_univ (α := C)).exists_maximalFor f _ univ_nonempty
  have hd := hc.contract_dep_of_not_subset (C := prior A (f x))
    (fun h ↦ ((hi (f x)).subset_ground (hf x)).2 (h x.property))
  apply hd.not_indep ((hi (f x)).subset ?_)
  rintro y ⟨hy,hn'⟩
  let z : C := ⟨y,hy⟩
  have hle : f x ≤ f z := le_of_not_gt fun hlt ↦
    hn' (prior_mem.mpr ⟨f z,hlt,hs _ (hf z)⟩)
  rw [le_antisymm hle (hx (mem_univ z) hle)]
  exact hf z

lemma match_layers (hj : ∀ i, Joins P (prior A i) (A i) (J i)) :
    P.matches (⋃ i, A i) := by
  have hi := independent_layers (fun i ↦ (hj i).1) (fun i ↦ (hj i).2.1)
  apply matches_of_span hi (iUnion_mono fun i ↦ (hj i).1)
  suffices ∀ i, P.N.E ∩ A i ⊆ P.N.closure (⋃ i, J i) by
    rintro x ⟨hx,hy⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact this i ⟨hx,hi⟩
  intro i
  induction i using (wellFounded_lt (α := ι)).induction with
  | h i ih =>
    refine (hj i).2.2.trans (closure_subset_closure_of_subset_closure
      (union_subset (P.N.subset_closure_of_subset' (subset_iUnion J i)
        ((hj i).2.1.of_contract.subset_ground.trans_eq P.eq)) ?_))
    rintro x ⟨hx,hx'⟩
    obtain ⟨k,hk,hk'⟩ := prior_mem.mp hx'
    exact ih k hk ⟨hx,hk'⟩

lemma match_layers_post (h : ∀ i, (P.post (prior A i)).matches (A i)) :
    P.matches (⋃ i, A i) := by
  choose J hj using fun i ↦ joins_of_post (h i)
  exact match_layers hj
end Join
end NW
