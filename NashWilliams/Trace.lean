module

public import NashWilliams.Rules

@[expose] public section

open Set Matroid Filter
namespace NW
variable {α : Type*} {M N : Matroid α} {X Y Z I B T : Set α}

abbrev tr (M : Matroid α) (Z : Set α) := M ↾ (M.E ∩ Z)
lemma tr_ground (M : Matroid α) (Z : Set α) : (tr M Z).E = M.E ∩ Z := rfl
lemma tr_eq (hE : M.E = N.E) (Z : Set α) : (tr M Z).E = (tr N Z).E := by
  rw [tr_ground,tr_ground,hE]

lemma tr_indep : (tr M Z).Indep I ↔ M.Indep I ∧ I ⊆ Z := by
  rw [tr, restrict_indep_iff]
  exact ⟨fun h ↦ ⟨h.1,h.2.trans inter_subset_right⟩,fun h ↦
    ⟨h.1,subset_inter h.1.subset_ground h.2⟩⟩

lemma tr_base : (tr M Z).IsBase I ↔ M.IsBasis I (M.E ∩ Z) :=
  isBase_restrict_iff inter_subset_left

lemma tr_basis : (tr M Z).IsBasis I X ↔ M.IsBasis I X ∧ X ⊆ Z := by
  rw [tr,isBasis_restrict_iff inter_subset_left]
  exact ⟨fun h ↦ ⟨h.1,h.2.trans inter_subset_right⟩,fun h ↦
    ⟨h.1,subset_inter h.1.subset_ground h.2⟩⟩

lemma tr_closure (hI : I ⊆ Z) (h : I ⊆ M.E) :
    (tr M Z).closure I = M.closure I ∩ Z := by
  rw [tr,restrict_closure_eq _ (subset_inter h hI) inter_subset_left]
  have := M.closure_subset_ground I
  tauto_set

lemma tr_delete (M : Matroid α) (X Z : Set α) :
    tr (M ＼ X) Z = tr M Z ＼ (X ∩ Z) := by
  apply Matroid.ext_indep (by simp only [tr_ground,delete_ground]; tauto_set)
  intro I hI
  rw [tr_indep,delete_indep_iff,delete_indep_iff,tr_indep]
  simp only [disjoint_iff_inter_eq_empty]
  constructor
  · rintro ⟨⟨hi,h⟩,hs⟩
    exact ⟨⟨hi,hs⟩,by tauto_set⟩
  · rintro ⟨⟨hi,hs⟩,h⟩
    exact ⟨⟨hi,by tauto_set⟩,hs⟩

lemma trace_span [M.Finitary] (h : X ⊆ M.closure B) :
    ∀ᶠ Z in traces α, X ∩ Z ⊆ M.closure (B ∩ Z) := by
  have he : ∀ x : α, ∀ᶠ Z in traces α, x ∈ X → x ∈ M.closure (B ∩ Z) := by
    intro x
    by_cases hx : x ∈ X
    · obtain ⟨F,hf,hfin,-,hs⟩ := exists_mem_finite_closure_of_mem_closure (h hx)
      exact (trace_subset hfin.countable).mono fun Z hz _ ↦
        M.closure_subset_closure (subset_inter hf hz) hs
    exact Eventually.of_forall fun _ h' ↦ (hx h').elim
  exact (trace_all he).mono fun _ hz x hx ↦ hz x hx.2 hx.1

lemma trace_basis [M.Finitary] (h : M.IsBasis B X) :
    ∀ᶠ Z in traces α, M.IsBasis (B ∩ Z) (X ∩ Z) :=
  (trace_span h.subset_closure).mono fun Z hs ↦
    (h.indep.inter_right Z).isBasis_of_subset_of_subset_closure
      (inter_subset_inter h.subset Subset.rfl) hs

lemma trace_base [M.Finitary] (h : M.IsBase B) :
    ∀ᶠ Z in traces α, (tr M Z).IsBase (B ∩ Z) :=
  (trace_basis h.isBasis_ground).mono fun _ hz ↦ tr_base.2 hz

lemma indep_append (hi : M.Indep I) (hs : I ⊆ X) (hX : X ⊆ M.E)
    (hj : (M ／ X).Indep Y) : M.Indep (I ∪ Y) := by
  obtain ⟨J,hJ,hIJ⟩ := hi.subset_isBasis_of_subset hs hX
  exact (lift_indep hJ hj).subset (union_subset_union hIJ Subset.rfl)

/-- Both basis traces are needed, including the trace of a full extension. -/
lemma commute_of_bases (ht : M.IsBasis T X) (htb : T ⊆ B) (hb : M.Indep B)
    (hz : M.IsBasis (B ∩ Z) (M.E ∩ Z)) (hx : M.IsBasis (T ∩ Z) (X ∩ Z)) :
    tr (M ／ X) Z = tr M Z ／ (X ∩ Z) := by
  have hi : (M ／ (M.E ∩ Z)).Indep (T \ Z) := by
    rw [hz.contract_indep_iff]
    exact ⟨hb.subset (by tauto_set),disjoint_left.2 fun _ h h' ↦ h'.2 h.2⟩
  have htx : (tr M Z).IsBasis (T ∩ Z) (X ∩ Z) := tr_basis.2 ⟨hx,inter_subset_right⟩
  apply Matroid.ext_indep (by simp only [tr_ground,contract_ground]; tauto_set)
  intro I hI
  rw [tr_ground,contract_ground] at hI
  rw [tr_indep,ht.contract_indep_iff,htx.contract_indep_iff,tr_indep]
  constructor
  · rintro ⟨⟨hind,hd⟩,hz'⟩
    exact ⟨⟨hind.subset (by tauto_set),by tauto_set⟩,hd.mono_left inter_subset_left⟩
  · rintro ⟨⟨hind,hsub⟩,-⟩
    have hi' := indep_append hind (subset_inter hind.subset_ground hsub) inter_subset_left hi
    exact ⟨⟨hi'.subset (by tauto_set), disjoint_left.2 fun _ h h' ↦ (hI h').1.2 h⟩,
      hI.trans inter_subset_right⟩

lemma trace_contract (M : Matroid α) [M.Finitary] (X : Set α) :
    ∀ᶠ Z in traces α, tr (M ／ X) Z = tr M Z ／ (X ∩ Z) := by
  obtain ⟨T,hT⟩ := M.exists_isBasis (X ∩ M.E) inter_subset_right
  obtain ⟨B,hB,htb⟩ := hT.indep.exists_isBase_superset
  apply ((trace_basis hB.isBasis_ground).and (trace_basis hT)).mono
  rintro Z ⟨hz,hx⟩
  rw [← M.contract_inter_ground_eq X,commute_of_bases hT htb hB.indep hz hx,
    show X ∩ M.E ∩ Z = (X ∩ Z) ∩ (tr M Z).E by rw [tr_ground]; tauto_set,
    contract_inter_ground_eq]

lemma trace_onto (M : Matroid α) [M.Finitary] (X : Set α) :
    ∀ᶠ Z in traces α, tr (onto M X) Z = onto (tr M Z) (X ∩ Z) := by
  apply (trace_contract M (M.E \ X)).mono
  intro Z h
  rw [onto,h,onto,tr_ground]
  congr 1
  tauto_set

def V (M N : Matroid α) := ∀ᶠ Z in traces α, Unhindered (tr M Z) (tr N Z)
def LocalMatching (M N : Matroid α) := ∀ᶠ Z in traces α, Matchable (tr M Z) (tr N Z)

lemma V.localMatching [M.Finitary] [N.Finitary] (hE : M.E = N.E) (h : V M N) :
    LocalMatching M N :=
  (trace_countable.and h).mono fun Z hz ↦ countable_matchable (tr_eq hE Z)
    (hz.1.mono inter_subset_right) hz.2

end NW
