module

public import NashWilliams.TraceCuts

@[expose] public section

open Matroid Filter Set
namespace NW
variable {α ι : Type*} {M N : Matroid α} {U X Z : Set α}

/-- Intersections with a closed domain preserve a countable rule. -/
lemma trace_within {p : Set α → Prop} (h : ∀ᶠ Z in traces α, p Z) :
    ∃ g, CRule g ∧ ∀ U, Closed g U → ∀ᶠ Z in traces α, p (U ∩ Z) := by
  obtain ⟨g,hg,hp⟩ := traces_iff.mp h
  refine ⟨g,hg,fun U hu ↦ traces_iff.mpr ⟨g,hg,fun Z hz hc ↦
    hp _ (hz.mono inter_subset_right) ?_⟩⟩
  intro a ha hs
  exact subset_inter (hu a ha (hs.trans inter_subset_left)) (hc a ha (hs.trans inter_subset_right))

lemma tr_tr (M : Matroid α) (U Z : Set α) :
    tr (tr M U) Z = tr M (U ∩ Z) := by
  apply Matroid.ext_indep (by rw [tr_ground,tr_ground,tr_ground,inter_assoc])
  intro I _
  rw [tr_indep,tr_indep,tr_indep,subset_inter_iff,and_assoc]

lemma tr_commute_inter (h : tr (M ／ X) (U ∩ Z) = tr M (U ∩ Z) ／ (X ∩ (U ∩ Z)))
    (h' : tr (tr M U ／ X) Z = tr (tr M U) Z ／ (X ∩ Z)) :
    tr (tr M U ／ X) Z = tr (M ／ X) (U ∩ Z) := by
  rw [h',tr_tr,h]
  rw [← (tr M (U ∩ Z)).contract_inter_ground_eq (X ∩ Z),
      ← (tr M (U ∩ Z)).contract_inter_ground_eq (X ∩ (U ∩ Z)),tr_ground]
  congr 1
  tauto_set

variable [M.Finitary] [N.Finitary]

lemma bad_prescription (he : M.E = N.E) (X : Set α) :
    ∃ g, CRule g ∧ ∀ U, Closed g U → V (tr M U ／ X) (tr N U ／ X) → V (M ／ X) (N ／ X) := by
  by_cases h : V (M ／ X) (N ／ X)
  · exact ⟨fun _ ↦ ∅,fun _ _ ↦ countable_empty,fun _ _ _ ↦ h⟩
  obtain ⟨g,hg,hbad⟩ := trace_within ((not_V_hindered (contract_eq he X) h).and
    ((trace_contract M X).and (trace_contract N X)))
  refine ⟨g,hg,?_⟩
  intro U hu hv
  obtain ⟨Z,⟨hh,hM,hN⟩,⟨hm,hn⟩,hz⟩ := ((hbad U hu).and
    (((trace_contract (tr M U) X).and (trace_contract (tr N U) X)).and hv)).exists
  rw [tr_commute_inter hM hm,tr_commute_inter hN hn] at hz
  exact (hz hh).elim

lemma combine_rule {g g' : Set α → Set α} (hg : CRule g) (hg' : CRule g') :
    CRule (fun a ↦ g a ∪ g' a) :=
  fun a ha ↦ (hg a ha).union (hg' a ha)

lemma closed_pair {g g' : Set α → Set α} (h : Closed (fun a ↦ g a ∪ g' a) U) :
    Closed g U ∧ Closed g' U :=
  ⟨fun a ha hs ↦ subset_union_left.trans (h a ha hs),
   fun a ha hs ↦ subset_union_right.trans (h a ha hs)⟩

/-- Noncovering version of Proposition 5.3. Only one countable rule
is prescribed at a given cut. The union U need not contain the ground. -/
theorem V.prescriptions (hv : V M N) (he : M.E = N.E) :
    ∃ g : Set α → Set α → Set α, (∀ A, CRule (g A)) ∧
      ∀ (f : Filter ι) [f.NeBot] (X : ι → Set α) (U : Set α), Covers f X U →
        Presses f X → (∀ᶠ i in f, Closed (g (X i)) U) →
        ∀ᶠ i in f, V (M ／ X i) (N ／ X i) := by
  obtain ⟨g,hg,hu⟩ := trace_within hv
  choose b hb hbad using bad_prescription he
  refine ⟨fun A a ↦ g a ∪ b A a,fun A ↦ combine_rule hg (hb A),?_⟩
  intro f _ X U hcov hp hclosed
  obtain ⟨i,hi⟩ := hclosed.exists
  have hv' : V (tr M U) (tr N U) := by
    apply (hu U (closed_pair hi).1).mono
    intro Z hz
    rw [tr_tr,tr_tr]
    exact hz
  have hcov' : Covers f X (tr M U).E :=
    fun S hS hf ↦ hcov S (hS.trans inter_subset_right) hf
  exact (hclosed.and (hv'.contract_covering (tr_eq he U) hcov' hp)).mono fun i h ↦
    hbad _ _ (closed_pair h.1).2 h.2
end NW
