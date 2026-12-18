module

public import NashWilliams.Diagram

@[expose] public section

open Matroid Set Filter
namespace NW
universe u
variable {α : Type u} {M N : Matroid α} {X Z : Set α}
variable [M.Finitary] [N.Finitary]

def detected (M N : Matroid α) :=
  {x | ∃ᶠ Z in traces α, x ∈ largest (tr M Z) (tr N Z)}

lemma detected_subset (M N : Matroid α) : detected M N ⊆ M.E := by
  intro x hx
  obtain ⟨Z,hz⟩ := (show ∃ᶠ Z in traces α, x ∈ largest (tr M Z) (tr N Z) from hx).exists
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact (i.property.choose_spec.1.subset_ground hi).1

/-- All point questions are decided simultaneously using one rule. -/
lemma trace_largest (he : M.E = N.E) :
    ∀ᶠ Z in traces α, largest (tr M Z) (tr N Z) = detected M N ∩ Z := by
  have hall : ∀ x : α, ∀ᶠ Z in traces α,
      x ∈ largest (tr M Z) (tr N Z) ↔ x ∈ detected M N := by
    intro x
    by_cases h : x ∈ detected M N
    · exact (trace_wave_point he h).mono fun _ hx ↦ iff_of_true hx h
    exact (not_frequently.mp h).mono fun _ hx ↦ iff_of_false hx h
  apply (trace_all hall).mono
  intro Z hz
  ext x
  constructor
  · intro hx
    have hxz := ((largest_wave (tr_eq he Z)).choose_spec.1.subset_ground hx).2
    exact ⟨(hz x hxz).1 hx,hxz⟩
  exact fun h ↦ (hz x h.2).2 h.1

lemma detected_residual (he : M.E = N.E) :
    V (M ／ detected M N) (N ＼ detected M N) := by
  apply ((trace_contract M (detected M N)).and (trace_largest he)).mono
  rintro Z ⟨hc,hw⟩
  rw [hc,tr_delete,← hw]
  exact (residual_waveless (tr_eq he Z)).unhindered

/-- Conclusion of the simultaneous induction for a class, on this
ambient type. Membership on a minor uses the same ambient type. -/
def Global (C : Matroid α → Matroid α → Prop) :=
  ∀ (A B : Matroid α) [A.Finitary] [B.Finitary], A.E = B.E → C A B → Matchable A B

def Local (C : Matroid α → Matroid α → Prop) :=
  ∀ (A B : Matroid α) [A.Finitary] [B.Finitary], A.E = B.E → C A B → LocalMatching A B

lemma local_V : Local (V (α := α)) := fun _ _ _ _ he hv ↦ hv.localMatching he

lemma detected_complement_wave (h : Global (V (α := α))) (he : M.E = N.E) :
    Wave M N (M.E \ detected N M) := by
  obtain ⟨I,hi,hb⟩ := h _ _ (by simp [he]) (detected_residual he.symm)
  rw [delete_eq_restrict,isBase_restrict_iff sdiff_subset] at hb
  refine ⟨I,hb,?_⟩
  rw [onto,he,sdiff_sdiff_cancel_left (detected_subset N M)]
  exact hi

omit [M.Finitary] [N.Finitary] in
lemma wave_ground_matchable (he : M.E = N.E) (hw : Wave N M N.E) : Matchable M N := by
  obtain ⟨H,hb,hi⟩ := hw
  rw [onto,he,sdiff_self,contract_empty] at hi
  exact ⟨H,hi,isBasis_ground_iff.mp hb⟩

lemma Waveless.localMatching (hw : Waveless M N) (he : M.E = N.E)
    (h : Global (V (α := α))) : LocalMatching M N := by
  have hd : detected N M = N.E := by
    have hs := sdiff_eq_empty.mp (hw (detected_complement_wave h he))
    exact Subset.antisymm (detected_subset N M) (he ▸ hs)
  apply (trace_largest he.symm).mono
  intro Z hz
  have hfull := largest_wave (tr_eq he.symm Z)
  rw [hz,hd] at hfull
  exact wave_ground_matchable (tr_eq he Z) hfull

lemma local_unhindered (h : Global (V (α := α))) : Local (Unhindered (α := α)) := by
  intro M N _ _ he hu
  let W := largest M N
  obtain ⟨H,hb,hi⟩ := largest_wave he
  have hbase := hu.base he hb hi
  have hr := (residual_waveless he).localMatching (by simp [he]) h
  apply (((trace_basis hb).and (trace_base hbase)).and
    (((trace_contract M W).and (trace_onto N W)).and hr)).mono
  rintro Z ⟨⟨hm,hn⟩,⟨hc,ho⟩,hj⟩
  change (tr (onto N W) Z).IsBase (H ∩ Z) at hn
  change Matchable (tr (M ／ W) Z) (tr (N ＼ W) Z) at hj
  rw [ho] at hn
  rw [hc,tr_delete] at hj
  exact matchable_of_residual (tr_eq he Z) (tr_basis.2 ⟨hm,inter_subset_right⟩) hn hj

/-- The two uses of the induction theorem, with separate premises.
There is no assumption of a matching on any large trace. -/
theorem two_passes (he : M.E = N.E)
    (first : Local (V (α := α)) → Global (V (α := α)))
    (second : Local (Unhindered (α := α)) → Global (Unhindered (α := α))) :
    M.SatisfiesIntersection N :=
  intersection_of_matchable_unhindered he (second (local_unhindered (first local_V)))

end NW
