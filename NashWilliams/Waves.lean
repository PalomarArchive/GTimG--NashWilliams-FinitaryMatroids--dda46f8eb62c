module

public import NashWilliams.Intersection
public import Mathlib.Combinatorics.Matroid.Minor.Contract
public import Mathlib.Tactic.TautoSet

@[expose] public section

open Set Matroid
namespace NW

variable {α : Type*} {M N : Matroid α} {W H X Y I J : Set α}

/-- Contraction *onto* a set, as opposed to contraction by that set. -/
abbrev onto (N : Matroid α) (W : Set α) := N ／ (N.E \ W)

def Wave (M N : Matroid α) (W : Set α) : Prop :=
  ∃ H, M.IsBasis H W ∧ (onto N W).Indep H

def Hindered (M N : Matroid α) : Prop :=
  ∃ W H j, M.IsBasis H W ∧ j ∈ W \ H ∧ (onto N W).Indep (insert j H)

def Unhindered (M N : Matroid α) := ¬ Hindered M N

def Matchable (M N : Matroid α) := ∃ I, M.Indep I ∧ N.IsBase I

def Waveless (M N : Matroid α) := ∀ ⦃W⦄, Wave M N W → W = ∅

lemma onto_ground (hW : W ⊆ N.E) : (onto N W).E = W :=
  sdiff_sdiff_cancel_left hW

lemma onto_contract (hW : W ⊆ N.E \ X) : onto (N ／ X) W = onto N W := by
  unfold onto
  rw [contract_ground, contract_contract, ← contract_inter_ground_eq N (X ∪ _)]
  congr 1
  tauto_set

lemma wave_of_span (hH : H ⊆ W) (hs : W ⊆ M.closure H)
    (hi : (onto N W).Indep H) : Wave M N W := by
  obtain ⟨B, hB⟩ := M.exists_isBasis H (hH.trans (hs.trans (M.closure_subset_ground H)))
  refine ⟨B, hB.indep.isBasis_of_subset_of_subset_closure (hB.subset.trans hH) ?_,
    hi.subset hB.subset⟩
  rwa [hB.closure_eq_closure]

lemma hindered_of_span {j : α} (hH : H ⊆ W) (hs : W ⊆ M.closure H)
    (hj : j ∈ W \ H) (hi : (onto N W).Indep (insert j H)) : Hindered M N := by
  obtain ⟨B, hB⟩ := M.exists_isBasis H (hH.trans (hs.trans (M.closure_subset_ground H)))
  refine ⟨W, B, j, hB.indep.isBasis_of_subset_of_subset_closure (hB.subset.trans hH) ?_,
    ⟨hj.1, fun h ↦ hj.2 (hB.subset h)⟩, hi.subset (insert_subset_insert hB.subset)⟩
  rwa [hB.closure_eq_closure]

lemma matchable_of_span (hi : M.Indep I) (hs : N.E ⊆ N.closure I)
    (hE : M.E = N.E) : Matchable M N := by
  obtain ⟨B, hB, hb⟩ := ((spanning_iff_ground_subset_closure
    (hi.subset_ground.trans_eq hE)).2 hs).exists_isBase_subset
  exact ⟨B, hi.subset hb, hB⟩

lemma Waveless.unhindered (h : Waveless M N) : Unhindered M N := by
  rintro ⟨W, H, j, hb, hj, hi⟩
  exact (h (W := W) ⟨H, hb, hi.subset (subset_insert j H)⟩ ▸ hj.1 : j ∈ (∅ : Set α))

lemma Unhindered.base (h : Unhindered M N) (hE : M.E = N.E)
    (hb : M.IsBasis H W) (hi : (onto N W).Indep H) : (onto N W).IsBase H := by
  apply hi.isBase_of_spanning
  rw [spanning_iff_ground_subset_closure hi.subset_ground]
  intro j hj
  by_contra hnot
  have hjH : j ∉ H := fun hj' ↦ hnot ((onto N W).subset_closure H hi.subset_ground hj')
  exact h ⟨W, H, j, hb, ⟨by rwa [onto_ground (hb.subset_ground.trans_eq hE)] at hj, hjH⟩,
    (hi.insert_indep_iff_of_notMem hjH).2 ⟨hj, hnot⟩⟩

/-- Circuit test allowing arbitrary elements outside the region. -/
lemma onto_indep_iff (hW : W ⊆ N.E) (hH : H ⊆ W) :
    (onto N W).Indep H ↔
    ∀ C, N.IsCircuit C → (C ∩ W).Nonempty → ¬ C ∩ W ⊆ H := by
  constructor
  · rintro hi C hC ⟨e, he, heW⟩ hsub
    have hd := hC.contract_dep_of_not_subset (C := N.E \ W) (fun h ↦ (h he).2 heW)
    exact hd.not_indep (hi.subset fun x hx ↦ hsub ⟨hx.1, by
      by_contra hn
      exact hx.2 ⟨hC.subset_ground hx.1, hn⟩⟩)
  · intro h
    by_contra hi
    obtain ⟨C, hCH, hC⟩ := ((not_indep_iff (hH.trans_eq (onto_ground hW).symm)).1 hi
      : (onto N W).Dep H).exists_isCircuit_subset
    obtain ⟨D, hD, hCD, hd⟩ := hC.exists_subset_isCircuit_of_contract
    obtain ⟨x, hx⟩ := hC.nonempty
    apply h D hD ⟨x, hCD hx, hH (hCH hx)⟩
    intro y hy
    exact hCH ((hd hy.1).resolve_right fun h' ↦ h'.2 hy.2)

/-- Use each local selection only outside regions of higher priority. -/
lemma priority_indep {ι : Type*} (R B : ι → Set α)
    (hr : ∀ i, R i ⊆ N.E) (hb : ∀ i, (onto N (R i)).Indep (B i)) :
    (onto N (⋃ i, R i)).Indep
      {x | ∃ i, x ∈ B i ∧ ∀ k, WellOrderingRel k i → x ∉ R k} := by
  have hbr : ∀ i, B i ⊆ R i := fun i ↦ (hb i).subset_ground.trans_eq (onto_ground (hr i))
  apply (onto_indep_iff (iUnion_subset hr) (by
    rintro x ⟨i, hx, -⟩
    exact mem_iUnion.mpr ⟨i, hbr i hx⟩)).2
  rintro C hC ⟨x, hx, hxR⟩ hs
  obtain ⟨i, hi, hm⟩ := WellOrderingRel.isWellOrder.wf.has_min
    {i | (C ∩ R i).Nonempty} (by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hxR
      exact ⟨j, x, hx, hj⟩)
  apply (onto_indep_iff (hr i) (hbr i)).1 (hb i) C hC hi
  rintro y ⟨hy, hyR⟩
  obtain ⟨j, hj, hd⟩ := hs ⟨hy, mem_iUnion.mpr ⟨i, hyR⟩⟩
  rcases trichotomous_of WellOrderingRel j i with h | rfl | h
  · exact (hm j ⟨y, hy, hbr j hj⟩ h).elim
  · exact hj
  · exact (hd i h hyR).elim

lemma wave_iUnion {ι : Type*} (hE : M.E = N.E) (R : ι → Set α)
    (hw : ∀ i, Wave M N (R i)) : Wave M N (⋃ i, R i) := by
  choose B hb hi using hw
  have hr : ∀ i, R i ⊆ N.E := fun i ↦ (hb i).subset_ground.trans_eq hE
  let K := {x | ∃ i, x ∈ B i ∧ ∀ k, WellOrderingRel k i → x ∉ R k}
  have hK : K ⊆ ⋃ i, R i := by
    rintro x ⟨i,hx,-⟩
    exact mem_iUnion.mpr ⟨i, (hb i).subset hx⟩
  refine wave_of_span hK (iUnion_subset fun i ↦ ?_) (priority_indep R B hr hi)
  induction i using WellOrderingRel.isWellOrder.wf.induction with
  | h i ih =>
    apply (hb i).subset_closure.trans
    apply closure_subset_closure_of_subset_closure
    intro x hx
    by_cases h : ∃ k, WellOrderingRel k i ∧ x ∈ R k
    · obtain ⟨k, hk, hxk⟩ := h
      exact ih k hk hxk
    exact M.subset_closure K (hK.trans (iUnion_subset fun j ↦ (hb j).subset_ground))
      ⟨i, hx, fun k hk hxk ↦ h ⟨k, hk, hxk⟩⟩

def largest (M N : Matroid α) := ⋃ W : {W // Wave M N W}, W.val

lemma largest_wave (hE : M.E = N.E) : Wave M N (largest M N) :=
  wave_iUnion hE _ fun i ↦ i.property

lemma Wave.subset_largest (h : Wave M N W) : W ⊆ largest M N :=
  subset_iUnion (fun i : {W // Wave M N W} ↦ i.val) ⟨W,h⟩
end NW
