module

public import NashWilliams.Feasible

@[expose] public section

open Set Matroid
namespace NW
variable {α : Type*} {M N : Matroid α} {I J K : Set α} {x i z : α}

structure Ready (M N : Matroid α) (I : Set α) : Prop where
  left : M.Indep I
  right : N.Indep I
  nice : Nice (M ／ I) (N ／ I)

structure Advance (M N : Matroid α) (I J : Set α) : Prop where
  mono : N.closure I ⊆ N.closure J
  keep : stuck M N I ⊆ J
  persist : ∀ i ∈ stuck M N I, ∀ z ∈ N.closure I,
    z ∉ N.closure (I \ {i}) → z ∉ N.closure (J \ {i})

lemma Advance.refl : Advance M N I I :=
  ⟨Subset.rfl,stuck_subset,fun _ _ _ _ h ↦ h⟩

lemma Advance.extend (h : Advance M N I J) (hjk : J ⊆ K) (hk : N.Indep K) :
    Advance M N I K := by
  refine ⟨h.mono.trans (N.closure_subset_closure hjk), h.keep.trans hjk, ?_⟩
  intro i hi z hz hzi hz'
  apply h.persist i hi z hz hzi
  have hs : J ∪ (K \ {i}) ⊆ K := union_subset hjk sdiff_subset
  have ht : z ∈ N.closure (J ∩ (K \ {i})) := by
    rw [(hk.subset hs).closure_inter_eq_inter_closure]
    exact ⟨h.mono hz,hz'⟩
  exact N.closure_subset_closure (X := J ∩ (K \ {i})) (Y := J \ {i}) (fun _ hy ↦ ⟨hy.1,hy.2.2⟩) ht

lemma Ready.empty (h : Nice M N) : Ready M N ∅ :=
  ⟨M.empty_indep,N.empty_indep,by simpa⟩

lemma Ready.union (h : Ready M N I) (hj : Ready (M ／ I) (N ／ I) J) :
    Ready M N (I ∪ J) := by
  refine ⟨lift_indep h.left.isBasis_self hj.left, lift_indep h.right.isBasis_self hj.right, ?_⟩
  rw [← contract_contract, ← contract_contract]
  exact hj.nice

/-- Augment at the specified source, then saturate a largest wave in
the paired contraction. -/
lemma Ready.advance (h : Ready M N I) (hE : M.E = N.E) (hxe : x ∈ N.E)
    (hx : x ∉ N.closure I) (hc : Can M N I x) :
    ∃ K, Ready M N K ∧ Advance M N I K ∧ x ∈ N.closure K := by
  obtain ⟨J,t,hm,hn,htn,ht,hmc,hnc,hkeep,hoff⟩ := augment hE h.left h.right hx hc
  have hsub : N.closure I ⊆ N.closure J := by
    rw [hnc]
    exact N.closure_subset_closure (subset_insert _ _)
  have hu := h.nice.contract_one (by simp [hE]) t
  rw [contract_contract,contract_contract,union_singleton] at hu
  have hu' := hu.transfer hE hmc
    (insert_subset htn ((N.subset_closure I h.right.subset_ground).trans hsub))
  obtain ⟨B,hb,hb',hNice⟩ := hu'.normalize (by simp [hE])
  have hr : Ready M N (J ∪ B) :=
    ⟨lift_indep hm.isBasis_self hb,lift_indep hn.isBasis_self hb',by
      rwa [contract_contract,contract_contract] at hNice⟩
  have ha : Advance M N I J := by
    refine ⟨hsub,hkeep,?_⟩
    intro i hi z hz hz' hzc
    have hxI : x ∉ I := fun he ↦ hx (N.subset_closure I h.right.subset_ground he)
    have hnx := (h.right.insert_indep_iff_of_notMem hxI).2 ⟨hxe,hx⟩
    have hs : I ∪ insert x (I \ {i}) ⊆ insert x I :=
      union_subset (subset_insert _ _) (insert_subset_insert sdiff_subset)
    have hzi : z ∈ N.closure (I ∩ insert x (I \ {i})) := by
      rw [(hnx.subset hs).closure_inter_eq_inter_closure]
      exact ⟨hz,closure_subset_closure_of_subset_closure (hoff i hi) hzc⟩
    apply hz'
    refine N.closure_subset_closure ?_ hzi
    rintro y ⟨hy,hy'⟩
    exact (mem_insert_iff.mp hy').resolve_left fun he ↦ hxI (he ▸ hy)
  refine ⟨_,hr,ha.extend subset_union_left hr.right,?_⟩
  apply N.closure_subset_closure (show J ⊆ J ∪ B from subset_union_left)
  rw [hnc]
  exact N.subset_closure _ (insert_subset hxe h.right.subset_ground) (mem_insert _ _)

lemma sequence_of_steps {β : Type*} {P : β → Prop} {R : ℕ → β → β → Prop}
    {b : β} (hb : P b) (h : ∀ n y, P y → ∃ z, P z ∧ R n y z) :
    ∃ f : ℕ → β, f 0 = b ∧ (∀ n, P (f n)) ∧ ∀ n, R n (f n) (f (n+1)) := by
  choose g hg using (show ∀ n (y : {y // P y}), ∃ z : {z // P z}, R n y z from by
    intro n y
    obtain ⟨z,hz,hr⟩ := h n y y.property
    exact ⟨⟨z,hz⟩,hr⟩)
  let f : ℕ → {y // P y} := Nat.rec ⟨b,hb⟩ g
  exact ⟨fun n ↦ (f n).val,rfl,fun n ↦ (f n).property,fun n ↦ hg n (f n)⟩

lemma finite_tail {S : Set α} (hs : S.Finite) {P : α → ℕ → Prop}
    (h : ∀ x ∈ S, ∃ n, ∀ m ≥ n, P x m) :
    ∃ n, ∀ m ≥ n, ∀ x ∈ S, P x m := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x S hx hS ih =>
    obtain ⟨n,hn⟩ := ih fun y hy ↦ h y (mem_insert_of_mem _ hy)
    obtain ⟨k,hk⟩ := h x (mem_insert _ _)
    refine ⟨max n k, fun m hm y hy ↦ ?_⟩
    rcases mem_insert_iff.mp hy with rfl | hy
    · exact hk m (le_of_max_le_right hm)
    exact hn m (le_of_max_le_left hm) y hy

end NW
