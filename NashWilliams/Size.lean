module

public import NashWilliams.Rules
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

open Set Cardinal Order
namespace NW
universe u
variable {α β : Type u} {μ κ : Cardinal.{u}} {S T : Set α}

lemma bound_count (h : ℵ₀ ≤ μ) (hs : S.Countable) : #S ≤ μ :=
  (le_aleph0_iff_set_countable.2 hs).trans h

lemma bound_union (h : ℵ₀ ≤ μ) (hs : #S ≤ μ) (ht : #T ≤ μ) : #(S ∪ T : Set α) ≤ μ :=
  (mk_union_le _ _).trans ((add_le_add hs ht).trans_eq (add_eq_self h))

lemma bound_biUnion (h : ℵ₀ ≤ μ) (hs : #S ≤ μ) {f : ∀ a ∈ S, Set β}
    (hf : ∀ a ha, #(f a ha) ≤ μ) : #(⋃ a, ⋃ ha, f a ha) ≤ μ := by
  exact lt_succ_iff.mp ((card_biUnion_lt_iff_forall_of_isRegular (isRegular_succ h)
    (lt_succ_iff.mpr hs)).mpr fun a ha ↦ lt_succ_iff.mpr (hf a ha))

lemma bound_iUnion (h : ℵ₀ ≤ μ) (hs : #α ≤ μ) {f : α → Set β}
    (hf : ∀ a, #(f a) ≤ μ) : #(⋃ a, f a) ≤ μ :=
  lt_succ_iff.mp ((card_iUnion_lt_iff_forall_of_isRegular (isRegular_succ h)
    (lt_succ_iff.mpr hs)).mpr fun a ↦ lt_succ_iff.mpr (hf a))

lemma bound_nat (h : ℵ₀ ≤ μ) {f : ℕ → Set α} (hf : ∀ a, #(f a) ≤ μ) :
    #(⋃ a, f a) ≤ μ := by
  rw [← sUnion_range, sUnion_eq_biUnion]
  apply bound_biUnion h (bound_count h (countable_range _))
  rintro _ ⟨a,rfl⟩
  exact hf a

def parts (S : Set α) := {s : Set α | s.Finite ∧ s ⊆ S}

lemma bound_parts (h : ℵ₀ ≤ μ) (hs : #S ≤ μ) : #(parts S) ≤ μ := by
  rcases S.finite_or_infinite with hf | hi
  · exact bound_count h (countable_ofPred_finite_subset hf.countable)
  have := hi.to_subtype
  let f (s : Finset S) := Subtype.val '' (s : Set S)
  have hsub : parts S ⊆ range f := by
    rintro s ⟨hfin,hsub⟩
    have hp : (Subtype.val ⁻¹' s : Set S).Finite := hfin.preimage Subtype.val_injective.injOn
    refine ⟨hp.toFinset,?_⟩
    unfold f
    rw [Finite.coe_toFinset]
    exact image_preimage_eq_of_subset (by rwa [Subtype.range_coe])
  exact (mk_le_mk_of_subset hsub).trans (mk_range_le.trans
    ((mk_finset_of_infinite S).le.trans hs))

lemma small_union (h : ℵ₀ < κ) (hs : #S < κ) (ht : #T < κ) :
    #(S ∪ T : Set α) < κ :=
  (bound_union (le_max_left ℵ₀ (max #S #T))
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))).trans_lt (max_lt h (max_lt hs ht))

lemma small_nat (h : ℵ₀ < κ) (hr : κ.IsRegular) {f : ℕ → Set α}
    (hf : ∀ n, #(f n) < κ) : #(⋃ n, f n) < κ := by
  rw [← sUnion_range,sUnion_eq_biUnion]
  apply (card_biUnion_lt_iff_forall_of_isRegular hr
    ((le_aleph0_iff_set_countable.2 (countable_range f)).trans_lt h)).mpr
  rintro _ ⟨i,rfl⟩
  exact hf i

def Rule (μ : Cardinal.{u}) (f : Set α → Set α) := ∀ S : Set α, S.Finite → #(f S) ≤ μ

lemma CRule.rule {f : Set α → Set α} (hf : CRule f) (h : ℵ₀ ≤ μ) : Rule μ f :=
  fun a ha ↦ bound_count h (hf a ha)

lemma Rule.close (h : ℵ₀ ≤ μ) {f : Set α → Set α} (hf : Rule μ f) (hs : #S ≤ μ) :
    ∃ Z : Set α, #Z ≤ μ ∧ S ⊆ Z ∧ Closed f Z := by
  have hstep : ∀ (_ : ℕ) (X : Set α), #X ≤ μ → ∃ Y : Set α, #Y ≤ μ ∧
      X ⊆ Y ∧ ∀ B : Set α, B.Finite → B ⊆ X → f B ⊆ Y := by
    intro _ X hX
    refine ⟨X ∪ ⋃ a ∈ parts X, f a,bound_union h hX
      (bound_biUnion h (bound_parts h hX) fun a ha ↦ hf a ha.1),subset_union_left,?_⟩
    exact fun a ha hax ↦ (subset_iUnion₂ (s := fun a (_ : a ∈ parts X) ↦ f a)
      a ⟨ha,hax⟩).trans subset_union_right
  obtain ⟨s,h0,hb,ht⟩ := sequence_of_steps (P := fun X : Set α ↦ #X ≤ μ) hs hstep
  have hm : Monotone s := monotone_nat_of_le_succ fun i ↦ (ht i).1
  refine ⟨_,bound_nat h hb,h0 ▸ subset_iUnion s 0,?_⟩
  intro B hB h'
  obtain ⟨i,hi⟩ := finite_in_union hm hB h'
  exact ((ht i).2 B hB hi).trans (subset_iUnion s _)

end NW
