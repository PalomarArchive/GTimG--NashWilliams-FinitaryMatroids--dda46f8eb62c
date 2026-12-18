module

public import NashWilliams.Countable
public import Mathlib.Order.Filter.Basic

@[expose] public section

open Set Filter
namespace NW
variable {α : Type*} {A Z : Set α}

def Closed (f : Set α → Set α) (Z : Set α) := ∀ A : Set α, A.Finite → A ⊆ Z → f A ⊆ Z

def CRule (f : Set α → Set α) := ∀ A : Set α, A.Finite → (f A).Countable

lemma finite_in_union {s : ℕ → Set α} (hs : Monotone s)
    (ha : A.Finite) (h : A ⊆ ⋃ n, s n) : ∃ n, A ⊆ s n := by
  obtain ⟨n,hn⟩ := finite_tail ha (P := fun x k ↦ x ∈ s k) fun x hx ↦ by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h hx)
    exact ⟨i,fun j hj ↦ hs hj hi⟩
  exact ⟨n,fun x hx ↦ hn n le_rfl x hx⟩

lemma CRule.close {f : Set α → Set α} (hf : CRule f) (ha : A.Countable) :
    ∃ Z, Z.Countable ∧ A ⊆ Z ∧ Closed f Z := by
  have hstep : ∀ (_ : ℕ) (X : Set α), X.Countable → ∃ Y : Set α, Y.Countable ∧
      X ⊆ Y ∧ ∀ B : Set α, B.Finite → B ⊆ X → f B ⊆ Y := by
    intro _ X hX
    let S := {B : Set α | B.Finite ∧ B ⊆ X}
    exact ⟨X ∪ ⋃ B ∈ S, f B, hX.union ((countable_ofPred_finite_subset hX).biUnion
      fun b hb ↦ hf b hb.1),subset_union_left, fun b hb hbx ↦
      (subset_iUnion₂ (s := fun b (_ : b ∈ S) ↦ f b) b ⟨hb,hbx⟩).trans subset_union_right⟩
  obtain ⟨s,hs,hc,ht⟩ := sequence_of_steps ha hstep
  have hm : Monotone s := monotone_nat_of_le_succ fun i ↦ (ht i).1
  refine ⟨_, countable_iUnion hc, hs ▸ subset_iUnion s 0, ?_⟩
  intro B hB h
  obtain ⟨i,hi⟩ := finite_in_union hm hB h
  exact ((ht i).2 B hB hi).trans (subset_iUnion s _)

/-- We work with countable subsets of the ambient type. Every matroid
is restricted to the intersection with its own ground. -/
def traces (α : Type*) : Filter (Set α) where
  sets := {S | ∃ f, CRule f ∧ ∀ Z, Z.Countable → Closed f Z → Z ∈ S}
  univ_sets := ⟨fun _ ↦ ∅,fun _ _ ↦ countable_empty,fun _ _ _ ↦ trivial⟩
  sets_of_superset := by
    rintro S T ⟨f,hf,h⟩ hs
    exact ⟨f,hf,fun Z hc hz ↦ hs (h Z hc hz)⟩
  inter_sets := by
    rintro S T ⟨f,hf,h⟩ ⟨g,hg,k⟩
    exact ⟨fun A ↦ f A ∪ g A,fun A ha ↦ (hf A ha).union (hg A ha),fun Z hc hz ↦
      ⟨h Z hc fun A ha hs ↦ subset_union_left.trans (hz A ha hs),
       k Z hc fun A ha hs ↦ subset_union_right.trans (hz A ha hs)⟩⟩

lemma traces_iff {p : Set α → Prop} : (∀ᶠ Z in traces α, p Z) ↔
    ∃ f, CRule f ∧ ∀ Z, Z.Countable → Closed f Z → p Z := Iff.rfl

instance traces_neBot : (traces α).NeBot := by
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨f,hf,h⟩
  obtain ⟨Z,hZ,-,hc⟩ := hf.close countable_empty
  exact h Z hZ hc

lemma trace_countable : ∀ᶠ Z in traces α, Z.Countable :=
  traces_iff.2 ⟨fun _ ↦ ∅,fun _ _ ↦ countable_empty,fun _ hc _ ↦ hc⟩

lemma trace_subset (ha : A.Countable) : ∀ᶠ Z in traces α, A ⊆ Z :=
  traces_iff.2 ⟨fun _ ↦ A,fun _ _ ↦ ha,fun _ _ hz ↦ hz ∅ finite_empty (empty_subset _)⟩

lemma trace_mem (x : α) : ∀ᶠ Z in traces α, x ∈ Z :=
  (trace_subset (countable_singleton x)).mono fun _ h ↦ h rfl

/-- Diagonal intersection. The rule at a finite parameter a has to
operate also on inputs b that do not contain a. -/
lemma trace_fin {p : Set α → Set α → Prop}
    (h : ∀ a : Set α, a.Finite → ∀ᶠ Z in traces α, p a Z) :
    ∀ᶠ Z in traces α, ∀ a : Set α, a.Finite → a ⊆ Z → p a Z := by
  choose f hf hp using fun a ha ↦ traces_iff.mp (h a ha)
  let g (s : Set α) := ⋃ a ∈ 𝒫 s, ⋃ ha : a.Finite, ⋃ b ∈ 𝒫 s, f a ha b
  apply traces_iff.2
  refine ⟨g,fun s hs ↦ hs.powerset.countable.biUnion fun a _ ↦ countable_iUnion fun ha ↦
    hs.powerset.countable.biUnion fun b hb ↦ hf a ha b (hs.subset hb), ?_⟩
  intro Z hc hz a ha has
  apply hp a ha Z hc
  intro b hb hbs x hx
  apply hz _ (ha.union hb) (union_subset has hbs)
  exact mem_iUnion₂.mpr ⟨a,subset_union_left,mem_iUnion.mpr ⟨ha,
    mem_iUnion₂.mpr ⟨b,subset_union_right,hx⟩⟩⟩

lemma trace_all {p : α → Set α → Prop} (h : ∀ x, ∀ᶠ Z in traces α, p x Z) :
    ∀ᶠ Z in traces α, ∀ x ∈ Z, p x Z := by
  have he : ∀ a : Set α, a.Finite → ∀ᶠ Z in traces α, ∀ x, a = {x} → p x Z := by
    intro a _
    by_cases hh : ∃ x, a = {x}
    · obtain ⟨x,rfl⟩ := hh
      exact (h x).mono fun Z hx y hy ↦ (singleton_eq_singleton_iff.mp hy) ▸ hx
    exact Eventually.of_forall fun _ y hy ↦ (hh ⟨y,hy⟩).elim
  exact (trace_fin he).mono fun Z hz x hx ↦ hz _ (finite_singleton x)
    (singleton_subset_iff.mpr hx) x rfl

end NW
