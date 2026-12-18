module

public import NashWilliams.Size
public import NashWilliams.Prescribe

@[expose] public section

open Matroid Cardinal Order Set Filter
namespace NW
universe u
variable {α : Type u} {μ : Cardinal.{u}}

def ruleFilter (α : Type u) (μ : Cardinal.{u}) (hm : ℵ₀ ≤ μ) : Filter (Set α) where
  sets := {S | ∃ g, Rule μ g ∧ ∀ X : Set α, #X ≤ μ → Closed g X → X ∈ S}
  univ_sets := ⟨fun _ ↦ ∅,fun _ _ ↦ bound_count hm countable_empty,fun _ _ _ ↦ trivial⟩
  sets_of_superset := by
    rintro S T ⟨g,hg,h⟩ hs
    exact ⟨g,hg,fun X hx hz ↦ hs (h X hx hz)⟩
  inter_sets := by
    rintro S T ⟨g,hg,h⟩ ⟨k,hk,h'⟩
    exact ⟨fun a ↦ g a ∪ k a,fun a ha ↦ bound_union hm (hg _ ha) (hk _ ha),
      fun X hx hz ↦ ⟨h X hx (closed_pair hz).1,h' X hx (closed_pair hz).2⟩⟩

variable {hm : ℵ₀ ≤ μ}

lemma ruleFilter_iff {p : Set α → Prop} : (∀ᶠ (X : Set α) in ruleFilter α μ hm, p X) ↔
    ∃ g, Rule μ g ∧ ∀ X : Set α, #X ≤ μ → Closed g X → p X := Iff.rfl

instance ruleFilter_neBot : (ruleFilter α μ hm).NeBot := by
  rw [neBot_iff,Ne,← empty_mem_iff_bot]
  rintro ⟨g,hg,h⟩
  obtain ⟨X,hx,-,hz⟩ := hg.close hm (bound_count hm countable_empty)
  exact h X hx hz

lemma ruleFilter_small : ∀ᶠ (X : Set α) in ruleFilter α μ hm, #X ≤ μ :=
  ruleFilter_iff.mpr ⟨fun _ ↦ ∅,fun _ _ ↦ bound_count hm countable_empty,fun _ hx _ ↦ hx⟩

lemma ruleFilter_subset {S : Set α} (hs : #S ≤ μ) : ∀ᶠ (X : Set α) in ruleFilter α μ hm, S ⊆ X :=
  ruleFilter_iff.mpr ⟨fun _ ↦ S,fun _ _ ↦ hs,fun _ _ hz ↦ hz ∅ finite_empty (empty_subset _)⟩

lemma ruleFilter_covers (hm : ℵ₀ ≤ μ) : Covers (ruleFilter α μ hm) id univ :=
  fun _ _ hf ↦ ruleFilter_subset (bound_count hm hf.countable)

lemma ruleFilter_presses (hm : ℵ₀ ≤ μ) : Presses (ruleFilter α μ hm) id := by
  intro p h
  by_contra hn
  have he : ∀ F : Set α, F.Finite → ∃ g, Rule μ g ∧ ∀ X : Set α, #X ≤ μ → Closed g X → ¬p X F :=
    fun F hf ↦ ruleFilter_iff.mp (not_frequently.mp fun ht ↦ hn ⟨F,hf,ht⟩)
  choose g hg ht using he
  let G (A : Set α) := ⋃ F, ⋃ hF : F ∈ parts A, ⋃ B ∈ parts A, g F hF.1 B
  have hG : Rule μ G := by
    intro A ha
    have hb := bound_parts hm (bound_count hm ha.countable)
    exact bound_biUnion hm hb fun F hF ↦ bound_biUnion hm hb fun B hB ↦ hg F hF.1 B hB.1
  have hz : ∀ᶠ (X : Set α) in ruleFilter α μ hm, #X ≤ μ ∧ Closed G X :=
    ruleFilter_iff.mpr ⟨G,hG,fun _ hx hc ↦ ⟨hx,hc⟩⟩
  obtain ⟨X,⟨F,hF,hFX,hp⟩,hx,hc⟩ := (h.and_eventually hz).exists
  refine ht F hF X hx ?_ hp
  intro B hB hBX y hy
  apply hc _ (hF.union hB) (union_subset hFX hBX)
  exact mem_iUnion₂.mpr ⟨F,⟨hF,subset_union_left⟩,
    mem_iUnion₂.mpr ⟨B,⟨hB,subset_union_right⟩,hy⟩⟩

theorem V.rule {M N : Matroid α} [M.Finitary] [N.Finitary]
    (h : V M N) (he : M.E = N.E) (hm : ℵ₀ ≤ μ) :
    ∃ g, Rule μ g ∧ ∀ X : Set α, #X ≤ μ → Closed g X → V (M ／ X) (N ／ X) :=
  ruleFilter_iff.mp (h.contract_covering he
    (fun _ _ hf ↦ ruleFilter_subset (bound_count hm hf.countable)) (ruleFilter_presses hm))

end NW
