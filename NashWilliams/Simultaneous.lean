module

public import NashWilliams.Family

@[expose] public section

open Cardinal Set Filter Matroid
namespace NW
universe u
variable {α ι : Type u} {C : Matroid α → Matroid α → Prop} {μ : Cardinal.{u}}

/-- Requirements to include any given small set can be put in the
output at the empty input. -/
def Restrictions (C : Matroid α → Matroid α → Prop) (μ : Cardinal.{u}) :=
  ∀ D : Set (Pair α), #D ≤ μ → (∀ P ∈ D, P.inClass C) →
    ∀ f : Set α → Set α, Rule μ f → ∃ X : Set α, #X ≤ μ ∧ Closed f X ∧
      ∀ P ∈ D, P.matches X

def Simul (C : Matroid α → Matroid α → Prop) (μ : Cardinal.{u}) :=
  ∀ D : Set (Pair α), #D ≤ μ → (∀ P ∈ D, P.inClass C) →
    ∀ f : Set α → Set α, Rule μ f → ∃ X : Set α, #X ≤ μ ∧ Closed f X ∧
      ∀ P ∈ D, P.matches X ∧ (P.post X).inClass C

def Smaller (C : Matroid α → Matroid α → Prop) (μ : Cardinal.{u}) :=
  ∀ ν, ν < μ → ℵ₀ ≤ ν → Simul C ν

lemma rule_many {D : Set ι} (hm : ℵ₀ ≤ μ) (hd : #D ≤ μ)
    {g : ∀ i ∈ D, Set α → Set α} (hg : ∀ i h, Rule μ (g i h)) :
    Rule μ (fun S ↦ ⋃ i, ⋃ h, g i h S) :=
  fun _ hs ↦ bound_biUnion hm hd fun i hi ↦ hg i hi _ hs

lemma Rule.union {f g : Set α → Set α} (hf : Rule μ f) (hg : Rule μ g) (hm : ℵ₀ ≤ μ) :
    Rule μ (fun A ↦ f A ∪ g A) :=
  fun _ ha ↦ bound_union hm (hf _ ha) (hg _ ha)

lemma Preserved.upgrade (hp : Preserved C) (hm : ℵ₀ ≤ μ) (h : Restrictions C μ) :
    Simul C μ := by
  intro D hd hc f hf
  choose g hg ht using fun (P : Pair α) hP ↦ hp.rule P.M P.N P.eq (hc P hP) μ hm
  obtain ⟨X,hx,hz,hmatch⟩ := h D hd hc _ (hf.union (rule_many hm hd hg) hm)
  refine ⟨X,hx,(closed_pair hz).1,fun P hP ↦ ⟨hmatch P hP,ht P hP X hx ?_⟩⟩
  intro A ha hs y hy
  exact (closed_pair hz).2 A ha hs (mem_iUnion₂.mpr ⟨P,hP,hy⟩)

lemma restrictions_countable (hl : Local C) : Restrictions C ℵ₀ := by
  intro D hd hc f hf
  choose g hg ht using fun (P : Pair α) hP ↦ traces_iff.mp (hl P.M P.N P.eq (hc P hP))
  have hr := rule_many le_rfl hd fun P hP ↦ (hg P hP).rule le_rfl
  obtain ⟨X,hx,-,hz⟩ := (hf.union hr le_rfl).close le_rfl
    (le_aleph0_iff_set_countable.mpr countable_empty)
  refine ⟨X,hx,(closed_pair hz).1,fun P hP ↦ ht P hP X
    (le_aleph0_iff_set_countable.mp hx) ?_⟩
  intro A ha hs y hy
  exact (closed_pair hz).2 A ha hs (mem_iUnion₂.mpr ⟨P,hP,hy⟩)

lemma Simul.apply_with (h : Simul C μ) (hm : ℵ₀ ≤ μ)
    {D : Set (Pair α)} (hd : #D ≤ μ) (hc : ∀ P ∈ D, P.inClass C)
    {R : Set α} (hr : #R ≤ μ) {f : Set α → Set α} (hf : Rule μ f) :
    ∃ X : Set α, #X ≤ μ ∧ R ⊆ X ∧ Closed f X ∧
      ∀ P ∈ D, P.matches X ∧ (P.post X).inClass C := by
  obtain ⟨X,hx,hz,hp⟩ := h D hd hc _ (hf.union (g := fun _ ↦ R) (fun _ _ ↦ hr) hm)
  exact ⟨X,hx,(closed_pair hz).2 _ finite_empty (empty_subset _),(closed_pair hz).1,hp⟩

lemma global_of_simul (h : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → Simul C μ) : Global C := by
  intro M N _ _ he hc
  let P : Pair α := ⟨M,N,he,inferInstance,inferInstance⟩
  have hm := le_max_left ℵ₀ #M.E
  obtain ⟨X,-,hs,-,hp⟩ := (h _ hm).apply_with hm
    (bound_count hm (countable_singleton P)) (by rintro _ rfl; exact hc)
    (le_max_right ℵ₀ #M.E) (f := fun _ ↦ ∅) (fun _ _ ↦ bound_count hm countable_empty)
  have hmatch : Matchable (tr M X) (tr N X) := (hp P rfl).1
  rw [tr,tr,inter_eq_left.mpr hs,inter_eq_left.mpr (he ▸ hs),
    restrict_ground_eq_self,restrict_ground_eq_self] at hmatch
  exact hmatch
end NW
