module

public import NashWilliams.Sample

@[expose] public section

open Matroid Set Cardinal
namespace NW
universe u
variable {α ι : Type u} {M N : Matroid α} {X : ι → Set α} {a : ι → Packet α}
  {I : Set ι} {A U : Set α}

def areas (a : ι → Packet α) (I : Set ι) := ⋃ i ∈ I, (a i).R
def debts (a : ι → Packet α) (I : Set ι) := ⋃ i ∈ I, (a i).D

lemma areas_in {i : ι} (hi : i ∈ I) : (a i).R ⊆ areas a I :=
  subset_iUnion₂ (s := fun j _ ↦ (a j).R) i hi

lemma debts_in {i : ι} (hi : i ∈ I) : (a i).D ⊆ debts a I :=
  subset_iUnion₂ (s := fun j _ ↦ (a j).D) i hi

lemma areas_mono (a : ι → Packet α) {I' : Set ι} (hi : I ⊆ I') :
    areas a I ⊆ areas a I' := iUnion₂_subset fun _ h ↦ areas_in (hi h)

lemma debts_mono (a : ι → Packet α) {I' : Set ι} (hi : I ⊆ I') :
    debts a I ⊆ debts a I' := iUnion₂_subset fun _ h ↦ debts_in (hi h)

lemma areas_ground (hs : ∀ i ∈ I, Sound M N (X i) (a i)) : areas a I ⊆ N.E :=
  iUnion₂_subset fun i hi ↦ (hs i hi).ground

lemma areas_insert (i : ι) (a : ι → Packet α) (I : Set ι) :
    areas a (insert i I) = (a i).R ∪ areas a I := by
  simp only [areas,biUnion_insert]

/-- One well-order of the old regions suffices for this step. No
compatibility between the orders chosen at different steps is used. -/
lemma overlay (hs : ∀ i ∈ I, Sound M N (X i) (a i))
    (ha : ∀ i ∈ I, Closed (a i).rule A) :
    ∃ L, L ⊆ areas a I \ A ∧ (onto N (areas a I \ A)).Indep L ∧
      ∀ A' T, (∀ i ∈ I, Closed (a i).rule A') → M.closure T ⊆ T →
        areas a I ∩ A ⊆ T → debts a I ⊆ T → L ∩ A' ⊆ T → areas a I ∩ A' ⊆ T := by
  let r (i : I) := (a i).R \ A
  let b (i : I) := (a i).B \ A
  have heq : (⋃ i, r i) = areas a I \ A := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨areas_in i.property hi.1,hi.2⟩
    rintro ⟨h,hx⟩
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp h
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hy,hx⟩
  have hi := priority_indep (N := N) r b
    (fun i ↦ sdiff_subset.trans (hs i i.property).ground)
    (fun i ↦ (hs i i.property).tail A (ha i i.property))
  rw [heq] at hi
  refine ⟨_,hi.subset_ground.trans_eq (onto_ground (sdiff_subset.trans (areas_ground hs))),hi,?_⟩
  intro A' T ha' ht hold hd hl
  suffices ∀ i : I, (a i).R ∩ A' ⊆ T by
    rintro x ⟨hx,hx'⟩
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hx
    exact this ⟨i,hi⟩ ⟨h,hx'⟩
  intro i
  induction i using WellOrderingRel.isWellOrder.wf.induction with
  | h i ih =>
    have h := hs i i.property
    apply (h.span A' (ha' i i.property)).trans
    refine (M.closure_subset_closure (union_subset ?_ ((debts_in i.property).trans hd))).trans ht
    rintro x ⟨hx,hx'⟩
    by_cases hxA : x ∈ A
    · exact hold ⟨areas_in i.property (h.basis hx),hxA⟩
    by_cases h' : ∃ k, WellOrderingRel k i ∧ x ∈ r k
    · obtain ⟨k,hk,hk'⟩ := h'
      exact ih k hk ⟨hk'.1,hx'⟩
    exact hl ⟨⟨i,⟨hx,hxA⟩,fun k hk hxk ↦ h' ⟨k,hk,hxk⟩⟩,hx'⟩

/-- Close a small subset of U under all the chosen rules. -/
lemma close_many {κ : Cardinal.{u}} (h : ℵ₀ < κ) (hi : #I < κ) (hA : #A < κ)
    (hs : A ⊆ U) (hg : ∀ i ∈ I, CRule (a i).rule)
    (hu : ∀ i ∈ I, Closed (a i).rule U) :
    ∃ A' : Set α, A ⊆ A' ∧ #A' < κ ∧ A' ⊆ U ∧ ∀ i ∈ I, Closed (a i).rule A' := by
  let μ := max ℵ₀ (max #A #I)
  have hμ : ℵ₀ ≤ μ := le_max_left _ _
  let g (S : Set α) := ⋃ i ∈ I, (a i).rule S
  have hr : Rule μ g := fun S hS ↦ bound_biUnion hμ
    ((le_max_right _ _).trans (le_max_right _ _)) fun i h' ↦ bound_count hμ (hg i h' S hS)
  obtain ⟨Z,hz,haz,hcl⟩ := hr.close hμ ((le_max_left #A #I).trans (le_max_right _ _))
  refine ⟨Z ∩ U,subset_inter haz hs,((mk_le_mk_of_subset inter_subset_left).trans hz).trans_lt
    (max_lt h (max_lt hA hi)),inter_subset_right,?_⟩
  intro i hi S hS hsub
  exact subset_inter ((subset_iUnion₂ (s := fun i (_ : i ∈ I) ↦ (a i).rule S) i hi).trans
    (hcl S hS (hsub.trans inter_subset_left))) (hu i hi S hS (hsub.trans inter_subset_right))

end NW
