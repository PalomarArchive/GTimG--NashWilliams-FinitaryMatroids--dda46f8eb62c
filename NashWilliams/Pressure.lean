module

public import NashWilliams.Drop

@[expose] public section

open Matroid Set Filter
namespace NW
variable {α ι : Type*} {M : Matroid α} {A B K L T S F : Set α} {e : α}

lemma over_subset (hi : (M ／ A).Indep T) (hs : B ⊆ A) : (M ／ B).Indep T := by
  have h : (M ／ B ／ A).Indep T := by rwa [contract_contract,union_eq_self_of_subset_left hs]
  exact h.of_contract

lemma over_union (hl : (M ／ A).Indep L) (ht : (M ／ (A ∪ L)).Indep T) :
    (M ／ A).Indep (T ∪ L) := by
  rw [← contract_contract] at ht
  exact (hl.contract_indep_iff.mp ht).2

lemma over_swap (hl : (M ／ A).Indep L) (ht : (M ／ (A ∪ L)).Indep T) :
    (M ／ (A ∪ T)).Indep L := by
  rw [← contract_contract] at ht ⊢
  have h := hl.contract_indep_iff.mp ht
  exact ht.of_contract.contract_indep_iff.mpr ⟨h.1.symm,by rw [union_comm]; exact h.2⟩

lemma over_cancel (ht : (M ／ insert e K).Indep T) (he : e ∈ M.E)
    (hn : e ∉ M.closure K) : e ∉ M.closure (K ∪ T) := by
  have heK : e ∉ K := fun h ↦ hn (M.subset_closure_of_subset' (singleton_subset_iff.mpr h)
    (singleton_subset_iff.mpr he) rfl)
  have hi : (M ／ K).Indep {e} := by
    rw [indep_singleton,isNonloop_iff_mem_compl_loops,contract_ground,loops,
      contract_closure_eq,empty_union]
    exact ⟨⟨he,heK⟩,fun h ↦ hn h.1⟩
  have h' : (M ／ (K ∪ {e})).Indep T := by rwa [union_singleton]
  have h'' := over_swap hi h'
  exact contract_avoid h'' (mem_singleton e)

/-- Prepend one failed test to a sequence of later failed tests. The
later terminals remain independent on contracting L since L is
independent over their entire spanning set. -/
lemma prepend_failure (hl : (M ／ F).Indep L) (ht : (M ／ (F ∪ L)).Indep T)
    (ht' : (M ／ insert e K).Indep T)
    (hs : (M ／ T).Indep S) (hsf : S ⊆ M.closure (F ∪ T))
    (hsk : S ⊆ M.closure (K ∪ T)) (hlk : L ⊆ M.closure K)
    (he : e ∈ M.closure (F ∪ L)) (hne : e ∉ M.closure K) :
    e ∉ S ∧ (M ／ (T ∪ L)).Indep (insert e S) := by
  have hli : (M ／ (F ∪ T)).Indep L := over_swap hl ht
  have hli' : (M ／ (T ∪ S)).Indep L :=
    contract_indep_mono hli (union_subset (M.subset_closure_of_subset' subset_union_right
      ht.of_contract.subset_ground) hsf)
  have hi := over_swap hs hli'
  have heg := M.closure_subset_ground _ he
  have hno := over_cancel ht' heg hne
  have hne' : e ∉ S := fun h ↦ hno (hsk h)
  have hnt : e ∉ T := fun h ↦ hno (M.subset_closure_of_subset' subset_union_right
    ht.of_contract.subset_ground h)
  have hnl : e ∉ L := fun h ↦ hne (hlk h)
  refine ⟨hne',(hi.insert_indep_iff_of_notMem hne').2 ?_⟩
  rw [contract_ground,contract_closure_eq]
  refine ⟨⟨heg,fun h ↦ h.elim hnt hnl⟩,fun h ↦ hno ?_⟩
  exact closure_subset_closure_of_subset_closure (union_subset hsk (union_subset
    (M.subset_closure_of_subset' subset_union_right ht.of_contract.subset_ground)
    (hlk.trans (M.closure_subset_closure subset_union_left)))) h.1

/-- Filter form of pressing down a finite subset of a cut. -/
def Presses (f : Filter ι) (X : ι → Set α) :=
  ∀ p : ι → Set α → Prop, (∃ᶠ i in f, ∃ F : Set α, F.Finite ∧ F ⊆ X i ∧ p i F) →
    ∃ F : Set α, F.Finite ∧ ∃ᶠ i in f, p i F

abbrev Offers (ι α : Type*) := ι → α → Set α → Set α → Prop

variable {f : Filter ι} {X : ι → Set α} {p : Offers ι α}

structure Legal (M : Matroid α) (f : Filter ι) (X : ι → Set α) (p : Offers ι α) : Prop where
  finite : ∀ ⦃i e L F⦄, p i e L F → F.Finite
  cut : ∀ ⦃i e L F⦄, p i e L F → F ⊆ X i
  indep : ∀ ⦃i e L F⦄, p i e L F → (M ／ X i).Indep L
  spans : ∀ ⦃i e L F⦄, p i e L F → e ∈ M.closure (F ∪ L)
  small : ∀ ⦃i e L F⦄, p i e L F → ∀ᶠ j in f, insert e (F ∪ L) ⊆ X j

def Fresh (M : Matroid α) (p : Offers ι α) (K F : Set α) (j : ι) :=
  ∃ v D, p j v D F ∧ v ∉ M.closure (K ∪ D)

def Failure (M : Matroid α) (f : Filter ι) (X : ι → Set α) (p : Offers ι α)
    (i : ι) (F : Set α) :=
  ∃ e L K, p i e L F ∧ (∀ᶠ j in f, K ⊆ X j) ∧ L ⊆ M.closure K ∧
    e ∉ M.closure K ∧ ¬ ∃ᶠ j in f, Fresh M p K F j

/-- Arbitrarily many terminals independent over the collected coordinates.
B specifies all the requirements imposed by previous choices. -/
lemma failures_large (h : Legal M f X p) (hf : ∃ᶠ i in f, Failure M f X p i F)
    (n : ℕ) (B : ι → Prop) (hb : ∀ᶠ i in f, B i) :
    ∃ S T : Set α, S.Finite ∧ S.ncard = n ∧ (M ／ T).Indep S ∧ S ⊆ M.closure (F ∪ T) ∧
      (∀ A, (∀ i, B i → A ⊆ X i) → (M ／ A).Indep T) ∧
      ∀ K, (∀ i, B i → ¬ Fresh M p K F i) → S ⊆ M.closure (K ∪ T) := by
  induction n generalizing B with
  | zero =>
    exact ⟨∅,∅,finite_empty,ncard_empty _,Matroid.empty_indep _,empty_subset _,
      fun _ _ ↦ Matroid.empty_indep _,fun _ _ ↦ empty_subset _⟩
  | succ n ih =>
    obtain ⟨i,⟨e,L,K,hp,hk,hlk,he,hn⟩,hi⟩ := (hf.and_eventually hb).exists
    obtain ⟨S,T,hs,hsn,hsi,hsf,ht,hsk⟩ :=
      ih _ (hb.and ((h.small hp).and (hk.and (not_frequently.mp hn))))
    have ht' : (M ／ (F ∪ L)).Indep T :=
      ht _ fun j hj ↦ (subset_insert _ _).trans hj.2.1
    have ht'' : (M ／ insert e K).Indep T :=
      ht _ fun j hj ↦ insert_subset (hj.2.1 (mem_insert _ _)) hj.2.2.1
    have hsp := h.spans hp
    obtain ⟨hne,hi'⟩ := prepend_failure (over_subset (h.indep hp) (h.cut hp))
      ht' ht'' hsi hsf (hsk K fun j hj ↦ hj.2.2.2) hlk hsp he
    refine ⟨insert e S,T ∪ L,hs.insert _,by rw [ncard_insert_of_notMem hne hs,hsn],hi',
      insert_subset (M.closure_subset_closure (union_subset_union Subset.rfl subset_union_right) hsp)
        (hsf.trans (M.closure_subset_closure (union_subset_union Subset.rfl subset_union_left))),?_,?_⟩
    · intro A ha
      apply over_union (over_subset (h.indep hp) (ha i hi))
      exact ht _ fun j hj ↦ union_subset (ha j hj.1)
        (subset_union_right.trans ((subset_insert _ _).trans hj.2.1))
    intro A ha
    have hmem : e ∈ M.closure (A ∪ L) := by
      by_contra hh
      exact ha i hi ⟨e,L,hp,hh⟩
    exact insert_subset (M.closure_subset_closure (union_subset_union Subset.rfl subset_union_right)
      hmem) ((hsk A fun j hj ↦ ha j hj.1).trans
        (M.closure_subset_closure (union_subset_union Subset.rfl subset_union_left)))

lemma no_failures (h : Legal M f X p) (hF : F.Finite) :
    ¬ ∃ᶠ i in f, Failure M f X p i F := by
  intro hfail
  obtain ⟨S,T,-,hcard,hi,hs,-⟩ := failures_large h hfail (M.rk F + 1)
    (fun _ ↦ True) (Eventually.of_forall fun _ ↦ trivial)
  have hsub : S ⊆ (M ／ T).closure F := by
    rw [contract_closure_eq]
    exact fun _ hx ↦ ⟨hs hx,(hi.subset_ground hx).2⟩
  have hr := ((M ／ T).isRkFinite_of_finite hF).closure.rk_le_of_subset hsub
  rw [hi.rk_eq_ncard,rk_closure_eq,hcard] at hr
  have hm : (M ／ T).rk F ≤ M.rk F := by
    simpa using rank_mono_left (K := ∅) (K' := T) M hF (empty_subset _)
  omega

/-- The exceptions are discarded before choosing the triple or the
parameter K. Smallness here means eventual containment in a cut. -/
theorem uniform_fresh (h : Legal M f X p) (hp : Presses f X) :
    ∀ᶠ i in f, ∀ e L F, p i e L F → ∀ K, (∀ᶠ j in f, K ⊆ X j) →
      L ⊆ M.closure K → e ∉ M.closure K → ∃ᶠ j in f, Fresh M p K F j := by
  have he : ∀ᶠ i in f, ¬ ∃ F : Set α, F.Finite ∧ F ⊆ X i ∧ Failure M f X p i F := by
    apply not_frequently.mp
    intro h'
    obtain ⟨F,hF,hfail⟩ := hp _ h'
    exact no_failures h hF hfail
  apply he.mono
  intro i hi e L F h' K hk hl he
  by_contra hf
  exact hi ⟨F,h.finite h',h.cut h',e,L,K,h',hk,hl,he,hf⟩
end NW
