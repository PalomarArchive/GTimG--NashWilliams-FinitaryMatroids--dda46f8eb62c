module

public import NashWilliams.RuleFilter
public import Mathlib.SetTheory.Cardinal.Cofinality.Club

@[expose] public section

open Cardinal Order Set Filter
namespace NW
universe u
variable {α ι : Type u} {A : Set α}

lemma finite_directed {ι : Type*} {s : ι → Set α} [Nonempty ι] (hd : Directed (· ⊆ ·) s)
    (ha : A.Finite) (hs : A ⊆ ⋃ i, s i) : ∃ i, A ⊆ s i := by
  induction A,ha using Set.Finite.induction_on with
  | empty => exact ⟨Classical.arbitrary _,empty_subset _⟩
  | @insert x A _ _ ih =>
    obtain ⟨i,hi⟩ := ih ((subset_insert _ _).trans hs)
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hs (mem_insert _ _))
    obtain ⟨k,hk,hk'⟩ := hd i j
    exact ⟨k,insert_subset (hk' hj) (hi.trans hk)⟩

variable [LinearOrder ι] {Y : ι → Set α}
def prior (Y : ι → Set α) (i : ι) := ⋃ j ∈ Iio i, Y j

lemma prior_mem {i : ι} {x : α} : x ∈ prior Y i ↔ ∃ j < i, x ∈ Y j := by simp [prior]

lemma prior_mono (Y : ι → Set α) : Monotone (prior Y) := by
  intro i j hij x hx
  obtain ⟨k,hk,hx⟩ := prior_mem.mp hx
  exact prior_mem.mpr ⟨k,hk.trans_le hij,hx⟩

lemma finite_prior (hm : Monotone Y) {i : ι} (ha : A.Finite) (hne : A.Nonempty)
    (hs : A ⊆ prior Y i) : ∃ j < i, A ⊆ Y j := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨j,hj,-⟩ := prior_mem.mp (hs hx)
  have : Nonempty (Iio i) := ⟨j,hj⟩
  have hd : Directed (· ⊆ ·) (fun k : Iio i ↦ Y k) :=
    fun k l ↦ ⟨max k l,hm (show (k : ι) ≤ (max k l : Iio i).val from le_max_left k l),
      hm (show (l : ι) ≤ (max k l : Iio i).val from le_max_right k l)⟩
  obtain ⟨k,hk⟩ := finite_directed hd ha (fun y hy ↦ by
    obtain ⟨m,hM,h'⟩ := prior_mem.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨m,hM⟩,h'⟩)
  exact ⟨k,k.property,hk⟩

def clubs (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] (h : ℵ₀ < cof ι) : Filter ι where
  sets := {s | ∃ t, IsClub t ∧ t ⊆ s}
  univ_sets := ⟨univ,.univ,Subset.rfl⟩
  sets_of_superset := by
    rintro s t ⟨v,hv,hvs⟩ hst
    exact ⟨v,hv,hvs.trans hst⟩
  inter_sets := by
    rintro s t ⟨v,hv,hvs⟩ ⟨w,hw,hwt⟩
    exact ⟨_,IsClub.inter h.ne' hv hw,inter_subset_inter hvs hwt⟩

variable [WellFoundedLT ι]
variable {h : ℵ₀ < cof ι}

lemma clubs_iff {p : ι → Prop} : (∀ᶠ i in clubs ι h, p i) ↔
    ∃ t, IsClub t ∧ ∀ i ∈ t, p i :=
  ⟨fun ⟨s,hs,hp⟩ ↦ ⟨s,hs,fun _ hi ↦ hp hi⟩,fun ⟨s,hs,hp⟩ ↦ ⟨s,hs,fun _ hi ↦ hp _ hi⟩⟩

instance clubs_neBot [Nonempty ι] : (clubs ι h).NeBot := by
  rw [neBot_iff,Ne,← empty_mem_iff_bot]
  rintro ⟨t,ht,h'⟩
  obtain ⟨i,hi⟩ := ht.nonempty
  exact h' hi

lemma clubs_gt [NoMaxOrder ι] (i : ι) : ∀ᶠ j in clubs ι h, i < j := by
  apply clubs_iff.2
  refine ⟨Ioi i,⟨?_,?_⟩,fun _ hj ↦ hj⟩
  · rintro s hs ⟨j,hj⟩ _ a ha
    exact lt_of_lt_of_le (hs hj : i < j) (ha.1 hj)
  intro a
  obtain ⟨j,hj⟩ := exists_gt (max a i)
  exact ⟨j,(le_max_right _ _).trans_lt hj,((le_max_left _ _).trans_lt hj).le⟩

lemma clubs_all {β : Type u} {p : β → ι → Prop} (hb : #β < cof ι)
    (he : ∀ b, ∀ᶠ i in clubs ι h, p b i) : ∀ᶠ i in clubs ι h, ∀ b, p b i := by
  choose s hs hp using fun b ↦ clubs_iff.mp (he b)
  exact clubs_iff.mpr ⟨_,IsClub.iInter h.ne' (by simpa using hb) hs,
    fun i hi b ↦ hp b i (mem_iInter.mp hi b)⟩

lemma clubs_prior [NoMaxOrder ι] (ha : #A < cof ι) (hs : A ⊆ ⋃ i, Y i) :
    ∀ᶠ i in clubs ι h, A ⊆ prior Y i := by
  have he : ∀ x : A, ∀ᶠ i in clubs ι h, x.val ∈ prior Y i := by
    intro x
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hs x.property)
    exact (clubs_gt j).mono fun i hi ↦ prior_mem.mpr ⟨j,hi,hj⟩
  exact (clubs_all ha he).mono fun _ hi x hx ↦ hi ⟨x,hx⟩

lemma clubs_presses [IsRegularCardinalOrder ι] (h : ℵ₀ < cof ι)
    (hm : Monotone Y) (hy : ∀ i, #(Y i) < cof ι) : Presses (clubs ι h) (prior Y) := by
  intro p hstat
  by_contra hn
  have he : ∀ F : Set α, F.Finite → ∀ᶠ i in clubs ι h, ¬ p i F :=
    fun F hf ↦ not_frequently.mp fun hf' ↦ hn ⟨F,hf,hf'⟩
  have hh : ∀ j, ∀ᶠ i in clubs ι h, ∀ F : parts (Y j), ¬ p i F.val := by
    intro j
    refine clubs_all ?_ fun F : parts (Y j) ↦ he F.val F.property.1
    exact (bound_parts (le_max_left ℵ₀ #(Y j)) (le_max_right _ _)).trans_lt (max_lt h (hy j))
  choose s hs hp using fun j ↦ clubs_iff.mp (hh j)
  have hd : ∀ᶠ i in clubs ι h, ∀ j < i, i ∈ s j :=
    clubs_iff.mpr ⟨_,IsClub.diag h.ne' hs,fun _ hi ↦ hi⟩
  obtain ⟨i,⟨F,hf,hsub,hi⟩,hd',h0⟩ :=
    (hstat.and_eventually (hd.and (he ∅ finite_empty))).exists
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact h0 hi
  obtain ⟨j,hj,hF⟩ := finite_prior hm hf hne hsub
  exact hp j i (hd' j hj) ⟨F,hf,hF⟩ hi

end NW
