module

public import NashWilliams.Rounds
public import NashWilliams.Reverse

@[expose] public section

open Matroid Set Cardinal Order Filter
namespace NW
universe u
variable {α ι : Type u} {M N : Matroid α} {f : Filter ι} {κ μ : Cardinal.{u}}
    {X : ι → Set α} {U : Set α} {a : ι → Packet α}

lemma active_supply (he : M.E = N.E) (hκ : ℵ₀ < κ) (hr : κ.IsRegular)
    (hp : Presses f X) (hc : ∀ A : Set α, #A < κ → A ⊆ U → ∀ᶠ i in f, A ⊆ X i)
    (ha : ∃ᶠ i in f, Active M N κ U (X i) (a i)) :
    ∃ G, Reserve M N κ U X a G := by
  let p : Offers ι α := fun i e L F ↦ Active M N κ U (X i) (a i) ∧ (a i).offer e L F
  have hl : Legal M f X p := by
    refine ⟨fun _ e L F h ↦ (h.1.sound.data e L F h.2).1,
      fun _ e L F h ↦ (h.1.sound.data e L F h.2).2.1,
      fun _ e L F h ↦ (h.1.sound.data e L F h.2).2.2.1,
      fun _ e L F h ↦ (h.1.sound.data e L F h.2).2.2.2.1,?_⟩
    rintro i e L F ⟨hi,h⟩
    exact (hc _ hi.small hi.inside).mono fun _ h' ↦ (hi.sound.data e L F h).2.2.2.2.1.trans h'
  let good (i : ι) := ∀ e L F, p i e L F → ∀ K, (∀ᶠ j in f, K ⊆ X j) →
    L ⊆ M.closure K → e ∉ M.closure K → ∃ᶠ j in f, Fresh M p K F j
  have hg : ∀ᶠ i in f, good i := uniform_fresh hl hp
  let G := {i | Active M N κ U (X i) (a i) ∧ good i}
  refine ⟨G,he,hκ,hr,fun _ hi ↦ hi.1,(ha.and_eventually hg).exists,?_⟩
  rintro i ⟨hi,hi'⟩ e L F h A K hA hU hk hl' hn
  have hcov := hc _ hA hU
  have hfr := hi' e L F ⟨hi,h⟩ K (hcov.mono fun _ h' ↦ hk.trans h') hl' hn
  obtain ⟨b,⟨v,D,⟨hb,hp'⟩,hv⟩,hg',ha'⟩ := (hfr.and_eventually (hg.and hcov)).exists
  exact ⟨b,⟨hb,hg'⟩,ha',v,D,hp',hv⟩

variable [M.Finitary] [N.Finitary]

lemma packets (he : M.E = N.E) :
    ∃ a : Set α → Packet α, ∀ A, Hindered (M ／ A) (N ／ A) → Sound M N A (a A) := by
  classical
  let _ : Nonempty (Packet α) := ⟨⟨∅,∅,∅,∅,fun _ ↦ ∅,fun _ _ _ ↦ False⟩⟩
  exact ⟨fun A ↦ Classical.epsilon (Sound M N A),fun _ h ↦
    Classical.epsilon_spec (packet_exists he h)⟩

lemma Unhindered.rule (hu : Unhindered M N) (he : M.E = N.E) (hm : ℵ₀ ≤ μ) :
    ∃ g, Rule μ g ∧ ∀ X : Set α, #X ≤ μ → Closed g X → Unhindered (M ／ X) (N ／ X) := by
  apply (ruleFilter_iff (hm := hm)).mp
  by_contra hbad
  obtain ⟨a,ha⟩ := packets he
  have hκ := hm.trans_lt (lt_succ μ)
  have he' : ∃ᶠ i in ruleFilter α μ hm, Active M N (succ μ) univ i (a i) := by
    apply ((not_eventually.mp hbad).and_eventually ruleFilter_small).mono
    rintro i ⟨hi,hx⟩
    have hs := ha i (not_not.mp hi)
    exact ⟨hs,lt_succ_iff.mpr (hs.size.trans (max_le hm hx)),
      subset_univ _,fun _ _ _ ↦ subset_univ _⟩
  obtain ⟨G,r⟩ := active_supply (a := fun i ↦ a i) he hκ (isRegular_succ hm)
    (ruleFilter_presses hm) (U := univ) (fun A hA _ ↦ ruleFilter_subset (lt_succ_iff.mp hA)) he'
  exact hu r.hindered

/-- At a cut A all the prescribed elements are added by the empty
input. Together with the support rule these cost at most max ℵ₀ #A. -/
def Prep (g : Set α → Set α → Set α) :=
  ∀ A : Set α, Rule (max ℵ₀ #A) (g A)

def ChainClause (M N : Matroid α) (C : Matroid α → Matroid α → Prop)
    (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] [IsRegularCardinalOrder ι]
    [Nonempty ι] [NoMaxOrder ι] (h : ℵ₀ < cof ι) :=
  ∃ g, Prep g ∧ ∀ Y : ι → Set α, Monotone Y → (∀ i, #(Y i) < cof ι) →
    (∀ᶠ i in clubs ι h, Closed (g (prior Y i)) (⋃ j, Y j)) →
      ∀ᶠ i in clubs ι h, C (M ／ prior Y i) (N ／ prior Y i)

structure Preserved (C : Matroid α → Matroid α → Prop) : Prop where
  rule : ∀ (M N : Matroid α) [M.Finitary] [N.Finitary], M.E = N.E → C M N →
    ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → ∃ g, Rule μ g ∧ ∀ X : Set α, #X ≤ μ → Closed g X →
      C (M ／ X) (N ／ X)
  chain : ∀ (M N : Matroid α) [M.Finitary] [N.Finitary], M.E = N.E → C M N →
    ∀ (ι : Type u) [LinearOrder ι] [WellFoundedLT ι] [IsRegularCardinalOrder ι]
      [Nonempty ι] [NoMaxOrder ι] (h : ℵ₀ < cof ι), (cof ι).IsRegular →
      ChainClause M N C ι h

theorem preserved_V : Preserved (V (α := α)) := by
  refine ⟨fun _ _ _ _ he hv _ hm ↦ hv.rule he hm,?_⟩
  intro M N _ _ he hv ι _ _ _ _ _ h _
  obtain ⟨g,hg,hpres⟩ := V.prescriptions (ι := ι) hv he
  refine ⟨g,fun _ ↦ (hg _).rule (le_max_left _ _),fun Y hm hy hz ↦
    hpres _ _ _ ?_ (clubs_presses h hm hy) hz⟩
  exact fun _ hs hf ↦ clubs_prior ((le_aleph0_iff_set_countable.2 hf.countable).trans_lt h) hs

theorem preserved_U : Preserved (Unhindered (α := α)) := by
  refine ⟨fun _ _ _ _ he hu _ hm ↦ hu.rule he hm,?_⟩
  intro M N _ _ he hu ι _ _ _ _ _ h hr
  obtain ⟨a,ha⟩ := packets he
  classical
  let g (A : Set α) (S : Set α) :=
    if Hindered (M ／ A) (N ／ A) then (a A).sample ∪ (a A).rule S else ∅
  refine ⟨g,?_,?_⟩
  · intro A S hS
    unfold g
    split
    next hh =>
      have hs := ha A hh
      exact bound_union (le_max_left _ _) hs.size
        (bound_count (le_max_left _ _) (hs.count _ hS))
    exact bound_count (le_max_left _ _) countable_empty
  intro Y hm hy hz
  by_contra hbad
  let X := prior Y
  let U := ⋃ i, Y i
  have hact : ∃ᶠ i in clubs ι h, Active M N (cof ι) U (X i) (a (X i)) := by
    apply ((not_eventually.mp hbad).and_eventually hz).mono
    rintro i ⟨hi,hz'⟩
    have hh : Hindered (M ／ X i) (N ／ X i) := not_not.mp hi
    have hs := ha _ hh
    have hX : X i ⊆ Y i := iUnion₂_subset fun _ hj ↦ hm (le_of_lt hj)
    have hcl : Closed (fun S ↦ (a (X i)).sample ∪ (a (X i)).rule S) U := by
      intro S hS hsu
      simpa only [g,X,hh,↓reduceIte] using hz' S hS hsu
    exact ⟨hs,hs.size.trans_lt (max_lt h ((mk_le_mk_of_subset hX).trans_lt (hy i))),
      (closed_pair hcl).1 ∅ finite_empty (empty_subset _),(closed_pair hcl).2⟩
  obtain ⟨G,r⟩ := active_supply (a := fun i ↦ a (X i)) he h hr (clubs_presses h hm hy)
    (fun _ hA hs ↦ clubs_prior hA hs) hact
  exact hu r.hindered
end NW
