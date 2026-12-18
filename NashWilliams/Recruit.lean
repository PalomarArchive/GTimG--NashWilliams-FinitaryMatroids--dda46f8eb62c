module

public import NashWilliams.Pressure

@[expose] public section

open Matroid Set
namespace NW

abbrev Tasks (α : Type*) := α → Set α → Set α → Prop

variable {α : Type*} {M N : Matroid α} {p : Tasks α} {j x : α}
  {A B K L J R Y F : Set α}

def ClosedTasks (p : Tasks α) (T : Set α) :=
  ∀ e L F, L.Finite → p e L F → L ⊆ T → e ∈ T

/-- Encodes the finite trees of requests. The available coordinates J
generate Y using first spans and the requests in p. -/
def Generates (M : Matroid α) (p : Tasks α) (J Y : Set α) :=
  ∀ T : Set α, M.closure T ⊆ T → ClosedTasks p T → J ⊆ T → Y ⊆ T

def Supply (M N : Matroid α) (p : Tasks α) :=
  ∀ e L F, p e L F → ∀ j ∈ N.E, ∀ K ⊆ N.E, K.Finite →
    L ⊆ M.closure K → e ∉ M.closure K →
    ∃ R J B, R ⊆ N.E ∧ Disjoint R (insert j K) ∧ (onto N R).Indep J ∧
      Generates M p (K ∪ J) R ∧ B.Finite ∧ B ⊆ J ∧ (M ／ (K ∪ B)).rk F < (M ／ K).rk F

structure Stage (α : Type*) where
  Y : Set α
  J : Set α
  K : Set α

structure Valid (M N : Matroid α) (p : Tasks α) (j : α) (s : Stage α) : Prop where
  ground : s.Y ⊆ N.E
  indep : (onto N s.Y).Indep (insert j s.J)
  spare : j ∉ s.J
  sub : s.K ⊆ s.J
  finite : s.K.Finite
  gen : Generates M p s.J s.Y

variable {s t u : Stage α}

def Later (s t : Stage α) := s.K ⊆ t.K ∧ s.Y ⊆ t.Y

lemma Later.refl (s : Stage α) : Later s s := ⟨Subset.rfl,Subset.rfl⟩
lemma Later.trans (hst : Later s t) (htu : Later t u) : Later s u :=
  ⟨hst.1.trans htu.1,hst.2.trans htu.2⟩

lemma Valid.within (h : Valid M N p j s) : insert j s.J ⊆ s.Y :=
  h.indep.subset_ground.trans_eq (onto_ground h.ground)

lemma Valid.commit (h : Valid M N p j s) (hf : A.Finite) (ha : A ⊆ s.J) :
    ∃ t, Valid M N p j t ∧ Later s t ∧ A ⊆ t.K :=
  ⟨⟨s.Y,s.J,s.K ∪ A⟩,⟨h.ground,h.indep,h.spare,union_subset h.sub ha,h.finite.union hf,h.gen⟩,
    ⟨subset_union_left,Subset.rfl⟩,subset_union_right⟩

/-- The new region has priority on its overlap with all older ones. -/
lemma priority_pair (hr : R ⊆ N.E) (hy : Y ⊆ N.E)
    (hi : (onto N R).Indep J) (hj : (onto N Y).Indep K) :
    (onto N (R ∪ Y)).Indep (J ∪ (K \ R)) := by
  have hJ := hi.subset_ground.trans_eq (onto_ground hr)
  have hK := hj.subset_ground.trans_eq (onto_ground hy)
  apply (onto_indep_iff (union_subset hr hy) (union_subset_union hJ (sdiff_subset.trans hK))).2
  rintro C hc ⟨e,he,her⟩ hs
  by_cases h : (C ∩ R).Nonempty
  · apply (onto_indep_iff hr hJ).1 hi C hc h
    exact fun x hx ↦ (hs ⟨hx.1,.inl hx.2⟩).resolve_right fun h' ↦ h'.2 hx.2
  have hn : ∀ x ∈ C, x ∉ R := fun x hx hr ↦ h ⟨x,hx,hr⟩
  apply (onto_indep_iff hy hK).1 hj C hc ⟨e,he,her.resolve_left (hn _ he)⟩
  exact fun x hx ↦ ((hs ⟨hx.1,.inr hx.2⟩).resolve_left fun h' ↦ hn x hx.1 (hJ h')).1

lemma Valid.recruit (h : Valid M N p j s) (hr : R ⊆ N.E)
    (hd : Disjoint R (insert j s.K)) (hi : (onto N R).Indep J)
    (hg : Generates M p (s.K ∪ J) R) (hb : B.Finite) (hs : B ⊆ J) :
    Valid M N p j ⟨R ∪ s.Y,J ∪ (s.J \ R),s.K ∪ B⟩ := by
  have hj : j ∉ R := fun h' ↦ disjoint_left.1 hd h' (mem_insert _ _)
  have hk : s.K ⊆ s.J \ R := fun x hx ↦ ⟨h.sub hx,fun h' ↦
    disjoint_left.1 hd h' (mem_insert_of_mem _ hx)⟩
  refine ⟨union_subset hr h.ground,?_,?_,union_subset (hk.trans subset_union_right)
    (hs.trans subset_union_left),h.finite.union hb,?_⟩
  · apply (priority_pair hr h.ground hi h.indep).subset
    rintro y hy
    rcases mem_insert_iff.mp hy with rfl | hy
    · exact .inr ⟨mem_insert _ _,hj⟩
    exact hy.elim Or.inl fun hy' ↦ .inr ⟨mem_insert_of_mem _ hy'.1,hy'.2⟩
  · exact fun h' ↦ h'.elim (fun h'' ↦ hj (hi.subset_ground.trans_eq (onto_ground hr) h''))
      (fun h'' ↦ h.spare h''.1)
  intro T ht hc ha
  have hrt := hg T ht hc (union_subset (hk.trans (subset_union_right.trans ha))
    (subset_union_left.trans ha))
  refine union_subset hrt (h.gen T ht hc ?_)
  intro x hx
  by_cases h' : x ∈ R
  · exact hrt h'
  exact ha (.inr ⟨hx,h'⟩)

def Possible (M N : Matroid α) (p : Tasks α) (j : α) (s : Stage α) (x : α) :=
  ∀ t, Valid M N p j t → Later s t →
    ∃ u, Valid M N p j u ∧ Later t u ∧ x ∈ M.closure u.K

lemma Possible.finite (hf : A.Finite) (ha : ∀ x ∈ A, Possible M N p j s x)
    (ht : Valid M N p j t) (hl : Later s t) :
    ∃ u, Valid M N p j u ∧ Later t u ∧ A ⊆ M.closure u.K := by
  induction A,hf using Set.Finite.induction_on with
  | empty => exact ⟨t,ht,Later.refl t,empty_subset _⟩
  | @insert x A _ _ ih =>
    obtain ⟨v,hv,hlv,hv'⟩ := ih fun y hy ↦ ha y (mem_insert_of_mem _ hy)
    obtain ⟨u,hu,hlu,hx⟩ := ha x (mem_insert _ _) v hv (hl.trans hlv)
    exact ⟨u,hu,hlv.trans hlu,insert_subset hx (hv'.trans (M.closure_subset_closure hlu.1))⟩

lemma Supply.solve (hp : Supply M N p) (hr : p x L F) (ht : Valid M N p j t)
    (hl : L ⊆ M.closure t.K) :
    ∃ u, Valid M N p j u ∧ Later t u ∧ x ∈ M.closure u.K := by
  suffices ∀ n, ∀ v, Valid M N p j v → Later t v → (M ／ v.K).rk F = n →
      ∃ u, Valid M N p j u ∧ Later t u ∧ x ∈ M.closure u.K from
    this _ t ht (Later.refl _) rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv hlv hn
    by_cases hx : x ∈ M.closure v.K
    · exact ⟨v,hv,hlv,hx⟩
    have he := hv.within.trans hv.ground
    obtain ⟨R,J,B,hr',hd,hi,hg,hf,hsub,hdro⟩ :=
      hp _ _ _ hr j (he (mem_insert _ _)) v.K
        (hv.sub.trans ((subset_insert _ _).trans he)) hv.finite
        (hl.trans (M.closure_subset_closure hlv.1)) hx
    exact ih _ (hdro.trans_eq hn) _ (hv.recruit hr' hd hi hg hf hsub)
      (hlv.trans ⟨subset_union_left,subset_union_right⟩) rfl

/-- A finite subset of the available choices suffices to make a position
solvable even after further extensions. -/
def Prepared (M N : Matroid α) (p : Tasks α) (j : α) (s : Stage α) :=
  {x | ∃ A : Set α, A.Finite ∧ A ⊆ s.J ∧
    ∀ t, Valid M N p j t → Later s t → A ⊆ t.K → Possible M N p j t x}

lemma prepared_finite (hf : L.Finite) (hs : L ⊆ Prepared M N p j s) :
    ∃ A : Set α, A.Finite ∧ A ⊆ s.J ∧
      ∀ t, Valid M N p j t → Later s t → A ⊆ t.K → ∀ x ∈ L, Possible M N p j t x := by
  choose B hb hsub hp using fun x hx ↦ hs (show x ∈ L from hx)
  refine ⟨_,hf.biUnion' hb,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp hy
    exact hsub x hx hy
  intro t ht hl ha x hx
  exact hp x hx t ht hl ((subset_iUnion₂ (s := B) x hx).trans ha)

lemma Valid.cover [M.Finitary] (h : Valid M N p j s) (he : N.E ⊆ M.E)
    (hp : Supply M N p) (hx : x ∈ s.Y) :
    ∃ u, Valid M N p j u ∧ Later s u ∧ x ∈ M.closure u.K := by
  have hprep : s.Y ⊆ Prepared M N p j s := by
    apply h.gen
    · intro y hy
      obtain ⟨L,hs,hf,-,hcl⟩ := exists_mem_finite_closure_of_mem_closure hy
      obtain ⟨A,ha,haj,hb⟩ := prepared_finite hf hs
      refine ⟨A,ha,haj,fun t ht hl hat v hv hlv ↦ ?_⟩
      obtain ⟨u,hu,hlu,hcov⟩ := Possible.finite hf (hb t ht hl hat) hv hlv
      exact ⟨u,hu,hlu,closure_subset_closure_of_subset_closure hcov hcl⟩
    · intro y L F hf hr hs
      obtain ⟨A,ha,haj,hb⟩ := prepared_finite hf hs
      refine ⟨A,ha,haj,fun t ht hl hat v hv hlv ↦ ?_⟩
      obtain ⟨u,hu,hlu,hcov⟩ := Possible.finite hf (hb t ht hl hat) hv hlv
      obtain ⟨w,hw,hlw,hxw⟩ := hp.solve hr hu hcov
      exact ⟨w,hw,hlu.trans hlw,hxw⟩
    intro y hy
    have hyg := he (h.ground (h.within (mem_insert_of_mem _ hy)))
    refine ⟨{y},finite_singleton _,singleton_subset_iff.2 hy,fun t ht hl hat v hv hlv ↦
      ⟨v,hv,Later.refl _,?_⟩⟩
    exact M.subset_closure_of_subset' (hat.trans hlv.1) (singleton_subset_iff.2 hyg) rfl
  obtain ⟨A,ha,haj,hb⟩ := hprep hx
  obtain ⟨t,ht,hl,hat⟩ := h.commit ha haj
  obtain ⟨u,hu,hlu,hxu⟩ := hb t ht hl hat t ht (Later.refl _)
  exact ⟨u,hu,hl.trans hlu,hxu⟩

end NW
