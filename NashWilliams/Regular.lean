module

public import NashWilliams.Earlier

@[expose] public section

open Cardinal Order Set Filter
namespace NW
universe u
variable {α ι : Type u} {C : Matroid α → Matroid α → Prop} {μ : Cardinal.{u}}
  {D : Set (Pair α)} {f : Set α → Set α} [LinearOrder ι] [WellFoundedLT ι]
  {Y : ι → Set α} {B : Set ι} {P : Pair α}

/-- The preceding union in the club subchain is an eligible start. If
there is a last member, use that successor cut. Otherwise use the limit
cut at the supremum, which belongs to the club. -/
lemma club_start (hm : Monotone Y) (hb : IsClub B) (i : B) :
    let X := prior (fun j : B ↦ Y j) i
    X = ∅ ∨ (∃ k ∈ B, k < i.val ∧ X = Y k) ∨
      (∃ k ∈ B, k ≤ i.val ∧ X = prior Y k) := by
  intro X
  let A := B ∩ Iio i.val
  have hA : i.val ∈ upperBounds A := fun _ h ↦ le_of_lt h.2
  have hx : ∀ x, x ∈ X ↔ ∃ k ∈ A, x ∈ Y k := by
    intro x
    rw [prior_mem]
    constructor
    · rintro ⟨j,hj,h⟩
      exact ⟨j,⟨j.property,hj⟩,h⟩
    rintro ⟨j,hj,h⟩
    exact ⟨⟨j,hj.1⟩,hj.2,h⟩
  rcases A.eq_empty_or_nonempty with ha | ha
  · left
    exact eq_empty_of_forall_notMem fun x h ↦ by
      obtain ⟨k,hk,-⟩ := (hx x).mp h
      exact (ha ▸ hk : k ∈ (∅ : Set ι))
  obtain ⟨k,hk,hmin⟩ := (wellFounded_lt (α := ι)).has_min (upperBounds A) ⟨_,hA⟩
  have hlub : IsLUB A k := ⟨hk,fun b hb ↦ le_of_not_gt (hmin b hb)⟩
  have hkb := hb.isLUB_mem (show A ⊆ B from inter_subset_left) ha hlub
  right
  by_cases hka : k ∈ A
  · left
    refine ⟨k,hkb,hka.2,subset_antisymm ?_ (fun x h ↦ (hx x).2 ⟨k,hka,h⟩)⟩
    intro x h
    obtain ⟨l,hl,hy⟩ := (hx x).mp h
    exact hm (hk hl) hy
  right
  refine ⟨k,hkb,hlub.2 hA,subset_antisymm ?_ ?_⟩
  · intro x h
    obtain ⟨l,hl,hy⟩ := (hx x).mp h
    exact prior_mem.mpr ⟨l,lt_of_le_of_ne (hk hl) (fun h' ↦ hka (h' ▸ hl)),hy⟩
  intro x h
  obtain ⟨l,hl,hy⟩ := prior_mem.mp h
  have h' : ∃ m ∈ A, l < m := by
    by_contra! hn
    exact hl.not_ge (hlub.2 (fun m hm ↦ hn m hm))
  obtain ⟨m,hma,hlm⟩ := h'
  exact (hx x).mpr ⟨m,hma,hm hlm.le hy⟩

lemma club_join (hm : Monotone Y) (hb : IsClub B) (hc : P.inClass C)
    (hg : ∀ i ∈ B, (P.post (prior Y i)).inClass C ∧ (P.post (Y i)).inClass C)
    (hd : ∀ i ∈ B, ∀ X ∈ history Y i, (P.post X).inClass C → (P.post X).matches (Y i)) :
    P.matches (⋃ i, Y i) := by
  have he : (⋃ i : B, Y i) = ⋃ i, Y i := by
    refine subset_antisymm (iUnion_subset fun i ↦ subset_iUnion Y i) (iUnion_subset fun i ↦ ?_)
    obtain ⟨j,hj,hij⟩ := hb.isCofinal i
    exact (hm hij).trans (subset_iUnion (fun j : B ↦ Y j) ⟨j,hj⟩)
  rw [← he]
  apply match_layers_post
  intro i
  rcases club_start hm hb i with hx | ⟨k,hk,hki,hx⟩ | ⟨k,hk,hki,hx⟩
  · rw [hx]
    exact hd _ i.property _ (history_empty _ _) (by rw [Pair.post_empty]; exact hc)
  · rw [hx]
    exact hd _ i.property _ (history_succ Y hki) (hg k hk).2
  rw [hx]
  exact hd _ i.property _ (history_prior Y hki) (hg k hk).1

lemma regular_restrictions_aux [IsRegularCardinalOrder ι] [Nonempty ι] [NoMaxOrder ι]
    (hp : Preserved C) (ih : Smaller C μ) (h : ℵ₀ < μ) (hr : μ.IsRegular)
    (hc : cof ι = μ) (s : Scale μ ι) (hsize : ∀ i, #(Iic i) ≤ s.ν i) :
    Restrictions C μ := by
  intro D hd hdC f hf
  obtain ⟨q⟩ := s.schedule hd hf
  have hco : ℵ₀ < cof ι := h.trans_eq hc.symm
  have hreg : (cof ι).IsRegular := hc.symm ▸ hr
  choose! p hprep hclub using fun (P : Pair α) hP ↦
    hp.chain P.M P.N P.eq (hdC P hP) ι hco hreg
  obtain ⟨Y,hm,hy,hs⟩ := regular_chain ih q hsize hdC hprep
  have hY : ∀ i, #(Y i) < cof ι := fun i ↦ (hy i).trans_lt ((s.lt i).trans_eq hc.symm)
  refine ⟨_,s.union_size h.le hy,q.union_closed hm (fun i A ha hA ↦
    ((hs i).rule A ha hA).trans (subset_iUnion Y i)),?_⟩
  intro P hP
  obtain ⟨d,hd⟩ := q.active hP
  have ha : ∀ᶠ i in clubs ι hco, P ∈ q.d i :=
    (clubs_gt d).mono fun i hi ↦ q.mono hi.le hd
  have hclosed : ∀ᶠ i in clubs ι hco, Closed (p P (prior Y i)) (⋃ j, Y j) := by
    apply ha.mono
    intro i hi A hA hsub
    have hd' : Directed (· ⊆ ·) Y :=
      fun j k ↦ ⟨max j k,hm (le_max_left _ _),hm (le_max_right _ _)⟩
    obtain ⟨j,hj⟩ := finite_directed hd' hA hsub
    have hle := le_max_left i j
    exact ((hs (max i j)).prep P (q.mono hle hi) _ (history_prior Y hle) A hA
      (hj.trans (hm (le_max_right i j)))).trans (subset_iUnion Y _)
  obtain ⟨B,hb,hboth⟩ := clubs_iff.mp (ha.and (hclub P hP Y hm hY hclosed))
  exact club_join hm hb (hdC P hP)
    (fun i hi ↦ ⟨(hboth i hi).2,(hs i).good P (hboth i hi).1⟩)
    (fun i hi ↦ (hs i).diff P (hboth i hi).1)

lemma regular_restrictions (hp : Preserved C) (ih : Smaller C μ)
    (h : ℵ₀ < μ) (hr : μ.IsRegular) : Restrictions C μ := by
  obtain ⟨s,hs⟩ := regular_scale h
  have hc : cof μ.ord.ToType = μ := (Ordinal.cof_toType _).trans hr.cof_ord
  let _ : IsRegularCardinalOrder μ.ord.ToType := ⟨by rw [Ordinal.type_toType,hc]⟩
  let _ := ord_nonempty h.le
  let _ := ord_noMax h.le
  exact regular_restrictions_aux hp ih h hr hc s hs

end NW
