/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic
public import Mathlib.Tactic.Choose
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.Regular
public import MPSHorseshoe.Defs.Auxiliary

/-!
# A closed part of a connected set that is cut off at finitely many points has finitely many components
-/

@[expose] public section

namespace MPSHorseshoe.Planar

/-- A nonempty closed piece that is clopen relative to `A` must meet the cut set. -/
private theorem closed_piece_meets_cut {S A P V : Set ℂ}
    (hS : IsCompact S) (hSc : IsConnected S) (hAS : A ⊆ S)
    (hcl : closure (S \ A) ∩ A ⊆ P) (hne : (S \ A).Nonempty)
    (hVA : V ⊆ A) (hV : IsClosed V) (hAV : IsClosed (A \ V))
    (hVne : V.Nonempty) :
    (V ∩ P).Nonempty := by
  classical
  by_contra hVP
  have havoid : ∀ z ∈ V, z ∉ P := by
    intro z hzV hzP
    exact hVP ⟨z, hzV, hzP⟩
  let W : Set ℂ := (A \ V) ∪ (closure (S \ A) ∩ S)
  have hW : IsClosed W :=
    hAV.union (isClosed_closure.inter hS.isClosed)
  have hdisj : Disjoint V W := by
    refine Set.disjoint_left.mpr ?_
    intro z hzV hzW
    rcases hzW with hzAV | hzcl
    · exact hzAV.2 hzV
    · exact havoid z hzV (hcl ⟨hzcl.1, hVA hzV⟩)
  have hcover : S ⊆ V ∪ W := by
    intro z hzS
    by_cases hzV : z ∈ V
    · exact Or.inl hzV
    · right
      by_cases hzA : z ∈ A
      · exact Or.inl ⟨hzA, hzV⟩
      · exact Or.inr ⟨subset_closure ⟨hzS, hzA⟩, hzS⟩
  have hopenCover : S ⊆ Wᶜ ∪ Vᶜ := by
    intro z _
    by_cases hzV : z ∈ V
    · exact Or.inl (fun hzW => Set.disjoint_left.mp hdisj hzV hzW)
    · exact Or.inr hzV
  have hleft : (S ∩ Wᶜ).Nonempty := by
    rcases hVne with ⟨z, hzV⟩
    exact ⟨z, hAS (hVA hzV),
      fun hzW => Set.disjoint_left.mp hdisj hzV hzW⟩
  have hright : (S ∩ Vᶜ).Nonempty := by
    rcases hne with ⟨z, hzS, hzA⟩
    exact ⟨z, hzS, fun hzV => hzA (hVA hzV)⟩
  obtain ⟨z, hzS, hzW, hzV⟩ :=
    hSc.isPreconnected Wᶜ Vᶜ hW.isOpen_compl hV.isOpen_compl
      hopenCover hleft hright
  rcases hcover hzS with hz | hz
  · exact hzV hz
  · exact hzW hz

/-- Finitely many clopen exclusions can be imposed simultaneously. -/
private theorem finite_clopen_avoid {X Y : Type*} [TopologicalSpace X]
    (f : X → Y) (x : X) {P : Set Y} (hP : P.Finite)
    (hsep : ∀ p ∈ P, ∃ U : Set X, IsClopen U ∧ x ∈ U ∧
      ∀ y ∈ U, f y ≠ p) :
    ∃ U : Set X, IsClopen U ∧ x ∈ U ∧ ∀ y ∈ U, f y ∉ P := by
  classical
  revert hsep
  induction P, hP using Set.Finite.induction_on with
  | empty =>
      intro _
      refine ⟨Set.univ, isClopen_univ, Set.mem_univ x, ?_⟩
      intro y _ hy
      exact hy
  | @insert p P hp hP ih =>
      intro hsep
      obtain ⟨U, hU, hxU, hUp⟩ := hsep p (by simp)
      obtain ⟨V, hV, hxV, hVP⟩ :=
        ih (fun q hq => hsep q (Set.mem_insert_of_mem p hq))
      refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, ?_⟩
      intro y hy hyP
      rcases Set.mem_insert_iff.mp hyP with hyp | hyP
      · exact hUp y hy.1 hyp
      · exact hVP y hy.2 hyP

/-- The image of a component of the compact subtype meets the finite cut set. -/
private theorem component_image_meets_cut {A P : Set ℂ}
    (hAc : IsCompact A) (hP : P.Finite)
    (hcontact : ∀ V : Set ℂ, V ⊆ A → IsClosed V → IsClosed (A \ V) →
      V.Nonempty → (V ∩ P).Nonempty)
    (x : A) :
    ((Subtype.val '' connectedComponent x : Set ℂ) ∩ P).Nonempty := by
  classical
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  by_contra hbad
  have hsep : ∀ p ∈ P, ∃ U : Set A, IsClopen U ∧ x ∈ U ∧
      ∀ y ∈ U, (y : ℂ) ≠ p := by
    intro p hp
    by_cases hpA : p ∈ A
    · let y : A := ⟨p, hpA⟩
      have hycc : y ∉ connectedComponent x := by
        intro hy
        exact hbad ⟨p, ⟨y, hy, rfl⟩, hp⟩
      obtain ⟨U, hU, hxU, hyU⟩ :
          ∃ U : Set A, IsClopen U ∧ x ∈ U ∧ y ∉ U := by
        by_contra hn
        apply hycc
        have hall : ∀ U : Set A, IsClopen U → x ∈ U → y ∈ U := by
          intro U hU hxU
          by_contra hyU
          exact hn ⟨U, hU, hxU, hyU⟩
        rw [connectedComponent_eq_iInter_isClopen x]
        simp only [Set.mem_iInter]
        aesop
      refine ⟨U, hU, hxU, ?_⟩
      intro z hzU hzp
      have hzy : z = y := Subtype.ext hzp
      exact hyU (hzy ▸ hzU)
    · refine ⟨Set.univ, isClopen_univ, Set.mem_univ x, ?_⟩
      intro y _ hyp
      exact hpA (hyp ▸ y.property)
  obtain ⟨U, hU, hxU, hUP⟩ :=
    finite_clopen_avoid (fun y : A => (y : ℂ)) x hP hsep
  let V : Set ℂ := Subtype.val '' U
  have hVA : V ⊆ A := by
    rintro z ⟨y, hy, rfl⟩
    exact y.property
  have hV : IsClosed V :=
    (hU.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hAVeq : A \ V = Subtype.val '' Uᶜ := by
    apply Set.Subset.antisymm
    · rintro z ⟨hzA, hzV⟩
      refine ⟨⟨z, hzA⟩, ?_, rfl⟩
      intro hzU
      exact hzV ⟨⟨z, hzA⟩, hzU, rfl⟩
    · rintro z ⟨y, hy, rfl⟩
      refine ⟨y.property, ?_⟩
      rintro ⟨w, hw, hwy⟩
      have hwy' : w = y := Subtype.ext hwy
      exact hy (hwy' ▸ hw)
  have hAV : IsClosed (A \ V) := by
    rw [hAVeq]
    exact (hU.compl.isClosed.isCompact.image continuous_subtype_val).isClosed
  have hVne : V.Nonempty := ⟨(x : ℂ), ⟨x, hxU, rfl⟩⟩
  obtain ⟨p, hpV, hpP⟩ := hcontact V hVA hV hAV hVne
  rcases hpV with ⟨y, hy, hyp⟩
  exact hUP y hy (by simpa only [hyp] using hpP)

/-- In a compact set, a finite set meeting every nonempty relatively clopen
closed piece meets every connected component. -/
private theorem exists_maximal_connected_piece {A P : Set ℂ}
    (hAc : IsCompact A) (hP : P.Finite)
    (hcontact : ∀ V : Set ℂ, V ⊆ A → IsClosed V → IsClosed (A \ V) →
      V.Nonempty → (V ∩ P).Nonempty)
    (x : A) :
    ∃ K : Set ℂ, (x : ℂ) ∈ K ∧ K ⊆ A ∧ IsCompact K ∧ IsConnected K ∧
      (K ∩ P).Nonempty ∧
      ∀ C : Set ℂ, C ⊆ A → IsConnected C → (C ∩ K).Nonempty → C ⊆ K := by
  classical
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hAc
  let K : Set ℂ := Subtype.val '' connectedComponent x
  have hcc : IsConnected (connectedComponent x) :=
    ⟨⟨x, mem_connectedComponent⟩, isPreconnected_connectedComponent⟩
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨x, mem_connectedComponent, rfl⟩
  · rintro z ⟨y, hy, rfl⟩
    exact y.property
  · exact (isClosed_connectedComponent (x := x)).isCompact.image continuous_subtype_val
  · exact hcc.image _ continuous_subtype_val.continuousOn
  · exact component_image_meets_cut hAc hP hcontact x
  · intro C hCA hCc hCK
    letI : ConnectedSpace C := isConnected_iff_connectedSpace.mp hCc
    let f : C → A := fun z => ⟨(z : ℂ), hCA z.property⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have hR : IsPreconnected (Set.range f) :=
      (isConnected_range hf).isPreconnected
    rcases hCK with ⟨z, hzC, y, hy, hyz⟩
    have hyR : y ∈ Set.range f := by
      refine ⟨⟨z, hzC⟩, ?_⟩
      apply Subtype.ext
      exact hyz.symm
    have hU : IsPreconnected (Set.range f ∪ connectedComponent x) :=
      hR.union y hyR hy hcc.isPreconnected
    have hsub : Set.range f ∪ connectedComponent x ⊆ connectedComponent x :=
      hU.subset_connectedComponent (Or.inr mem_connectedComponent)
    change C ⊆ Subtype.val '' connectedComponent x
    intro w hw
    exact ⟨f ⟨w, hw⟩, hsub (Or.inl ⟨⟨w, hw⟩, rfl⟩), rfl⟩

/-- Let `S` be compact and connected, `A ⊆ S` closed, `S \ A` nonempty, and let the closure of `S \ A` meet `A` only in a
    finite set `P`. Then `A` is a union of at most `#P` disjoint compact connected sets, and every connected subset
    of `A` lies in one of them. -/
theorem exists_pieces {S A P : Set ℂ} (hS : IsCompact S) (hSc : IsConnected S) (hA : IsClosed A)
    (hAS : A ⊆ S) (hP : P.Finite) (hcl : closure (S \ A) ∩ A ⊆ P) (hne : (S \ A).Nonempty) :
    ∃ (n : ℕ) (D : Fin n → Set ℂ), n ≤ P.ncard ∧ (∀ i, IsCompact (D i)) ∧ (∀ i, IsConnected (D i)) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = A ∧
      ∀ C : Set ℂ, C ⊆ A → IsConnected C → ∃ i, C ⊆ D i := by
  classical
  have hAc : IsCompact A := hS.of_isClosed_subset hA hAS
  have hcontact : ∀ V : Set ℂ, V ⊆ A → IsClosed V → IsClosed (A \ V) →
      V.Nonempty → (V ∩ P).Nonempty := by
    intro V hVA hV hAV hVne
    exact closed_piece_meets_cut hS hSc hAS hcl hne hVA hV hAV hVne
  have hex : ∀ x : A,
      ∃ K : Set ℂ, (x : ℂ) ∈ K ∧ K ⊆ A ∧ IsCompact K ∧ IsConnected K ∧
        (K ∩ P).Nonempty ∧
        ∀ C : Set ℂ, C ⊆ A → IsConnected C → (C ∩ K).Nonempty → C ⊆ K :=
    fun x => exists_maximal_connected_piece hAc hP hcontact x
  choose K hKmem hKsub hKcompact hKconnected hKP hKmax using hex
  have heq : ∀ x y : A, (K x ∩ K y).Nonempty → K x = K y := by
    intro x y hxy
    rcases hxy with ⟨z, hzx, hzy⟩
    exact Set.Subset.antisymm
      (hKmax y (K x) (hKsub x) (hKconnected x) ⟨z, hzx, hzy⟩)
      (hKmax x (K y) (hKsub y) (hKconnected y) ⟨z, hzy, hzx⟩)
  let I : Type := ↥(Set.range K)
  have hIeq (i j : I)
      (hij : ((i : Set ℂ) ∩ (j : Set ℂ)).Nonempty) : i = j := by
    apply Subtype.ext
    rcases i.property with ⟨x, hx⟩
    rcases j.property with ⟨y, hy⟩
    change (i : Set ℂ) = (j : Set ℂ)
    calc
      (i : Set ℂ) = K x := hx.symm
      _ = K y := heq x y (by simpa only [hx, hy] using hij)
      _ = (j : Set ℂ) := hy
  have hIP : ∀ i : I, ((i : Set ℂ) ∩ P).Nonempty := by
    intro i
    rcases i.property with ⟨x, hx⟩
    rw [← hx]
    exact hKP x
  choose p hp using hIP
  let f : I → ↥P := fun i => ⟨p i, (hp i).2⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hIeq i j
    refine ⟨p i, (hp i).1, ?_⟩
    have hpij : p i = p j :=
      congrArg (fun q : ↥P => (q : ℂ)) hij
    rw [hpij]
    exact (hp j).1
  letI : Fintype ↥P := hP.fintype
  letI : Finite I := Finite.of_injective f hf
  letI : Fintype I := Fintype.ofFinite I
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let D : Fin (Fintype.card I) → Set ℂ := fun i => (e.symm i : Set ℂ)
  refine ⟨Fintype.card I, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      Fintype.card I ≤ Fintype.card ↥P :=
        Fintype.card_le_of_injective f hf
      _ = P.ncard := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · intro i
    rcases (e.symm i).property with ⟨x, hx⟩
    change IsCompact (e.symm i : Set ℂ)
    rw [← hx]
    exact hKcompact x
  · intro i
    rcases (e.symm i).property with ⟨x, hx⟩
    change IsConnected (e.symm i : Set ℂ)
    rw [← hx]
    exact hKconnected x
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro z hzi hzj
    apply hij
    apply e.symm.injective
    exact hIeq (e.symm i) (e.symm j) ⟨z, hzi, hzj⟩
  · apply Set.Subset.antisymm
    · intro z hz
      rcases Set.mem_iUnion.mp hz with ⟨i, hzi⟩
      rcases (e.symm i).property with ⟨x, hx⟩
      apply hKsub x
      rw [hx]
      exact hzi
    · intro z hzA
      let x : A := ⟨z, hzA⟩
      let j : I := ⟨K x, ⟨x, rfl⟩⟩
      refine Set.mem_iUnion.mpr ⟨e j, ?_⟩
      change z ∈ (e.symm (e j) : Set ℂ)
      rw [e.symm_apply_apply]
      exact hKmem x
  · intro C hCA hCc
    rcases hCc.nonempty with ⟨z, hzC⟩
    let x : A := ⟨z, hCA hzC⟩
    let j : I := ⟨K x, ⟨x, rfl⟩⟩
    refine ⟨e j, ?_⟩
    change C ⊆ (e.symm (e j) : Set ℂ)
    rw [e.symm_apply_apply]
    exact hKmax x C hCA hCc ⟨z, hzC, hKmem x⟩

end MPSHorseshoe.Planar
end
