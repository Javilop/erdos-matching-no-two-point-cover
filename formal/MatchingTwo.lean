import DirectHM
open Finset Erdos1020Proof
namespace Three.FK
variable {n r b : ℕ}

theorem two_at_max (hr : 2 ≤ r) (hn : 3*r ≤ n) (val : NontrivialValue n r b)
    {F : Family n} (L : Legal F r) (C : LargeCover F) (sz : F.card=b) :
    F.HasHypergraphMatching 2 := by
  classical
  by_cases full : ∀ A : Edge n, A.card=r → A ∈ F
  · obtain ⟨A,_,a⟩ := exists_subset_card_eq
      (show r ≤ (univ : Edge n).card by rw [card_univ,Fintype.card_fin];omega)
    obtain ⟨B,hb,b'⟩ := exists_subset_card_eq
      (show r ≤ ((univ : Edge n) \ A).card by
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,a];omega)
    have dis : Disjoint A B := disjoint_right.mpr fun _ h => (mem_sdiff.mp (hb h)).2
    have ne : A ≠ B := by
      rintro rfl
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < A.card)
      exact disjoint_left.mp dis hx hx
    refine ⟨{A,B},?_,by simp [ne],?_⟩
    · exact insert_subset (full A a) (singleton_subset_iff.mpr (full B b'))
    · intro x hx y hy d
      change x ∈ ({A,B} : Family n) at hx
      change y ∈ ({A,B} : Family n) at hy
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
      · exact (d rfl).elim
      · exact dis
      · exact dis.symm
      · exact (d rfl).elim
  push Not at full
  obtain ⟨A,a,ha⟩ := full
  have cov : LargeCover (insert A F) :=
    fun U hu holds => C U hu fun X hx => holds X (mem_insert_of_mem hx)
  have ex : HasMatching (insert A F) 3 := by
    by_contra free
    have h : Legal (insert A F) r := by
      refine ⟨?_, free⟩
      intro X hx
      rcases mem_insert.mp hx with rfl|inF
      · exact a
      · exact L.unif _ inF
    have ub := val.1 _ h cov
    rw [card_insert_of_notMem ha] at ub
    omega
  obtain ⟨M,sub,len,pw⟩ := ex
  have haM : A ∈ M := by
    by_contra out
    apply L.free
    exact ⟨M,fun X hx => (mem_insert.mp (sub hx)).resolve_left
      (fun he => out (he ▸ hx)),len,pw⟩
  refine ⟨M.erase A,?_,by rw [card_erase_of_mem haM,len],?_⟩
  · intro X hx
    obtain ⟨hne,hm⟩ := mem_erase.mp hx
    exact (mem_insert.mp (sub hm)).resolve_left hne
  · intro X hx Y hy h
    exact pw (mem_of_mem_erase hx) (mem_of_mem_erase hy) h

noncomputable def exactlyTwo (n r : ℕ) :=
  Hypergraph.extremalNumber n r (fun F => F.HasHypergraphMatching 2 ∧
    ¬ F.HasHypergraphMatching 3 ∧ ∀ C : Finset (Fin n), C.card ≤ 2 → ∃ A ∈ F, Disjoint A C)

lemma use_exact (hr : 2 ≤ r) (hn : 3*r ≤ n) (h : NontrivialValue n r b)
    (P : Family n → Prop)
    (eq : ∀ F, P F ↔ F.HasHypergraphMatching 2 ∧ ¬ F.HasHypergraphMatching 3 ∧ LargeCover F) :
    Hypergraph.extremalNumber n r P = b := by
  classical
  unfold Hypergraph.extremalNumber
  apply le_antisymm
  · apply Finset.sup_le
    intro F hF
    obtain ⟨sub,hp⟩ := mem_filter.mp hF
    obtain ⟨_,free,hc⟩ := (eq F).mp hp
    exact h.1 F ⟨fun a ha => (mem_powersetCard.mp ((mem_powerset.mp sub) ha)).2,free⟩ hc
  · obtain ⟨F,L,hc,sz⟩ := h.2
    rw [← sz]
    apply Finset.le_sup (f := Finset.card)
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun a ha =>
      mem_powersetCard.mpr ⟨subset_univ _,L.unif a ha⟩),
      (eq F).mpr ⟨two_at_max hr hn h L hc sz,L.free,hc⟩⟩

lemma exact_of_value (hr : 2 ≤ r) (hn : 3*r ≤ n) (h : NontrivialValue n r b) :
    exactlyTwo n r = b :=
  use_exact hr hn h _ (fun F => and_congr Iff.rfl (and_congr Iff.rfl (cover_iff F).symm))

#print axioms two_at_max
#print axioms exact_of_value
end Three.FK
