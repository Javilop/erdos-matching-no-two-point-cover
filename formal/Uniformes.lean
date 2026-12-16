import Enunciado

open Finset Erdos1020Proof
namespace Three
variable {n r k : ℕ}

def Strong (n r : ℕ) : Prop :=
  ∀ F : Family n, Game F r → (outs F).Nonempty →
    F.card + (n-(r+2)).choose (r-1) ≤ star n r + 1

lemma upper_no_cover (hn : r+2 ≤ n) (hr : 0 < r)
    (u : Strong n r) (F : Family n) (L : Legal F r) (C : LargeCover F) :
    F.card + (n-(r+2)).choose (r-1) ≤ star n r + 1 := by
  obtain ⟨H,sz,G,O⟩ := shifted_nontrivial hn hr L C
  exact le_trans (Nat.add_le_add_right sz _) (u H G O)

lemma exact_hm (hk : 1 ≤ k) (hn : k+1+2 ≤ n) (u : Strong n (k+1)) :
    NontrivialValue n (k+1) (hmBound n (k+1)) := by
  obtain ⟨F,L,C,q⟩ := lower_hm hk hn
  refine ⟨?_,F,L,C,?_⟩
  · intro H legal nontriv
    have h := upper_no_cover hn (by omega) u H legal nontriv
    unfold hmBound
    omega
  · unfold hmBound
    simp only [Nat.add_sub_cancel]
    omega

lemma ordinary (hn : r+2 ≤ n) (hr : 0 < r) (room : r-1 ≤ n-(r+2))
    (u : Strong n r) : Claim n r (star n r) := by
  apply close hr
  intro F G
  by_cases h : (outs F).Nonempty
  · have := u F G h
    have := Nat.choose_pos room
    omega
  · exact shift_full G h (by omega)

lemma ordinary_models {F : Family n} (hn : r+2 ≤ n) (hr : 0 < r)
    (room : 1 < (n-(r+2)).choose (r-1)) (u : Strong n r)
    (L : Legal F r) :
    F.card = star n r ↔ ∃ C : Edge n, C.card = 2 ∧ F = meetFamily C r := by
  constructor
  · intro size
    have h : ¬ LargeCover F := by
      intro cover
      have := upper_no_cover hn hr u F L cover
      omega
    unfold LargeCover at h
    push Not at h
    obtain ⟨C,sz,hits⟩ := h
    obtain ⟨B,hb,_,b⟩ := exists_subsuperset_card_eq (subset_univ C) sz
      (show 2 ≤ (univ : Edge n).card by rw [card_univ,Fintype.card_fin];omega)
    refine ⟨B,b,eq_of_subset_of_card_le ?_ ((meet_count b).trans size.symm).le⟩
    exact fun A ha => meet_mem.mpr ⟨L.unif _ ha,
      fun d => hits _ ha (Disjoint.mono_right hb d)⟩
  · rintro ⟨C,sz,rfl⟩
    exact meet_count sz

theorem eight_upper (init : LowerTable) (hn : 25 ≤ n) :
    Strong n 8 := eight_nonstrict init hn

theorem nine_upper (init : LowerTable) (p9 : Penalty 28 9 11) (hn : 28 ≤ n) :
    Strong n 9 := nine_nonstrict init p9 hn

theorem eight_all (init : LowerTable) (n : ℕ) :
    Sharp n 8 (erdos n 8) :=
  exact_formula (by decide) (fun _ hn => ordinary (by omega) (by omega) (by omega)
    (eight_upper init hn)) n

theorem nine_all (init : LowerTable) (p9 : Penalty 28 9 11) (n : ℕ) :
    Sharp n 9 (erdos n 9) :=
  exact_formula (by decide) (fun _ hn => ordinary (by omega) (by omega) (by omega)
    (nine_upper init p9 hn)) n

theorem eight_exact (init : LowerTable) (hn : 25 ≤ n) :
    NontrivialValue n 8 (hmBound n 8) :=
  exact_hm (k:=7) (by decide) (by omega) (eight_upper init hn)

theorem nine_exact (init : LowerTable) (p9 : Penalty 28 9 11) (hn : 28 ≤ n) :
    NontrivialValue n 9 (hmBound n 9) :=
  exact_hm (k:=8) (by decide) (by omega) (nine_upper init p9 hn)

theorem restricted_at_split (hr : 2 ≤ r) (hn : 3*r=n) :
    NontrivialValue n r ((n-1).choose r) := by
  obtain ⟨L,C⟩ := clique_ok (n:=n) hr (by omega)
  refine ⟨?_,clique n r,L,C,?_⟩
  · intro F A _
    exact (kleitman (by omega) hn).1 F A.unif A.free
  · rw [clique_size (by omega),hn]

#print axioms eight_all
#print axioms nine_all
#print axioms nine_exact
#print axioms ordinary_models
#print axioms restricted_at_split
end Three
