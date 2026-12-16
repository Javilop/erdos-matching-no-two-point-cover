module

public import EMC.Basic
public import EMC.Upstream.Reduction

@[expose] public section

/-! Equality in the deletion bound is enough. A member missing both centers
would still miss them after moving its last point to an unused noncenter. -/

open Finset UniformEMC
namespace EMC

variable {n k : ℕ} {F : Finset (Finset (Fin n))}

theorem noThreeDistinct (h : NoThree F) : NoThreeDisjoint F := by
  rintro ⟨X,hX,Y,hY,Z,hZ,_,_,_,a,b,c⟩
  exact h ⟨X,hX,Y,hY,Z,hZ,a,b,c⟩

theorem noThree_of_uniform (hk : 1 ≤ k) (hu : ∀ S ∈ F, S.card = k)
    (h : NoThreeDisjoint F) : NoThree F := by
  rintro ⟨X,hX,Y,hY,Z,hZ,a,b,c⟩
  exact h.elim (fun S hS => card_pos.mp (by rw [hu S hS]; omega)) hX hY hZ a b c

def StarBound (n k : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin n)), (∀ S ∈ F, S.card = k) → NoThreeDisjoint F →
    n.choose k - (n-2).choose k ≤ F.card → ∃ u v, u ≠ v ∧ F = starU k u v

theorem StarBound.le (hb : StarBound n k) : EMC2 n k := by
  intro A hu h
  rcases le_total A.card (n.choose k - (n-2).choose k) with hl|hr
  · exact hl
  obtain ⟨u,v,huv,rfl⟩ := hb A hu h hr
  exact (card_starU k huv).le

theorem starBound_of_shifted (hk : 2 ≤ k) (hn : 3*k ≤ n)
    (base : ∀ A : Finset (Finset (Fin n)), Shifted A → (∀ S ∈ A, S.card = k) →
      NoThreeDisjoint A → n.choose k - (n-2).choose k ≤ A.card →
      ∃ u v, u ≠ v ∧ A = starU k u v) : StarBound n k := by
  intro A
  refine shift_induction (P := fun B => (∀ S ∈ B, S.card = k) → NoThreeDisjoint B →
    n.choose k - (n-2).choose k ≤ B.card → ∃ u v, u ≠ v ∧ B = starU k u v) base ?_ A
  intro B i j hij ih hu h hc
  obtain ⟨u,v,huv,he⟩ := ih (sized_shift hu) (h.shift i j) (by rwa [card_shift])
  exact star_of_shift hk hn hu h hij.ne huv he

theorem starBound_one (hn : 2 ≤ n) : StarBound n 1 := by
  intro A hu h hc
  obtain ⟨hl,he⟩ := emc_one hn A hu h
  exact he.mp (hl.antisymm hc)

private theorem cover_of_deletion {m : ℕ} {A : Finset (Finset (Fin (m+1)))}
    (hm : k + 2 < m+1) (hs : Shifted A) (hu : ∀ S ∈ A, S.card = k)
    {u v : Fin m} (hd : ∀ S ∈ A, Fin.last m ∉ S → u.castSucc ∈ S ∨ v.castSucc ∈ S) :
    A ⊆ starU k u.castSucc v.castSucc := by
  intro S hS
  refine mem_starU.mpr ⟨hu S hS, ?_⟩
  by_cases hlast : Fin.last m ∈ S
  · have hsmall : (insert u.castSucc (insert v.castSucc S)).card < Fintype.card (Fin (m+1)) := by
      rw [Fintype.card_fin]
      have := card_insert_le u.castSucc (insert v.castSucc S)
      have := card_insert_le v.castSucc S
      have := hu S hS
      omega
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert u.castSucc (insert v.castSucc S)).card < (univ : Finset (Fin (m+1))).card by
        rwa [card_univ])
    simp only [mem_insert, not_or] at ha
    have hal : a < Fin.last m := lt_of_le_of_ne (Fin.le_last a) (by
      intro he; exact ha.2.2 (he.symm ▸ hlast))
    have hnew := hs _ hS _ _ hal hlast ha.2.2
    have hh := hd _ hnew (by simp [hal.ne'])
    simp only [mem_insert, mem_erase] at hh
    grind
  · exact hd _ hS hlast

theorem starBound_step {m : ℕ} (hr : 2 ≤ k) (hm : 3*k+1 ≤ m)
    (h₀ : StarBound m k) (h₁ : EMC2 m (k-1)) : StarBound (m+1) k := by
  apply starBound_of_shifted hr (by omega)
  intro A hs hu h hc
  obtain ⟨B,D,he,ub,nb,ud,nd,hb,_⟩ := split_last (by omega) (by omega) hu h hs
  have hd := h₁ D ud nd
  have hp : (m+1).choose k - (m+1-2).choose k =
      (m.choose k - (m-2).choose k) + (m.choose (k-1) - (m-2).choose (k-1)) := by
    have a := Nat.choose_le_choose k (show m-2 ≤ m by omega)
    have b := Nat.choose_le_choose (k-1) (show m-2 ≤ m by omega)
    have e := Nat.choose_succ_succ' m (k-1)
    have f := Nat.choose_succ_succ' (m-2) (k-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at e f
    rw [show m + 1 - 2 = m - 2 + 1 by omega]
    omega
  obtain ⟨u,v,huv,rfl⟩ := h₀ B ub nb (by omega)
  have hv := (Fin.castSucc_injective m).ne huv
  refine ⟨u.castSucc,v.castSucc,hv,eq_of_subset_of_card_le
    (cover_of_deletion (by omega) hs hu ?_) (by rwa [card_starU _ hv])⟩
  intro S hS hl
  obtain ⟨T,rfl⟩ := exists_map_eq hl
  rw [castSucc_mem_map, castSucc_mem_map]
  exact (mem_starU.mp ((hb T).mpr hS)).2

theorem all_of_critical (hd : ∀ k ≥ 2, StarBound (3*k+1) k) :
    ∀ k ≥ 1, ∀ n ≥ 3*k+1, StarBound n k := by
  have bd : ∀ k ≥ 1, ∀ n ≥ 3*k+1, EMC2 n k := by
    apply emc2_of_diagonal
    intro r hr
    by_cases h : 2 ≤ r
    · exact (hd r h).le
    · obtain rfl : r = 1 := by omega
      exact emc2_one (by omega)
  intro r hr n hn
  by_cases h : 2 ≤ r
  · induction n, hn using Nat.le_induction with
    | base => exact hd r h
    | succ n hn ih => exact starBound_step h hn ih (bd _ (by omega) _ (by omega))
  · obtain rfl : r = 1 := by omega
    exact starBound_one (by omega)

end EMC
