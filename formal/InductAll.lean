import Unicidad
open Finset Erdos1020Proof
namespace Three.Low
variable {n r k : ℕ}

/-- The first point of the Hilton--Milner interval. -/
def start (r : ℕ) := if r = 2 then 8 else if r = 3 then 12 else
    if r = 4 then 15 else if r = 5 then 17 else 3*r+1

lemma start_bound (_hr : 2 ≤ r) : 3*r+1 ≤ start r := by
  unfold start
  split_ifs <;> omega

lemma earlier (hk : 1 ≤ k) (h : start (k+2) ≤ n) : start (k+1) ≤ n := by
  unfold start at *
  split_ifs at * <;> omega

def delta (r : ℕ) : ℕ := if r ≤ 3 then 1 else 0
def Step (n r : ℕ) : Prop :=
  ∀ F : Family n, Game F r → Far F r →
    F.card + (n-(r+2)).choose (r-1) ≤ star n r + delta r

def Anchors := ∀ r, 2 ≤ r → Step (start r) r

lemma strong (hr : 2 ≤ r) (hn : start r ≤ n) (p : Step n r) : Strong n r := by
  have cap := (start_bound hr).trans hn
  obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1, by omega⟩
  intro F G ho
  by_cases h : Far F (k+1)
  · apply (p F G h).trans
    unfold delta
    split <;> omega
  · have u := outsider_one (k:=k) G (by omega) ho h
    simpa only [Nat.add_sub_cancel, show n-(k+1)-2 = n-(k+1+2) by omega] using u

lemma advance (hn : start (k+2) ≤ n) (base : Step n (k+2))
    (link : 1 ≤ k → Strong n (k+1)) : Step (n+1) (k+2) := by
  intro F G out
  have room := (start_bound (by omega : 2 ≤ k+2)).trans hn
  have cap : 3*(k+2) ≤ n+1 := by omega
  obtain ⟨G0,G1⟩ := games G (by omega) cap
  have far := G.far_deletion (by omega) out
  have c := base _ G0 far
  have up : (part F true).card + (n-(k+2+2)).choose k ≤ star n (k+1) := by
    by_cases h : (outs (part F true)).Nonempty
    · by_cases hk : k=0
      · subst k
        exact (no_one G1 h).elim
      have hh := link (by omega) _ G1 h
      obtain ⟨l,rfl⟩ : ∃ l, k=l+1 := ⟨k-1, by omega⟩
      rw [show l+1+1-1=l+1 by omega] at hh
      have gain := extra_binom (a:=n-(l+1+2+2)) (b:=n-(l+1+1+2)) (k:=l) (by omega) (by omega)
      omega
    · obtain ⟨A,hA,_⟩ := far
      exact le_trans (Nat.add_le_add_left (Nat.choose_le_choose k
        (show n-(k+2+2) ≤ n-(k+2)-2 by omega)) _) (G.link_cost cap ⟨A,hA⟩ h)
  have size := split_card F
  change F.card + (n+1-(k+2+2)).choose (k+1) ≤ star (n+1) (k+1+1) + delta (k+2)
  change (part F false).card + (n-(k+2+2)).choose (k+1) ≤ star n (k+1+1) + delta (k+2) at c
  rw [show n+1-(k+2+2)=n-(k+2+2)+1 by omega,Nat.choose_succ_succ',star_pascal (by omega)]
  omega

theorem reach (anchors : Anchors) (r : ℕ) (hr : 2 ≤ r) :
    ∀ n : ℕ, start r ≤ n → Step n r := by
  induction r, hr using Nat.le_induction with
  | base =>
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact anchors _ le_rfl
    | succ n hn ih => exact advance (k:=0) hn ih (by omega)
  | succ r hr ih =>
    obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1, by omega⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact anchors _ (by omega)
    | succ n hn prev =>
      apply advance (k:=k) hn prev
      intro hk
      have l := earlier hk hn
      exact strong hr l (ih _ l)

theorem final_value (anchors : Anchors) (hr : 2 ≤ r) (hn : start r ≤ n) :
    NontrivialValue n r (hmBound n r) := by
  have cap := (start_bound hr).trans hn
  obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1, by omega⟩
  exact exact_hm (k:=k) (by omega) (by omega) (strong hr hn (reach anchors _ hr _ hn))

theorem final_models (anchors : Anchors) (hr : 4 ≤ r) (hn : start r ≤ n) :
    ∀ F : Family n, (Legal F r ∧ LargeCover F ∧ F.card = hmBound n r) ↔ Mixed F r := by
  have small : 2 ≤ r := by omega
  have cap := (start_bound small).trans hn
  have pen : Penalty n r (r+2) := by
    intro F G far
    simpa [delta, show ¬r ≤ 3 by omega] using reach anchors _ small _ hn F G far
  obtain ⟨k,rfl⟩ : ∃ k, r=k+1 := ⟨r-1, by omega⟩
  exact classify hr cap pen (final_value anchors small hn)

#print axioms reach
#print axioms final_value
#print axioms final_models
end Three.Low
